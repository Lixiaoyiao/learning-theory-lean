import LeanPapers.DirectSums.Risk.CountableIIDMeasure
import LeanPapers.DirectSums.Risk.RealizableLower

/-! Transfer finite-subdomain agnostic lower bounds by pushing forward finite laws. -/

open MeasureTheory
open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

def finiteLawPMF {Z : Type*} [Fintype Z] (p : Law Z) : PMF Z :=
  PMF.ofFinset (fun a => ENNReal.ofReal (p.mass a)) Finset.univ
    (by rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => p.mass_nonneg a), p.sum_mass, ENNReal.ofReal_one])
    (fun a ha => (ha (Finset.mem_univ a)).elim)

private theorem finiteLaw_measure_singleton {Z : Type*} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (p : Law Z) (a : Z) : (finiteLawPMF p).toMeasure {a} = ENNReal.ofReal (p.mass a) :=
  (finiteLawPMF p).toMeasure_apply_singleton a (MeasurableSet.singleton _)

private theorem finiteLaw_integral {Z : Type*} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (p : Law Z) (f : Z → ℝ) : (∫ a, f a ∂(finiteLawPMF p).toMeasure) = p.expect f := by
  rw [(finiteLawPMF p).integral_eq_sum]
  unfold finiteLawPMF Law.expect
  simp only [PMF.ofFinset_apply, ENNReal.toReal_ofReal (p.mass_nonneg _), smul_eq_mul]

theorem finiteLaw_iid_integral {Z : Type*} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (p : Law Z) (n : ℕ) (f : (Fin n → Z) → ℝ) :
    (∫ a, f a ∂Measure.pi (fun _ : Fin n => (finiteLawPMF p).toMeasure)) = (Law.pi (fun _ : Fin n => p)).expect f := by
  rw [integral_fintype .of_finite]
  unfold Law.expect
  apply Finset.sum_congr rfl
  intro a _
  simp only [measureReal_def, Measure.pi_singleton, finiteLaw_measure_singleton,
    ENNReal.toReal_prod, ENNReal.toReal_ofReal (p.mass_nonneg _), Law.pi, smul_eq_mul]

private theorem measurableEmbedding_of_finite {A B : Type*} [Finite A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B] [MeasurableSingletonClass B]
    {f : A → B} (hf : Function.Injective f) : MeasurableEmbedding f :=
  ⟨hf,measurable_of_countable f,fun _ _ => ((Set.toFinite _).image f).measurableSet⟩

/-- A learner on the ambient space can be evaluated on a fixed finite
subdomain, projecting its outputs back to the finite labels without increasing loss. -/
theorem finite_agnosticRisk_le_countable_bound {U V X Y : Type*} [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace V] [MeasurableSingletonClass V] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (ix : U ↪ X) (iy : V ↪ Y)
    {T : Set (U → V)} {H : Set (X → Y)} (hT : T.Nonempty)
    (hfit : ∀ t ∈ T, ∃ h ∈ H, ∀ a : U, iy (t a) = h (ix a))
    {n : ℕ} (A : Learner X Y n) {r : ℝ}
    (hA : ∀ μ : Measure (X × Y), IsProbabilityMeasure μ → measuredAgnosticExcess H μ A ≤ r) :
    agnosticRisk T n ≤ r := by
  let inc (z : U × V) : X × Y := (ix z.1,iy z.2)
  let project := Function.invFun iy
  let B : Learner U V n := fun s x => project (A (fun i => inc (s i)) (ix x))
  have hproj (y : Y) (a : V) : error (project y) a ≤ error y (iy a) := by
    by_cases he : y = iy a
    · rw [he]
      have hl : project (iy a) = a := Function.leftInverse_invFun iy.injective a
      simp [error, hl]
    · simpa [error, he] using error_le_one (project y) a
  unfold agnosticRisk
  apply csInf_le
  · obtain ⟨t,ht⟩ := hT
    refine ⟨0, ?_⟩
    rintro c ⟨C,hC⟩
    let p := graphLaw (Law.point (Classical.choice ‹Nonempty U›)) t
    have hc := hC p
    rw [agnosticExcess, show sInf (populationLoss p '' T) = 0 from populationLoss_inf_graphLaw ht _, sub_zero] at hc
    exact ((Law.pi _).expect_nonneg _ (fun s => p.expect_nonneg _ (fun z => error_nonneg _ _))).trans hc
  · refine ⟨B,fun p => ?_⟩
    let μ₀ := (finiteLawPMF p).toMeasure
    let μ := μ₀.map inc
    have hInjective : Function.Injective inc := fun a b hab =>
      Prod.ext (ix.injective (congrArg Prod.fst hab)) (iy.injective (congrArg Prod.snd hab))
    have hEmb : MeasurableEmbedding inc := measurableEmbedding_of_finite hInjective
    have hInc : Measurable inc := hEmb.measurable
    letI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hInc.aemeasurable
    have hQ (f : X × Y → ℝ) : (∫ z, f z ∂μ) = p.expect (fun z => f (inc z)) := by
      rw [show μ = μ₀.map inc from rfl, hEmb.integral_map f]
      exact finiteLaw_integral p _
    have hCompare : sInf ((fun h : X → Y => ∫ z, error (h z.1) z.2 ∂μ) '' H) ≤ sInf (populationLoss p '' T) := by
      apply le_csInf (hT.image _)
      rintro _ ⟨t,ht,rfl⟩
      obtain ⟨h,hh,hc⟩ := hfit t ht
      have hEq : (∫ z, error (h z.1) z.2 ∂μ) = populationLoss p t := by
        rw [hQ]
        unfold populationLoss
        apply congrArg p.expect
        funext z
        change error (h (ix z.1)) (iy z.2) = error (t z.1) z.2
        rw [← hc z.1]
        by_cases he : t z.1 = z.2
        · simp [error, he]
        · simp [error, he, iy.injective.ne he]
      rw [← hEq]
      apply csInf_le
      · refine ⟨0, ?_⟩
        rintro _ ⟨h, _, rfl⟩
        exact integral_nonneg (fun z => error_nonneg _ _)
      · exact ⟨h,hh,rfl⟩
    have hLoss : expectedLoss p B ≤
        ∫ s : Fin (n+1) → X × Y, error (A (Fin.tail s) (s 0).1) (s 0).2 ∂Measure.pi (fun _ => μ) := by
      let f (s : Fin (n+1) → X × Y) := error (A (Fin.tail s) (s 0).1) (s 0).2
      let incPath (s : Fin (n+1) → U × V) := fun i => inc (s i)
      have hmap : (Measure.pi (fun _ : Fin (n+1) => μ₀)).map incPath = Measure.pi (fun _ : Fin (n+1) => μ) :=
        Measure.pi_map_pi (fun _ => hInc.aemeasurable)
      change expectedLoss p B ≤ ∫ s, f s ∂Measure.pi (fun _ : Fin (n+1) => μ)
      have hpath : MeasurableEmbedding incPath := measurableEmbedding_of_finite
        (fun a b hab => funext fun i => hInjective (congrFun hab i))
      rw [← hmap,hpath.integral_map f]
      rw [finiteLaw_iid_integral p (n+1), Law.expect_iid_insert p 0]
      unfold expectedLoss populationLoss
      apply (Law.pi _).expect_mono
      intro s
      apply p.expect_mono
      intro z
      simp only [f, incPath, Fin.insertNth_zero', Fin.cons_zero, Fin.tail_def, Fin.cons_succ]
      exact hproj (A (fun i => inc (s i)) (ix z.1)) z.2
    unfold agnosticExcess
    exact (sub_le_sub hLoss hCompare).trans (hA μ inferInstance)

end LeanPapers.DirectSums.Risk
