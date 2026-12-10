import LeanPapers.DirectSums.Risk.AtomicGraphDeviationUpper
import LeanPapers.DirectSums.Risk.GraphUniformLower

/-! The graph-deviation lower bound under ordinary iid measures. -/

open MeasureTheory
open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

private def deviationLawPMF {Z : Type*} [Fintype Z] (p : Law Z) : PMF Z :=
  PMF.ofFinset (fun a => ENNReal.ofReal (p.mass a)) Finset.univ
    (by rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => p.mass_nonneg a),
      p.sum_mass, ENNReal.ofReal_one])
    (fun a ha => (ha (Finset.mem_univ a)).elim)

private theorem deviationLaw_integral {Z : Type*} [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (p : Law Z) (f : Z → ℝ) :
    (∫ a, f a ∂(deviationLawPMF p).toMeasure) = p.expect f := by
  rw [(deviationLawPMF p).integral_eq_sum]
  unfold deviationLawPMF Law.expect
  simp only [PMF.ofFinset_apply, ENNReal.toReal_ofReal (p.mass_nonneg _), smul_eq_mul]

private theorem deviationLaw_iid_integral {Z : Type*} [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (p : Law Z) (n : ℕ) (f : (Fin n → Z) → ℝ) :
    (∫ a, f a ∂Measure.pi (fun _ : Fin n => (deviationLawPMF p).toMeasure)) =
      (Law.pi (fun _ : Fin n => p)).expect f := by
  have hmass (a : Z) : (deviationLawPMF p).toMeasure {a} = ENNReal.ofReal (p.mass a) :=
    (deviationLawPMF p).toMeasure_apply_singleton a (MeasurableSet.singleton _)
  rw [integral_fintype .of_finite]
  unfold Law.expect
  apply Finset.sum_congr rfl
  intro a _
  simp only [measureReal_def, Measure.pi_singleton, hmass,
    ENNReal.toReal_prod, ENNReal.toReal_ofReal (p.mass_nonneg _), Law.pi, smul_eq_mul]

private theorem finite_measurableEmbedding {A B : Type*} [Finite A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    {f : A → B} (hf : Function.Injective f) : MeasurableEmbedding f :=
  ⟨hf,measurable_of_countable f,fun _ _ => ((Set.toFinite _).image f).measurableSet⟩

private theorem probability_integral_le_one {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] {f : Z → ℝ}
    (h₀ : ∀ z, 0 ≤ f z) (h₁ : ∀ z, f z ≤ 1) : (∫ z, f z ∂μ) ≤ 1 := by
  simpa only [integral_const,probReal_univ,one_smul] using
    (integral_mono_of_nonneg (μ := μ) (Filter.Eventually.of_forall h₀)
      (integrable_const (1 : ℝ)) (Filter.Eventually.of_forall h₁))

private def deviationTrace {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {n : ℕ} (H : Set (X → Y)) (μ : Measure (X × Y)) (s : Fin n → X × Y) : Set ℝ :=
  (fun f => |empiricalLoss s f-(∫ z, error (f z.1) z.2 ∂μ)|) '' H

private theorem deviationTrace_le_one {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {n : ℕ} (hn : 0 < n) {H : Set (X → Y)} (μ : Measure (X × Y))
    [IsProbabilityMeasure μ] (s : Fin n → X × Y) {r : ℝ} (hr : r ∈ deviationTrace H μ s) :
    r ≤ 1 := by
  obtain ⟨f,_,rfl⟩ := hr
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have he₀ : 0 ≤ empiricalLoss s f :=
    div_nonneg (Finset.sum_nonneg (fun _ _ => error_nonneg _ _)) hn'.le
  have he₁ : empiricalLoss s f ≤ 1 := by
    unfold empiricalLoss
    apply (div_le_one₀ hn').mpr
    calc
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum (fun _ _ => error_le_one _ _)
      _ = _ := by simp
  have hp₀ : 0 ≤ ∫ z, error (f z.1) z.2 ∂μ := integral_nonneg (fun _ => error_nonneg _ _)
  have hp₁ : (∫ z, error (f z.1) z.2 ∂μ) ≤ 1 :=
    probability_integral_le_one μ (fun _ => error_nonneg _ _) (fun _ => error_le_one _ _)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem deviation_sup_bounds {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {n : ℕ} (hn : 0 < n) {H : Set (X → Y)} (hH : H.Nonempty) (μ : Measure (X × Y))
    [IsProbabilityMeasure μ] (s : Fin n → X × Y) :
    0 ≤ sSup (deviationTrace H μ s) ∧ sSup (deviationTrace H μ s) ≤ 1 := by
  have h₁ : ∀ r ∈ deviationTrace H μ s, r ≤ 1 := fun _ => deviationTrace_le_one hn μ s
  have hd : (deviationTrace H μ s).Nonempty := hH.image _
  obtain ⟨r,hr⟩ := hd
  have h₀ : 0 ≤ r := by obtain ⟨f,_,rfl⟩ := hr; exact abs_nonneg _
  exact ⟨h₀.trans (le_csSup ⟨1,h₁⟩ hr),csSup_le (hH.image _) h₁⟩

set_option maxHeartbeats 1000000 in
/-- Finite witness classes transfer their lower bounds via pushes of finite iid
probability measures, whenever the smaller classifiers extend to the ambient class. -/
theorem finite_uniformDeviation_le_measured {U V X Y : Type*}
    [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
    [MeasurableSpace U] [MeasurableSingletonClass U] [MeasurableSpace V] [MeasurableSingletonClass V]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ix : U ↪ X) (iy : V ↪ Y) {T : Set (U → V)} {H : Set (X → Y)}
    (hT : T.Nonempty) (hfit : ∀ t ∈ T, ∃ h ∈ H, ∀ a : U, iy (t a) = h (ix a))
    {n : ℕ} (hn : 0 < n) : uniformDeviation T n ≤ measuredUniformDeviation H n := by
  let inc (z : U × V) : X × Y := (ix z.1,iy z.2)
  have hInjective : Function.Injective inc := fun a b hab =>
    Prod.ext (ix.injective (congrArg Prod.fst hab)) (iy.injective (congrArg Prod.snd hab))
  have hEmb : MeasurableEmbedding inc := finite_measurableEmbedding hInjective
  have hH : H.Nonempty := by
    obtain ⟨t,ht⟩ := hT
    obtain ⟨h,hh,_⟩ := hfit t ht
    exact ⟨h,hh⟩
  letI : Nonempty (Law (U × V)) :=
    ⟨Law.point (Classical.choice ‹Nonempty U›,Classical.choice ‹Nonempty V›)⟩
  unfold uniformDeviation measuredUniformDeviation
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨p,rfl⟩
  let μ₀ := (deviationLawPMF p).toMeasure
  let μ := μ₀.map inc
  letI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hEmb.measurable.aemeasurable
  let incPath (s : Fin n → U × V) : Fin n → X × Y := fun i => inc (s i)
  have hpath : MeasurableEmbedding incPath := finite_measurableEmbedding
    (fun a b hab => funext fun i => hInjective (congrFun hab i))
  have hMap : (Measure.pi (fun _ : Fin n => μ₀)).map incPath = Measure.pi (fun _ : Fin n => μ) :=
    Measure.pi_map_pi (fun _ => hEmb.measurable.aemeasurable)
  have hUpper : BddAbove {r : ℝ | ∃ ν : Measure (X × Y), IsProbabilityMeasure ν ∧ r =
      ∫ s : Fin n → X × Y, sSup (deviationTrace H ν s) ∂Measure.pi (fun _ => ν)} := by
    refine ⟨1,?_⟩
    rintro _ ⟨ν,hν,rfl⟩
    letI : IsProbabilityMeasure ν := hν
    exact probability_integral_le_one _ (fun s => (deviation_sup_bounds hn hH ν s).1)
      (fun s => (deviation_sup_bounds hn hH ν s).2)
  refine le_trans ?_ (le_csSup hUpper ⟨μ,inferInstance,rfl⟩)
  change _ ≤ ∫ s : Fin n → X × Y, sSup (deviationTrace H μ s) ∂Measure.pi (fun _ => μ)
  rw [← hMap,hpath.integral_map (fun s => sSup (deviationTrace H μ s)),deviationLaw_iid_integral p n]
  apply Law.expect_mono
  intro s
  apply csSup_le_csSup (⟨1,fun _ => deviationTrace_le_one hn μ (incPath s)⟩) (hT.image _)
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨h,hh,hc⟩ := hfit t ht
  have hErr (z : U × V) : error (h (inc z).1) (inc z).2 = error (t z.1) z.2 := by
    change error (h (ix z.1)) (iy z.2) = error (t z.1) z.2
    rw [← hc z.1]
    by_cases he : t z.1 = z.2
    · simp [error,he]
    · simp [error,he,iy.injective.ne he]
  have hEmp : empiricalLoss (incPath s) h = empiricalLoss s t := by
    unfold empiricalLoss
    congr 1
    exact Finset.sum_congr rfl (fun i _ => hErr (s i))
  have hPop : (∫ z, error (h z.1) z.2 ∂μ) = populationLoss p t := by
    rw [show μ = μ₀.map inc from rfl,hEmb.integral_map _,deviationLaw_integral p]
    unfold populationLoss
    exact congrArg p.expect (funext hErr)
  refine ⟨h,hh,?_⟩
  change |empiricalLoss (incPath s) h-(∫ z, error (h z.1) z.2 ∂μ)| =
    |empiricalLoss s t-populationLoss p t|
  rw [hEmp,hPop]

/-- A graph-shattering witness yields the sharp lower rate on a measurable
space with measurable singletons, using finitely supported hard laws. -/
theorem measuredUniformDeviation_graph_lower {X Y : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {H : Set (X → Y)} {d n : ℕ} (hn : 0 < n) (hd : 0 < d)
    {x : Fin d → X} (hx : GraphShatters H x) :
    (1/32 : ℝ)*min 1 (Real.sqrt ((d : ℝ)/n)) ≤ measuredUniformDeviation H n := by
  have hi := hx.injective
  obtain ⟨lab,hreal⟩ := hx
  choose rep hrep heq using hreal
  let Y₀ : Finset Y := (Finset.univ.image lab) ∪
    (Finset.univ : Finset (Fin d → Bool)).biUnion (fun b => Finset.univ.image (fun i => rep b (x i)))
  have hlab (i : Fin d) : lab i ∈ Y₀ :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hmem (b : Fin d → Bool) (i : Fin d) : rep b (x i) ∈ Y₀ :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨b,Finset.mem_univ _,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
  let r (b : Fin d → Bool) (i : Fin d) : ↥Y₀ := ⟨rep b (x i),hmem b i⟩
  let T := Set.range r
  have hT : T.Nonempty := Set.range_nonempty r
  have hW : GraphShatters T (id : Fin d → Fin d) := by
    refine ⟨fun i => ⟨lab i,hlab i⟩,fun b => ⟨r b,⟨b,rfl⟩,fun i => ?_⟩⟩
    exact ⟨fun h => (heq b i).mp (congrArg Subtype.val h),
      fun h => Subtype.ext ((heq b i).mpr h)⟩
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  letI : Nonempty ↥Y₀ := ⟨⟨lab ⟨0,hd⟩,hlab ⟨0,hd⟩⟩⟩
  let ix : Fin d ↪ X := ⟨x,hi⟩
  let iy : ↥Y₀ ↪ Y := ⟨Subtype.val,Subtype.val_injective⟩
  refine (uniformDeviation_graph_lower hn hd hW).trans
    (finite_uniformDeviation_le_measured ix iy hT ?_ hn)
  rintro _ ⟨b,rfl⟩
  exact ⟨rep b,hrep b,fun _ => rfl⟩

/-- The positive-graph-dimension assertion of Theorem 4.1 for countable
discrete measurable instance and label spaces. -/
theorem measuredUniformDeviation_logFree_two_sided {X Y : Type*} [Countable X] [Countable Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {H : Set (X → Y)} {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (hG : HasGraphDim H d) :
    (1/32 : ℝ)*min 1 (Real.sqrt ((d : ℝ)/n)) ≤ measuredUniformDeviation H n ∧
    measuredUniformDeviation H n ≤
      2*finiteRademacherChainConstant*min 1 (Real.sqrt ((d : ℝ)/n)) := by
  obtain ⟨x,hx⟩ := hG.1
  exact ⟨measuredUniformDeviation_graph_lower hn hd hx,
    measuredUniformDeviation_logFree_upper hd hn hG⟩

end LeanPapers.DirectSums.Risk
