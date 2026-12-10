import LeanPapers.DirectSums.Risk.MeasurableReserveMenu
import LeanPapers.DirectSums.Risk.CountableIIDMeasure

/-! Reserve rounding for one actual iid training sample with a test coordinate. -/

open MeasureTheory Set
open scoped Classical

noncomputable section

namespace LeanPapers.DirectSums.Risk

/-- Splitting a finite iid sample into two consecutive independent blocks. -/
theorem iid_split_training_blocks {Z : Type*} [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] (m n : ℕ) :
    MeasurePreserving (fun s : Fin (m+n) → Z => (s ∘ Fin.castAdd n,s ∘ Fin.natAdd m))
      (Measure.pi (fun _ : Fin (m+n) => D))
      ((Measure.pi (fun _ : Fin m => D)).prod (Measure.pi (fun _ : Fin n => D))) := by
  let e : Fin m ⊕ Fin n ≃ Fin (m+n) := finSumFinEquiv
  have hReindex := measurePreserving_piCongrLeft (fun _ : Fin m ⊕ Fin n => D) e.symm
  have hE : (⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin m ⊕ Fin n => Z) e.symm)) =
      fun s i => s (e i) := by
    funext s i
    simpa only [e.symm_apply_apply] using
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin m ⊕ Fin n => Z) e.symm s (e i)
  rw [hE] at hReindex
  have hSplit := measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => D)
  exact hSplit.comp hReindex

/-- Separate the two training blocks and the test observation in a test-first iid tuple. -/
theorem iid_split_reserve_test {Z : Type*} [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] (m n : ℕ) :
    MeasurePreserving (fun s : Fin (m+n+1) → Z =>
      (Fin.tail s ∘ Fin.natAdd m, (Fin.tail s ∘ Fin.castAdd n,s 0)))
      (Measure.pi (fun _ : Fin (m+n+1) => D))
      ((Measure.pi (fun _ : Fin n => D)).prod ((Measure.pi (fun _ : Fin m => D)).prod D)) := by
  let R := Measure.pi (fun _ : Fin m => D)
  let C := Measure.pi (fun _ : Fin n => D)
  have hTest := measurePreserving_piFinSuccAbove (fun _ : Fin (m+n+1) => D) 0
  have hBlocks := (MeasurePreserving.id D).prod (iid_split_training_blocks D m n)
  have hMove : MeasurePreserving Prod.swap (D.prod (R.prod C)) ((R.prod C).prod D) :=
    Measure.measurePreserving_swap
  have hSwap : MeasurePreserving Prod.swap (R.prod C) (C.prod R) := Measure.measurePreserving_swap
  exact (measurePreserving_prodAssoc C R D).comp
    ((hSwap.prod (MeasurePreserving.id D)).comp (hMove.comp (hBlocks.comp hTest)))

/-- Independent reserve observations can simulate an actual measurable
predictive menu on the regular training sample and test input. The bound
uses the same population loss and comparator infimum as Theorem 3.2. -/
theorem exists_measurable_reserve_agnosticLearner {X Y W : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace X] [StandardBorelSpace Y]
    [MeasurableEq Y] [Fintype W] [Nonempty W] {n : ℕ} (k : ℕ)
    (labels : (LabeledSample X Y n × X) → W → Y) (p : (LabeledSample X Y n × X) → Law W)
    (hLabels : ∀ i, Measurable (fun q => labels q i)) (hMass : ∀ i, Measurable (fun q => (p q).mass i)) :
    ∃ A : Learner X Y ((k+1)+n),
      Measurable (fun sx : LabeledSample X Y ((k+1)+n) × X => A sx.1 sx.2) ∧
      ∀ (D : Measure (X×Y)), IsProbabilityMeasure D → ∀ H : Set (X → Y),
        measuredAgnosticExcess H D A ≤
          (∫ s : Fin n → X×Y, ∫ z,
              1-menuLabelMass (labels (s,z.1)) (p (s,z.1)) z.2 ∂D ∂Measure.pi (fun _ => D)) -
            sInf ((fun h : X → Y => ∫ z, error (h z.1) z.2 ∂D) '' H) + 2/((k:ℝ)+1) := by
  obtain ⟨B,hBM,hB⟩ := exists_measurable_reserveMenuDecoder (X := X) (Y := Y) labels p hLabels hMass k
  let A : Learner X Y ((k+1)+n) := fun s x =>
    B (s ∘ Fin.castAdd n) (s ∘ Fin.natAdd (k+1),x)
  refine ⟨A,?_,fun D hD H => ?_⟩
  · have hr : Measurable (fun sx : LabeledSample X Y ((k+1)+n) × X =>
        sx.1 ∘ Fin.castAdd n) := measurable_pi_iff.mpr fun i =>
      (measurable_pi_apply (Fin.castAdd n i)).comp measurable_fst
    have hc : Measurable (fun sx : LabeledSample X Y ((k+1)+n) × X =>
        sx.1 ∘ Fin.natAdd (k+1)) := measurable_pi_iff.mpr fun i =>
      (measurable_pi_apply (Fin.natAdd (k+1) i)).comp measurable_fst
    exact hBM.comp (hr.prodMk (hc.prodMk measurable_snd))
  letI := hD
  let C := Measure.pi (fun _ : Fin n => D)
  let R := Measure.pi (fun _ : Fin (k+1) => D)
  let F (s : (Fin n → X×Y) × ((Fin (k+1) → X×Y) × (X×Y))) := error (B s.2.1 (s.1,s.2.2.1)) s.2.2.2
  have hF : Measurable F := by
    have hp : Measurable (fun s : (Fin n → X×Y) × ((Fin (k+1) → X×Y) × (X×Y)) =>
        B s.2.1 (s.1,s.2.2.1)) := hBM.comp
      ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd))))
    exact Measurable.ite (measurableSet_eq_fun hp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
      measurable_const measurable_const
  have hI : Integrable F (C.prod (R.prod D)) := (integrable_const (1:ℝ)).mono' hF.aestronglyMeasurable
    (ae_of_all _ (fun s => by
      rw [Real.norm_eq_abs,abs_of_nonneg (error_nonneg _ _)]
      exact error_le_one _ _))
  have hFub : (∫ s : Fin ((k+1)+n+1) → X×Y, error (A (Fin.tail s) (s 0).1) (s 0).2 ∂Measure.pi (fun _ => D)) =
      ∫ c, ∫ r, ∫ z, error (B r (c,z.1)) z.2 ∂D ∂R ∂C := by
    let e (s : Fin ((k+1)+n+1) → X×Y) :=
      (Fin.tail s ∘ Fin.natAdd (k+1), (Fin.tail s ∘ Fin.castAdd n,s 0))
    have hP := iid_split_reserve_test D (k+1) n
    change (∫ s, F (e s) ∂Measure.pi (fun _ => D)) = _
    rw [← integral_map hP.measurable.aemeasurable hF.aestronglyMeasurable,hP.map_eq,integral_prod _ hI]
    apply integral_congr_ae
    filter_upwards [hI.prod_right_ae] with c hc
    exact integral_prod _ hc
  let loss (c : Fin n → X×Y) (z : X×Y) := 1-menuLabelMass (labels (c,z.1)) (p (c,z.1)) z.2
  have hm (i : W) : Measurable (fun cz : (Fin n → X×Y) × (X×Y) => (p (cz.1,cz.2.1)).mass i) :=
    (hMass i).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hLossM : Measurable (Function.uncurry loss) := by
    apply Measurable.const_sub
    unfold menuLabelMass
    exact Finset.measurable_sum _ (fun i _ => Measurable.ite
      (measurableSet_eq_fun ((hLabels i).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
        (measurable_snd.comp measurable_snd)) (hm i) measurable_const)
  have hLossIn : Integrable (Function.uncurry loss) (C.prod D) := (integrable_const (1:ℝ)).mono'
    hLossM.aestronglyMeasurable (ae_of_all _ (fun ⟨c,z⟩ => by
      change ‖1-menuLabelMass (labels (c,z.1)) (p (c,z.1)) z.2‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (menuLabelMass_le_one _ _ _))]
      exact sub_le_self _ (menuLabelMass_nonneg _ _ _)))
  have hL (c : Fin n → X×Y) :
      (∫ r, ∫ z, error (B r (c,z.1)) z.2 ∂D ∂R) ≤ (∫ z, loss c z ∂D)+2/((k:ℝ)+1) :=
    hB D hD (fun x => (c,x)) (measurable_const.prodMk measurable_id)
  have hI' : Integrable (fun c => ∫ r, ∫ z, error (B r (c,z.1)) z.2 ∂D ∂R) C := by
    apply hI.integral_prod_left.congr
    filter_upwards [hI.prod_right_ae] with c hc
    exact (integral_prod _ hc)
  have hLossLeft : Integrable (fun c => ∫ z, loss c z ∂D) C := hLossIn.integral_prod_left
  have h := integral_mono hI' (hLossLeft.add (integrable_const _)) hL
  change _ ≤ ∫ c, (∫ z, loss c z ∂D) + 2/((k:ℝ)+1) ∂C at h
  rw [integral_add hLossLeft (integrable_const _),integral_const,probReal_univ,one_smul] at h
  unfold measuredAgnosticExcess
  rw [hFub]
  linarith only [h]

end LeanPapers.DirectSums.Risk
