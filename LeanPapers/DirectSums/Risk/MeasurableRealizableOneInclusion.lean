import LeanPapers.DirectSums.Risk.MeasurableOneInclusion
import Mathlib.MeasureTheory.Integral.Pi

/-! Symmetric test insertion followed by a measurable majority vote gives
a deterministic realizable learner from measurable ordered one-inclusion. -/

open MeasureTheory Filter
open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

private def majorityIndex {n : ℕ} (b : Fin (n+1) → Fin (n+1) → Bool) : Fin (n+1) :=
  if h : ∃ i, n+1 < 2 * ((Finset.univ : Finset (Fin (n+1))).filter (fun j => b i j)).card
  then Classical.choose h else 0

private def vote {Y : Type*} {n : ℕ} (v : Fin (n+1) → Y) : Y :=
  v (majorityIndex (fun i j => decide (v j = v i)))

private theorem vote_measurable {Q Y : Type*} [MeasurableSpace Q] [MeasurableSpace Y] [MeasurableEq Y]
    {n : ℕ} (v : Q → Fin (n+1) → Y) (hv : ∀ i, Measurable (fun q => v q i)) :
    Measurable (fun q => vote (v q)) := by
  have hb : Measurable (fun q i j => decide (v q j = v q i)) := measurable_pi_iff.mpr
    (fun i => measurable_pi_iff.mpr (fun j => Measurable.ite
      (measurableSet_eq_fun (hv j) (hv i)) measurable_const measurable_const))
  have hEval : Measurable (fun p : Fin (n+1) × Q => v p.2 p.1) :=
    measurable_from_prod_countable_right hv
  exact hEval.comp (((measurable_of_finite majorityIndex).comp hb).prodMk measurable_id)

private theorem sum_errors_eq_card {Y : Type*} {n : ℕ} (v : Fin n → Y) (y : Y) :
    ∑ i, error (v i) y = ((Finset.univ.filter (fun i => v i ≠ y)).card : ℝ) := by
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : v i = y <;> simp [error,h]

private theorem vote_error_le {Y : Type*} {n : ℕ} (v : Fin (n+1) → Y) (y : Y) :
    ((n+1 : ℕ) : ℝ) * error (vote v) y ≤ 2 * ∑ i, error (v i) y := by
  by_cases hy : vote v = y
  · rw [show error (vote v) y = 0 by simp [error,hy],mul_zero]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => error_nonneg _ _))
  · let S := (Finset.univ : Finset (Fin (n+1))).filter (fun i => v i = y)
    have hSize : 2*S.card ≤ n+1 := by
      by_contra! hLarge
      obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
      have hj' : v j = y := (Finset.mem_filter.mp hj).2
      let b (i j : Fin (n+1)) := decide (v j = v i)
      have hB : ∃ i, n+1 < 2*((Finset.univ : Finset (Fin (n+1))).filter (fun k => b i k)).card :=
        ⟨j,by simpa [b,hj',S] using hLarge⟩
      let i := majorityIndex b
      have hi : n+1 < 2*((Finset.univ : Finset (Fin (n+1))).filter (fun k => v k = v i)).card := by
        have hIndex : majorityIndex b = Classical.choose hB := dif_pos hB
        have he : n+1 < 2*((Finset.univ : Finset (Fin (n+1))).filter (fun k => b i k)).card := by
          simpa only [i,hIndex] using Classical.choose_spec hB
        simpa [b] using he
      let T := (Finset.univ : Finset (Fin (n+1))).filter (fun k => v k = v i)
      have hDis : Disjoint S T := Finset.disjoint_left.mpr (fun k hk ht =>
        hy (((Finset.mem_filter.mp ht).2).symm.trans ((Finset.mem_filter.mp hk).2)))
      have hUn : (S ∪ T).card ≤ n+1 := by
        simpa only [Finset.card_univ,Fintype.card_fin] using Finset.card_le_card (Finset.subset_univ (S ∪ T))
      rw [Finset.card_union_of_disjoint hDis] at hUn
      change n+1 < 2*T.card at hi
      omega
    let bad := (Finset.univ : Finset (Fin (n+1))).filter (fun i => v i ≠ y)
    have hPart : S.card + bad.card = n+1 := by
      simpa only [S,bad,Finset.card_univ,Fintype.card_fin] using
        (Finset.univ : Finset (Fin (n+1))).card_filter_add_card_filter_not (fun i => v i = y)
    rw [show error (vote v) y = 1 by simp [error,hy],mul_one,sum_errors_eq_card]
    exact_mod_cast (show n+1 ≤ 2*bad.card by omega)

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y]

omit [MeasurableEq Y] in
private theorem measurable_insertPool {n : ℕ} (i : Fin (n+1)) :
    Measurable (fun (q : LabeledSample X Y n × X) =>
      Fin.insertNth (α := fun _ : Fin (n+1) => X) i q.2 (fun j => (q.1 j).1)) := by
  apply measurable_pi_iff.mpr
  refine i.forall_iff_succAbove.mpr ⟨?_,fun j => ?_⟩
  · simpa only [Fin.insertNth_apply_same] using (measurable_snd : Measurable (Prod.snd : LabeledSample X Y n × X → X))
  · simpa only [Fin.insertNth_apply_succAbove] using
      (measurable_fst.comp ((measurable_pi_apply j).comp measurable_fst) :
        Measurable (fun q : LabeledSample X Y n × X => (q.1 j).1))

private theorem insert_test_measurePreserving {n : ℕ} (μ : Measure X) [IsProbabilityMeasure μ]
    (i : Fin (n+1)) :
    MeasurePreserving ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) 0).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) i).symm)
      (Measure.pi (fun _ : Fin (n+1) => μ)) (Measure.pi (fun _ : Fin (n+1) => μ)) :=
  (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i).symm.comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0)

/-- A measurable ordered-pool one-inclusion orientation with a pointwise
mistake budget, using only the held-out index and the visible labels. -/
def HasMeasurableOrderedOneInclusion (H : Set (X → Y)) (d n : ℕ) : Prop :=
    ∃ predict : (Fin (n+1) → X) → Fin (n+1) → (Fin n → Y) → Y,
      Measurable (fun q : Fin (n+1) × ((Fin (n+1) → X) × (Fin n → Y)) => predict q.2.1 q.1 q.2.2) ∧
      ∀ (x : Fin (n+1) → X) f, f ∈ H →
        ((Finset.univ : Finset (Fin (n+1))).filter
          (fun i => predict x i (DS.deleteCoord i (f ∘ x)) ≠ f (x i))).card ≤ d

set_option maxHeartbeats 600000 in
/-- Majority over symmetric insertions turns a measurable one-inclusion
orientation into a jointly measurable realizable iid learner. -/
theorem exists_measurable_realizableLearner_of_ordered_oneInclusion_rows {H : Set (X → Y)}
    {d n : ℕ} (hRule : HasMeasurableOrderedOneInclusion H d n) :
    ∃ A : Learner X Y n, Measurable (fun q : LabeledSample X Y n × X => A q.1 q.2) ∧
      ∀ μ : Measure (X × Y), IsProbabilityMeasure μ →
        (∀ᵐ x : Fin (n+1) → X × Y ∂Measure.pi (fun _ => μ),
          ∃ f ∈ H, ∀ i, (x i).2 = f (x i).1) →
        (∫ x : Fin (n+1) → X × Y, error (A (fun j => x j.succ) (x 0).1) (x 0).2
          ∂Measure.pi (fun _ => μ)) ≤ 2*(d : ℝ)/((n : ℝ)+1) := by
  obtain ⟨predict,hPredM,hPred⟩ := hRule
  let P (q : LabeledSample X Y n × X) (i : Fin (n+1)) :=
    predict (Fin.insertNth (α := fun _ : Fin (n+1) => X) i q.2 (fun j => (q.1 j).1)) i
      (fun j => (q.1 j).2)
  have hPM (i : Fin (n+1)) : Measurable (fun q => P q i) :=
    hPredM.comp (measurable_const.prodMk ((measurable_insertPool i).prodMk
      (measurable_pi_iff.mpr (fun j => measurable_snd.comp ((measurable_pi_apply j).comp measurable_fst)))))
  let A (s : LabeledSample X Y n) (x : X) := vote (P (s,x))
  refine ⟨A,vote_measurable P hPM,fun μ hμ hReal => ?_⟩
  letI : IsProbabilityMeasure μ := hμ
  let σ := Measure.pi (fun _ : Fin (n+1) => μ)
  let p (x : Fin (n+1) → X × Y) : LabeledSample X Y n × X := (fun j => x j.succ,(x 0).1)
  let e (i : Fin (n+1)) (x : Fin (n+1) → X × Y) := error (P (p x) i) (x 0).2
  let ℓ (i : Fin (n+1)) (x : Fin (n+1) → X × Y) := error
    (predict (fun j => (x j).1) i (DS.deleteCoord i (fun j => (x j).2))) (x i).2
  let a (x : Fin (n+1) → X × Y) := error (vote (P (p x))) (x 0).2
  have hpM : Measurable p := (measurable_pi_iff.mpr (fun j => measurable_pi_apply j.succ)).prodMk
    (measurable_fst.comp (measurable_pi_apply 0))
  have hInt (g h : (Fin (n+1) → X × Y) → Y) (hg : Measurable g) (hh : Measurable h) :
      Integrable (fun x => error (g x) (h x)) σ := by
    have hm : Measurable (fun x => error (g x) (h x)) :=
      Measurable.ite (measurableSet_eq_fun hg hh) measurable_const measurable_const
    exact (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ (fun x => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (error_nonneg _ _)] using error_le_one (g x) (h x)))
  have hEI (i : Fin (n+1)) : Integrable (e i) σ :=
    hInt _ _ ((hPM i).comp hpM) (measurable_snd.comp (measurable_pi_apply 0))
  have hLI (i : Fin (n+1)) : Integrable (ℓ i) σ := hInt _ _
    (hPredM.comp (measurable_const.prodMk ((measurable_pi_iff.mpr (fun j =>
        measurable_fst.comp (measurable_pi_apply j))).prodMk
        (measurable_pi_iff.mpr (fun j => measurable_snd.comp (measurable_pi_apply (i.succAbove j)))))))
    (measurable_snd.comp (measurable_pi_apply i))
  have haI : Integrable a σ :=
    hInt _ _ ((vote_measurable P hPM).comp hpM) (measurable_snd.comp (measurable_pi_apply 0))
  have hFact (i : Fin (n+1)) : (∫ x, e i x ∂σ) = ∫ x, ℓ i x ∂σ := by
    let E := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X × Y) 0).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X × Y) i).symm
    have hPool (x : Fin (n+1) → X × Y) : E x =
        Fin.insertNth (α := fun _ : Fin (n+1) => X × Y) i (x 0) (Fin.tail x) := by
      rfl
    have he (x : Fin (n+1) → X × Y) : e i x = ℓ i (E x) := by
      have hObs : DS.deleteCoord i (fun j => (E x j).2) = fun j : Fin n => (x j.succ).2 := by
        funext j
        change (E x (i.succAbove j)).2 = _
        rw [hPool,Fin.insertNth_apply_succAbove]
        rfl
      have hIns : (fun j => (E x j).1) = Fin.insertNth (α := fun _ : Fin (n+1) => X) i
          (x 0).1 (fun j => (x j.succ).1) := by
        apply funext
        apply (Fin.forall_iff_succAbove (P := fun j => (E x j).1 =
          Fin.insertNth (α := fun _ : Fin (n+1) => X) i (x 0).1 (fun k => (x k.succ).1) j) i).mpr
        constructor
        · rw [hPool,Fin.insertNth_apply_same,Fin.insertNth_apply_same]
        · intro k
          rw [hPool,Fin.insertNth_apply_succAbove,Fin.insertNth_apply_succAbove]
          rfl
      change error _ (x 0).2 =
        error (predict (fun j => (E x j).1) i (DS.deleteCoord i (fun j => (E x j).2))) (E x i).2
      rw [hObs,hIns,hPool,Fin.insertNth_apply_same]
    simp_rw [he]
    exact (insert_test_measurePreserving μ i).integral_comp' (ℓ i)
  have hSum : (∫ x, ∑ i, ℓ i x ∂σ) ≤ (d : ℝ) := by
    have he : ∀ᵐ x ∂σ, (∑ i, ℓ i x) ≤ (d : ℝ) := by
      filter_upwards [hReal] with x hx
      obtain ⟨f,hf,hx⟩ := hx
      let u (j : Fin (n+1)) := (x j).1
      have hxy : (fun j => (x j).2) = f ∘ u := funext hx
      change (∑ i, error (predict u i (DS.deleteCoord i (fun j => (x j).2))) (x i).2) ≤ (d : ℝ)
      rw [hxy]
      simp_rw [hx]
      have hCard : (∑ i, error (predict u i (DS.deleteCoord i (f ∘ u))) (f (u i))) =
          ((Finset.univ.filter (fun i => predict u i (DS.deleteCoord i (f ∘ u)) ≠ f (u i))).card : ℝ) := by
        rw [Finset.card_filter]
        push_cast
        apply Finset.sum_congr rfl
        intro i _
        by_cases hh : predict u i (DS.deleteCoord i (f ∘ u)) = f (u i) <;> simp [error,hh]
      rw [hCard]
      exact_mod_cast hPred u f hf
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono_ae (integrable_finset_sum Finset.univ (fun i _ => hLI i)) (integrable_const _) he
  have hProp := integral_mono (haI.const_mul ((n+1 : ℕ) : ℝ))
    ((integrable_finset_sum Finset.univ (fun i _ => hEI i)).const_mul 2)
    (fun x => vote_error_le (P (p x)) (x 0).2)
  rw [integral_const_mul,integral_const_mul,integral_finset_sum Finset.univ (fun i _ => hEI i)] at hProp
  simp_rw [hFact,← integral_finset_sum Finset.univ (fun i _ => hLI i)] at hProp
  have hn : 0 < (n : ℝ)+1 := by positivity
  apply (le_div_iff₀ hn).mpr
  change (∫ x, a x ∂σ) * ((n : ℝ)+1) ≤ 2*(d : ℝ)
  calc
    _ = ((n+1 : ℕ) : ℝ) * (∫ x, a x ∂σ) := by push_cast; ring
    _ ≤ _ := hProp.trans (mul_le_mul_of_nonneg_left hSum (by norm_num))

/-- A measurable deterministic one-inclusion rule yields the corresponding
IID graph-law bound when the concepts are measurable. -/
theorem exists_measurable_realizableLearner_of_ordered_oneInclusion {H : Set (X → Y)}
    (hMeas : ∀ f ∈ H, Measurable f) {d n : ℕ} (hRule : HasMeasurableOrderedOneInclusion H d n) :
    ∃ A : Learner X Y n, Measurable (fun q : LabeledSample X Y n × X => A q.1 q.2) ∧
      ∀ μ : Measure X, IsProbabilityMeasure μ → ∀ f ∈ H,
        (∫ x : Fin (n+1) → X, error (A (fun j => (x j.succ,f (x j.succ))) (x 0)) (f (x 0))
          ∂Measure.pi (fun _ => μ)) ≤ 2*(d : ℝ)/((n : ℝ)+1) := by
  obtain ⟨A,hA,hBound⟩ := exists_measurable_realizableLearner_of_ordered_oneInclusion_rows hRule
  refine ⟨A,hA,fun μ hμ f hf => ?_⟩
  letI := hμ
  let g : X → X × Y := fun x => (x,f x)
  let G (x : Fin (n+1) → X) := fun j => g (x j)
  let loss (x : Fin (n+1) → X × Y) := error (A (fun j => x j.succ) (x 0).1) (x 0).2
  have hg : Measurable g := measurable_id.prodMk (hMeas f hf)
  have hG : Measurable G := measurable_pi_iff.mpr (fun j => hg.comp (measurable_pi_apply j))
  have hMap : (Measure.pi (fun _ : Fin (n+1) => μ)).map G =
      Measure.pi (fun _ : Fin (n+1) => μ.map g) := Measure.pi_map_pi (fun _ => hg.aemeasurable)
  have hL : Measurable loss := Measurable.ite (measurableSet_eq_fun
    (hA.comp ((measurable_pi_iff.mpr (fun j => measurable_pi_apply j.succ)).prodMk
      (measurable_fst.comp (measurable_pi_apply 0)))) (measurable_snd.comp (measurable_pi_apply 0)))
    measurable_const measurable_const
  have hReal : ∀ᵐ x : Fin (n+1) → X × Y ∂Measure.pi (fun _ => μ.map g),
      ∃ t ∈ H, ∀ i, (x i).2 = t (x i).1 := by
    have hMatch : MeasurableSet {x : Fin (n+1) → X × Y | ∀ i, (x i).2 = f (x i).1} := by
      rw [show {x : Fin (n+1) → X × Y | ∀ i, (x i).2 = f (x i).1} =
          ⋂ i : Fin (n+1), {x | (x i).2 = f (x i).1} by ext x; simp]
      exact MeasurableSet.iInter (fun i : Fin (n+1) => measurableSet_eq_fun
        (measurable_snd.comp (measurable_pi_apply i))
        ((hMeas f hf).comp (measurable_fst.comp (measurable_pi_apply i))))
    rw [← hMap]
    filter_upwards [(ae_map_iff hG.aemeasurable hMatch).mpr (ae_of_all _ (fun _ _ => rfl))] with x hx
    exact ⟨f,hf,hx⟩
  change (∫ x, loss (G x) ∂Measure.pi (fun _ : Fin (n+1) => μ)) ≤ _
  rw [← integral_map hG.aemeasurable hL.aestronglyMeasurable,hMap]
  exact hBound (μ.map g) (Measure.isProbabilityMeasure_map hg.aemeasurable) hReal

/-- A countable pointwise loss core supplies the measurable orientation
needed for the actual iid candidate learner. -/
theorem exists_measurable_realizableLearner_le_twice_ds_div_succ {H : Set (X → Y)}
    (hH : H.Nonempty) (hMeas : ∀ f ∈ H, Measurable f) (hCore : HasCountableLossCore H)
    {d : ℕ} (hD : DS.AtMost H 1 d) [Nonempty Y] (n : ℕ) :
    ∃ A : Learner X Y n, Measurable (fun q : LabeledSample X Y n × X => A q.1 q.2) ∧
      ∀ μ : Measure X, IsProbabilityMeasure μ → ∀ f ∈ H,
        (∫ x : Fin (n+1) → X, error (A (fun j => (x j.succ,f (x j.succ))) (x 0)) (f (x 0))
          ∂Measure.pi (fun _ => μ)) ≤ 2*(d : ℝ)/((n : ℝ)+1) :=
  exists_measurable_realizableLearner_of_ordered_oneInclusion hMeas
    (exists_measurable_ordered_oneInclusion (n := n) hH hMeas hCore hD)

end LeanPapers.DirectSums.Risk
