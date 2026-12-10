import LeanPapers.DirectSums.Risk.FixedMarginalStandardCircleIidUpper

/-! Exact circle identification failure under the iid law. -/

namespace LeanPapers.DirectSums.Risk.StandardCircle

open Set Filter MeasureTheory
open scoped ENNReal

noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
local instance : IsProbabilityMeasure haar := ⟨by simp [haar]⟩

private theorem anchor_mass (a : Weights) : inputLaw a {anchor} = a.w := by
  classical
  have hp : ordinary ⁻¹' ({anchor} : Set Input) = ∅ := by
    ext x
    simp [ordinary,anchor]
  rw [inputLaw,Measure.add_apply,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
    Measure.smul_apply,Measure.map_apply ordinary_embedding.measurable (measurableSet_singleton _),hp]
  simp [marker,anchor]

theorem ordinary_mass_zero (a : Weights) (x : G) : inputLaw a {ordinary x} = 0 := by
  classical
  have hp : ordinary ⁻¹' {ordinary x} = {x} := by ext z; simp [ordinary]
  have hH : haar {x} = 0 := by
    rw [← (Metric.closedBall_zero : Metric.closedBall x 0 = {x}),AddCircle.volume_closedBall]
    norm_num
  rw [inputLaw,Measure.add_apply,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
    Measure.smul_apply,Measure.map_apply ordinary_embedding.measurable (measurableSet_singleton _),hp,hH]
  simp [ordinary,marker,anchor]

private def support : Set Input := {anchor} ∪ {marker} ∪ Set.range ordinary

private theorem inputLaw_support_ae (a : Weights) : ∀ᵐ x ∂inputLaw a, x ∈ support := by
  classical
  rw [ae_iff]
  have hS : MeasurableSet supportᶜ :=
    ((measurableSet_singleton _).union (measurableSet_singleton _) |>.union
      ordinary_embedding.measurableSet_range).compl
  change inputLaw a supportᶜ = 0
  have hp : ordinary ⁻¹' supportᶜ = ∅ := by ext x; simp [support]
  rw [inputLaw,Measure.add_apply,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
    Measure.smul_apply,Measure.map_apply ordinary_embedding.measurable hS,hp]
  simp [Measure.dirac_apply,support]

theorem inputLaw_cases_ae (a : Weights) :
    ∀ᵐ x ∂inputLaw a, x = anchor ∨ x.1 = 1 ∨ x.1 = 2 := by
  filter_upwards [inputLaw_support_ae a] with x hx
  rcases hx with (h | h) | ⟨z,h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl (congrArg Prod.fst h))
  · exact Or.inr (Or.inr (congrArg Prod.fst h).symm)

private theorem two_eval_preserving (a : Weights) {n : ℕ} {i j : Fin (n+1)} (hij : i ≠ j) :
    MeasurePreserving (fun xs : Fin (n+1) → Input => (xs i,xs j))
      (Measure.pi (fun _ => inputLaw a)) ((inputLaw a).prod (inputLaw a)) := by
  obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hij.symm
  have h := (MeasurePreserving.id (inputLaw a)).prod
    (measurePreserving_eval (μ := fun _ : Fin n => inputLaw a) k)
  convert h.comp (measurePreserving_piFinSuccAbove (fun _ => inputLaw a) i) using 1
  funext xs
  exact Prod.ext rfl (congrArg xs hk.symm)

private def circleCollision : Set (Input × Input) := {z | z.1.1 = 2 ∧ z.1 = z.2}

private theorem circleCollision_measurable : MeasurableSet circleCollision :=
  (measurableSet_eq_fun (measurable_fst.comp measurable_fst) measurable_const).inter
    (measurableSet_eq_fun measurable_fst measurable_snd)

private theorem circleCollision_null (a : Weights) :
    ((inputLaw a).prod (inputLaw a)) circleCollision = 0 := by
  rw [Measure.prod_apply circleCollision_measurable]
  have h (x : Input) : (inputLaw a) (Prod.mk x ⁻¹' circleCollision) = 0 := by
    by_cases hx : x.1 = 2
    · have he : Prod.mk x ⁻¹' circleCollision = {x} := by
        ext y
        simp [circleCollision,hx,eq_comm]
      rw [he,show x = ordinary x.2 from Prod.ext hx rfl]
      exact ordinary_mass_zero a x.2
    · have he : Prod.mk x ⁻¹' circleCollision = ∅ := by
        ext y
        simp [circleCollision,hx]
      rw [he,measure_empty]
  simp only [h,lintegral_zero]

private theorem no_circle_collision_ae (a : Weights) (n : ℕ) :
    ∀ᵐ xs ∂Measure.pi (fun _ : Fin (n+1) => inputLaw a),
      ∀ i j, i ≠ j → (xs i).1 = 2 → xs i ≠ xs j := by
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases h : i = j
  · filter_upwards with xs hh using False.elim (hh h)
  · have hNull : ∀ᵐ z ∂(inputLaw a).prod (inputLaw a), z ∉ circleCollision := by
      exact ae_iff.mpr (by simpa only [not_not,Set.setOf_mem_eq] using circleCollision_null a)
    filter_upwards [(two_eval_preserving a h).quasiMeasurePreserving.ae hNull] with xs hx _ htag heq
    exact hx ⟨htag,heq⟩

def allAnchors (n : ℕ) : Set (Fin (n+1) → Input) :=
  Set.univ.pi fun _ => {anchor}

@[simp] theorem allAnchors_mem {n : ℕ} {xs : Fin (n+1) → Input} :
    xs ∈ allAnchors n ↔ ∀ i, xs i = anchor := by simp [allAnchors]

theorem singleCircleEvent_mem {n : ℕ} {i : Fin (n+1)} {xs : Fin (n+1) → Input} :
    xs ∈ singleCircleEvent i ↔ (xs i).1 = 2 ∧ ∀ j, j ≠ i → xs j = anchor := by
  change (∀ j ∈ (Set.univ : Set (Fin (n+1))),
    xs j ∈ (if j = i then Set.range ordinary else {anchor})) ↔ _
  have hOrd (z : Input) : z ∈ Set.range ordinary ↔ z.1 = 2 :=
    ⟨fun ⟨x,hx⟩ => (congrArg Prod.fst hx).symm,fun h => ⟨z.2,Prod.ext h.symm rfl⟩⟩
  constructor
  · intro hx
    refine ⟨(hOrd _).mp ?_,fun j hj => ?_⟩
    · simpa only [if_pos rfl] using hx i (mem_univ _)
    · exact Set.mem_singleton_iff.mp (by simpa only [if_neg hj] using hx j (mem_univ _))
  · rintro ⟨hi,hj⟩ j _
    by_cases h : j = i
    · subst j
      simpa only [if_pos rfl] using (hOrd _).mpr hi
    · simpa only [if_neg h,Set.mem_singleton_iff] using hj j h

theorem allAnchors_probability (a : Weights) (n : ℕ) :
    (Measure.pi (fun _ : Fin (n+1) => inputLaw a)) (allAnchors n) = a.w^(n+1) := by
  rw [allAnchors,Measure.pi_pi]
  simp [anchor_mass]

theorem identifies_failure_ae_contained (a : Weights) (n : ℕ) :
    ∀ᵐ xs ∂Measure.pi (fun _ : Fin (n+1) => inputLaw a), ¬identifies xs →
      xs ∈ allAnchors n ∪ exactlyOneCircle n := by
  let μ := Measure.pi (fun _ : Fin (n+1) => inputLaw a)
  have hSupp : ∀ᵐ xs ∂μ, ∀ i, xs i ∈ support := by
    apply ae_all_iff.mpr
    intro i
    exact (measurePreserving_eval (μ := fun _ : Fin (n+1) => inputLaw a) i).quasiMeasurePreserving.ae
      (inputLaw_support_ae a)
  have hInc : ∀ᵐ xs ∂μ, xs ∈ ({xs | ¬identifies xs} : Set (Fin (n+1) → Input)) →
      xs ∈ allAnchors n ∪ exactlyOneCircle n := by
    filter_upwards [hSupp,no_circle_collision_ae a n] with xs hS hColl hbad
    have hNoM (i : Fin (n+1)) : (xs i).1 ≠ 1 := fun h => hbad (Or.inl ⟨i,h⟩)
    have hSplit (i : Fin (n+1)) : xs i = anchor ∨ (xs i).1 = 2 := by
      rcases hS i with (h | h) | ⟨x,hx⟩
      · exact Or.inl h
      · exact False.elim (hNoM i (congrArg Prod.fst h))
      · exact Or.inr ((congrArg Prod.fst hx).symm)
    by_cases hAny : ∃ i, (xs i).1 = 2
    · obtain ⟨i,hi⟩ := hAny
      apply Or.inr
      refine mem_iUnion.mpr ⟨i,singleCircleEvent_mem.mpr ⟨hi,fun j hj => ?_⟩⟩
      apply (hSplit j).resolve_right
      intro hJ
      have hs : (xs j).2 = (xs i).2 :=
        not_not.mp (fun h => hbad (Or.inr ⟨j,i,hJ,hi,h⟩))
      exact hColl j i hj hJ (Prod.ext (hJ.trans hi.symm) hs)
    · exact Or.inl (allAnchors_mem.mpr (fun i => (hSplit i).resolve_right (fun h => hAny ⟨i,h⟩)))
  exact hInc

theorem identifies_failure_measure_le (a : Weights) (n : ℕ) :
    (Measure.pi (fun _ : Fin (n+1) => inputLaw a)) {xs | ¬identifies xs} ≤
      a.w^(n+1) + ((n+1 : ℕ) : ℝ≥0∞)*(a.v*a.w^n) := by
  refine (measure_mono_ae (identifies_failure_ae_contained a n)).trans ((measure_union_le _ _).trans_eq ?_)
  change (Measure.pi (fun _ : Fin (n+1) => inputLaw a)) (allAnchors n) +
    (Measure.pi (fun _ : Fin (n+1) => inputLaw a)) (exactlyOneCircle n) = _
  rw [allAnchors_probability,exactlyOneCircle_probability]

/-- The actual iid deterministic one-task upper bound from Appendix A.4. -/
theorem recoveryPrediction_iidRisk_upper (a : Weights) {n : ℕ} {T : Set G} (t : Target T) :
    iidRisk (n := n) a (IidRule.deterministic (recoveryPrediction T)) t ≤
      a.w^(n+1) + ((n+1 : ℕ) : ℝ≥0∞)*(a.v*a.w^n) := by
  classical
  let bad := {xs : Fin (n+1) → Input | ¬identifies xs}
  have hM : MeasurableSet bad := (measurableSet_identifies n).compl
  have he : iidTrainTestError a (IidRule.deterministic (recoveryPrediction T)) t =
      bad.indicator (fun _ => a.p+a.v) := by
    funext xs
    rw [recoveryPrediction_testError]
    by_cases hx : identifies xs <;> simp [hx,bad]
  have hpv : a.p+a.v ≤ 1 := calc
    _ ≤ a.w+(a.p+a.v) := le_add_self
    _ = 1 := (add_assoc _ _ _).symm.trans a.total
  rw [iidRisk,he,lintegral_indicator_const hM]
  calc
    _ ≤ 1 * (Measure.pi (fun _ : Fin (n+1) => inputLaw a)) bad := by
      simpa only [mul_comm] using mul_le_mul_right hpv ((Measure.pi (fun _ : Fin (n+1) => inputLaw a)) bad)
    _ ≤ _ := by simpa only [one_mul] using identifies_failure_measure_le a n

end

end LeanPapers.DirectSums.Risk.StandardCircle

