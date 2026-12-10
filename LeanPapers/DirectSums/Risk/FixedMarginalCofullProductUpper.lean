import LeanPapers.DirectSums.Risk.FixedMarginalCofullProductRule

/-! Integrating the dominant-constant guarantee under the marked iid law. -/

namespace LeanPapers.DirectSums.Risk.CofullMarker

open Set MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

local instance : MeasurableSpace G := fixedMarginalCofullIdeal.space

/-- All sample-coordinate entries use the same marked marginal. -/
def markedProductTrain (r n : ℕ) : Measure (Fin r × Fin n → Point) :=
  Measure.pi (fun _ : Fin r × Fin n => marginal)

instance markedProductTrain_probability (r n : ℕ) : IsProbabilityMeasure (markedProductTrain r n) := by
  unfold markedProductTrain
  infer_instance

private def rowMarkerFree {r n : ℕ} (j : Fin r) : Set (Fin r × Fin n → Point) :=
  univ.pi (fun i => if i.1 = j then Set.range Sum.inl else univ)

private theorem rowMarkerFree_measurable {r n : ℕ} (j : Fin r) :
    MeasurableSet (rowMarkerFree (n := n) j) := by
  apply MeasurableSet.univ_pi
  intro i
  split
  · rw [← image_univ]
    exact MeasurableSet.univ.inl_image
  · exact MeasurableSet.univ

private theorem rowMarkerFree_mass {r n : ℕ} (j : Fin r) :
    markedProductTrain r n (rowMarkerFree j) = (1/2 : ℝ≥0∞)^n := by
  classical
  have hOrd : marginal (Set.range Sum.inl) = 1/2 := by
    rw [← image_univ,marginal_ordinary_image MeasurableSet.univ]
    simp
  unfold markedProductTrain rowMarkerFree
  rw [Measure.pi_pi,Fintype.prod_prod_type]
  have he (i : Fin r) : (∏ _ : Fin n,
      marginal (if i = j then Set.range Sum.inl else univ)) =
      if i = j then (1/2 : ℝ≥0∞)^n else 1 := by
    by_cases hi : i = j <;> simp [hi,hOrd]
  simp [he]

private def markedBadSide (t : ConstantTarget) (u : Target) : Set Point :=
  match u with
  | .inl _ => ∅
  | .inr s => Sum.inl '' ((fun x => x+s) ⁻¹' constantPrefix t)

private theorem markedBadSide_measurable (t : ConstantTarget) (u : Target) :
    MeasurableSet (markedBadSide t u) := by
  cases u with
  | inl u => exact MeasurableSet.empty
  | inr s =>
    have hs : fixedMarginalCofullIdeal.null ((fun x => x+s) ⁻¹' constantPrefix t) :=
      (cofullSmall_translate_iff s _).mpr (constantPrefix_small t)
    exact ((fixedMarginalCofullIdeal.measurable_space_iff _).mpr (Or.inl hs)).inl_image

private theorem markedBadSide_null (t : ConstantTarget) (u : Target) :
    marginal (markedBadSide t u) = 0 := by
  cases u with
  | inl u => exact measure_empty
  | inr s =>
    have hs : fixedMarginalCofullIdeal.null ((fun x => x+s) ⁻¹' constantPrefix t) :=
      (cofullSmall_translate_iff s _).mpr (constantPrefix_small t)
    have hm : MeasurableSet ((fun x => x+s) ⁻¹' constantPrefix t) :=
      (fixedMarginalCofullIdeal.measurable_space_iff _).mpr (Or.inl hs)
    change marginal (Sum.inl '' ((fun x => x+s) ⁻¹' constantPrefix t)) = 0
    rw [marginal_ordinary_image hm,(fixedMarginalCofullIdeal.measure_eq_zero_iff _).mpr hs,mul_zero]

private def markedGoodRectangle {r n : ℕ} (targets : Fin r → Target) (t : ConstantTarget) :
    Set (Fin r × Fin n → Point) :=
  univ.pi (fun i => (markedBadSide t (targets i.1))ᶜ)

private theorem markedGoodRectangle_measurable {r n : ℕ} (targets : Fin r → Target)
    (t : ConstantTarget) : MeasurableSet (markedGoodRectangle (n := n) targets t) :=
  MeasurableSet.univ_pi (fun i => (markedBadSide_measurable t (targets i.1)).compl)

private theorem markedGoodRectangle_full {r n : ℕ} (targets : Fin r → Target)
    (t : ConstantTarget) : markedProductTrain r n (markedGoodRectangle targets t) = 1 := by
  unfold markedProductTrain markedGoodRectangle
  rw [Measure.pi_pi]
  have he (i : Fin r × Fin n) : marginal (markedBadSide t (targets i.1))ᶜ = 1 :=
    (prob_compl_eq_zero_iff (markedBadSide_measurable t (targets i.1)).compl).mp
      (by simpa using markedBadSide_null t (targets i.1))
  simp [he]

private theorem prefixProductPrediction_correct_of_marked_good {r n : ℕ}
    (targets : Fin r → Target) {j₀ : Fin r} {t₀ : ConstantTarget}
    (h₀ : targets j₀ = .inl t₀)
    (hRank : ∀ j t, targets j = .inl t → constantPrecedes t t₀)
    {x : Fin r × Fin (n+1) → Point} (hFree : x ∉ rowMarkerFree j₀)
    (hGood : x ∈ markedGoodRectangle targets t₀) :
    ∀ j q, prefixProductPrediction (trainingColumns targets (fun j i => x (j,i))) j q =
      targetLabel (targets j) q := by
  classical
  obtain ⟨z₀,hz₀⟩ : (dominantGoodRectangle (n := n+1) targets t₀).Nonempty := by
    by_contra! he
    have h := dominantGoodRectangle_full (n := n+1) targets t₀
    rw [he,measure_empty] at h
    exact zero_ne_one h
  let z (i : Fin r × Fin (n+1)) := match x i with
    | .inl u => u
    | .inr _ => z₀ i
  let mask (j : Fin r) (i : Fin (n+1)) := decide (x (j,i) = .inr ())
  have hFill : fillMarkerPattern mask z = fun j i => x (j,i) := by
    funext j i
    unfold fillMarkerPattern mask z
    cases h : x (j,i) with
    | inl u => simp
    | inr a => cases a; simp
  have hM : ∃ i, mask j₀ i = true := by
    by_contra! hf
    apply hFree
    intro a _
    change x a ∈ (if a.1 = j₀ then Set.range Sum.inl else univ)
    by_cases hj : a.1 = j₀
    · rw [if_pos hj]
      cases h : x a with
      | inl u => exact ⟨u,rfl⟩
      | inr y =>
        cases y
        have ha : (j₀,a.2) = a := Prod.ext hj.symm rfl
        exact False.elim (hf a.2 (by simp [mask,ha,h]))
    · simp [hj]
  have hZ : z ∈ dominantGoodRectangle targets t₀ := by
    intro i hi
    have h := hGood i hi
    change x i ∉ markedBadSide t₀ (targets i.1) at h
    cases hx : x i with
    | inr _ =>
      have h := hz₀ i hi
      simpa [z,hx] using h
    | inl u =>
      change z i ∈ (match targets i.1 with
        | .inl _ => univ
        | .inr s => (fun u => u+s) ⁻¹' (constantPrefix t₀)ᶜ)
      rw [show z i = u by simp [z,hx]]
      cases ht : targets i.1 with
      | inl t => simp only [mem_univ]
      | inr s =>
        change u+s ∉ constantPrefix t₀
        intro hu
        apply h
        rw [hx,ht]
        exact ⟨u,hu,rfl⟩
  simpa only [hFill] using prefixProductPrediction_on_dominant_rectangle
    targets mask h₀ hM hRank hZ

/-- Whole-vector test error of the prefix learner on a marked training
array. -/
def prefixProductTestError {r n : ℕ} (targets : Fin r → Target)
    (x : Fin r × Fin (n+1) → Point) : ℝ≥0∞ :=
  Measure.pi (fun _ : Fin r => marginal)
    {q : Fin r → Point |
      (fun j => prefixProductPrediction (trainingColumns targets (fun j i => x (j,i))) j (q j)) ≠
        (fun j => targetLabel (targets j) (q j))}

/-- The actual iid upper expected product error is at most (2^{-n})
for every positive sample size and target vector with a constant
coordinate. No joint measurability of the prediction rule is needed
for this upper Lebesgue integral bound. -/
theorem prefixProduct_upper_of_dominant {r n : ℕ}
    (targets : Fin r → Target) {j₀ : Fin r} {t₀ : ConstantTarget}
    (h₀ : targets j₀ = .inl t₀)
    (hRank : ∀ j t, targets j = .inl t → constantPrecedes t t₀) :
    ∫⁻ x, prefixProductTestError targets x ∂markedProductTrain r (n+1) ≤
      (1/2 : ℝ≥0∞)^(n+1) := by
  classical
  let A := rowMarkerFree (n := n+1) j₀
  let B := (markedGoodRectangle (n := n+1) targets t₀)ᶜ
  have hA : MeasurableSet A := rowMarkerFree_measurable j₀
  have hB : MeasurableSet B := (markedGoodRectangle_measurable targets t₀).compl
  have hNull : markedProductTrain r (n+1) B = 0 :=
    (prob_compl_eq_zero_iff (markedGoodRectangle_measurable targets t₀)).mpr
      (markedGoodRectangle_full targets t₀)
  calc
    _ ≤ ∫⁻ x, (A ∪ B).indicator 1 x ∂markedProductTrain r (n+1) := by
      apply lintegral_mono
      intro x
      by_cases h : x ∈ A ∪ B
      · rw [indicator_of_mem h]; exact prob_le_one
      · rw [indicator_of_notMem h]
        have hGood : x ∈ markedGoodRectangle targets t₀ := by
          by_contra hn
          exact h (Or.inr hn)
        have hFree : x ∉ rowMarkerFree j₀ := fun hA => h (Or.inl hA)
        have he := prefixProductPrediction_correct_of_marked_good targets h₀ hRank hFree hGood
        have heq : {q : Fin r → Point |
            (fun j => prefixProductPrediction (trainingColumns targets (fun j i => x (j,i))) j (q j)) ≠
              (fun j => targetLabel (targets j) (q j))} = ∅ := by
          ext q
          simp [funext (fun j => he j (q j))]
        rw [prefixProductTestError,heq,measure_empty]
    _ = markedProductTrain r (n+1) (A ∪ B) := lintegral_indicator_one (hA.union hB)
    _ ≤ markedProductTrain r (n+1) A + markedProductTrain r (n+1) B := measure_union_le A B
    _ = _ := by rw [hNull,add_zero]; exact rowMarkerFree_mass j₀

end

end LeanPapers.DirectSums.Risk.CofullMarker
