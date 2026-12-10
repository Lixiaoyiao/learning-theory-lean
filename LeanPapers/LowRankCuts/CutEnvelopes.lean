import LeanPapers.LowRankCuts.EnvelopeMoments
import LeanPapers.LowRankCuts.WidthTail

/-! The left, right and crossing Walsh factors in Claim B.13. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def selectModes (P : Cube I → Prop) (a : Cube I → ℂ) : Cube I → ℂ :=
  fun s => if P s then a s else 0

def leftModes (L : Finset I) (s : Cube I) : Prop := modeWithin L s

def rightModes (L : Finset I) (s : Cube I) : Prop := ¬modeWithin L s ∧ modeWithin Lᶜ s

def crossingModes (L : Finset I) (s : Cube I) : Prop := ¬modeWithin L s ∧ ¬modeWithin Lᶜ s

def hasCrossingMode (L : Finset I) (a : Cube I → ℂ) : Prop := ∃ s, crossingModes L s ∧ a s ≠ 0

def cutLeftPiece (L : Finset I) (a : Cube I → ℂ) := complexWalshExpansion (selectModes (leftModes L) a)

def cutRightPiece (L : Finset I) (a : Cube I → ℂ) := complexWalshExpansion (selectModes (rightModes L) a)

def cutCrossPiece (L : Finset I) (a : Cube I → ℂ) := complexWalshExpansion (selectModes (crossingModes L) a)

def regularCutSeparated (L : Finset I) (a : Cube I → ℂ) (x : Cube I) : ℂ :=
  (1+cutLeftPiece L a x)*(1+cutRightPiece L a x)

def regularCutCorrection (L : Finset I) (a : Cube I → ℂ) (x : Cube I) : ℂ :=
  cutCrossPiece L a x - cutLeftPiece L a x * cutRightPiece L a x

/-- This is the exact rank-one plus correction decomposition, with the
complex phase already incorporated in `a`. -/
theorem regularCut_decomposition (L : Finset I) (a : Cube I → ℂ) (x : Cube I) :
    1 + complexWalshExpansion a x = regularCutSeparated L a x + regularCutCorrection L a x := by
  have h (s : Cube I) : a s = selectModes (leftModes L) a s + selectModes (rightModes L) a s +
      selectModes (crossingModes L) a s := by
    by_cases hL : modeWithin L s <;> by_cases hR : modeWithin Lᶜ s <;>
      simp [selectModes, leftModes, rightModes, crossingModes, hL, hR]
  have hsum : complexWalshExpansion a x = cutLeftPiece L a x + cutRightPiece L a x + cutCrossPiece L a x := by
    simp only [cutLeftPiece, cutRightPiece, cutCrossPiece, complexWalshExpansion, ← Finset.sum_add_distrib,
      ← add_mul]
    exact Finset.sum_congr rfl (fun s _ => congrArg (fun z : ℂ => z * (walsh s x : ℂ)) (h s))
  rw [hsum]
  unfold regularCutSeparated regularCutCorrection
  ring

private theorem character_depends {S : Finset I} {s : Cube I} (hs : modeWithin S s) {x y : Cube I}
    (hxy : ∀ v ∈ S, x v = y v) : walsh s x = walsh s y := by
  unfold walsh
  apply Finset.prod_congr rfl
  intro v _
  cases h : s v
  · simp [walshBit]
  · rw [hxy v (hs v h)]

theorem maskedWalsh_depends {P : Cube I → Prop} {S : Finset I}
    (hP : ∀ s, P s → modeWithin S s) (a : Cube I → ℂ) {x y : Cube I}
    (hxy : ∀ v ∈ S, x v = y v) :
    complexWalshExpansion (selectModes P a) x = complexWalshExpansion (selectModes P a) y := by
  unfold complexWalshExpansion
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : P s
  · rw [character_depends (hP s hs) hxy]
  · simp only [selectModes, if_neg hs, zero_mul]

theorem cutLeft_depends (L : Finset I) (a : Cube I → ℂ) {x y : Cube I}
    (hxy : ∀ v ∈ L, x v = y v) : cutLeftPiece L a x = cutLeftPiece L a y :=
  maskedWalsh_depends (fun _ h => h) a hxy

theorem cutRight_depends (L : Finset I) (a : Cube I → ℂ) {x y : Cube I}
    (hxy : ∀ v ∈ Lᶜ, x v = y v) : cutRightPiece L a x = cutRightPiece L a y :=
  maskedWalsh_depends (fun _ h => h.2) a hxy

omit [Fintype I] [DecidableEq I] in
theorem envelopeCoeff_nonneg (B : Finset I) (s : Cube I) : 0 ≤ envelopeCoeff B s := by
  unfold envelopeCoeff
  split <;> positivity

omit [Fintype I] in
/-- Projecting an envelope to a cut side contributes the inverse power of
two from the omitted coordinates. -/
theorem projected_envelopeCoeff (B S : Finset I) (s : Cube I) :
    (if modeWithin S s then envelopeCoeff B s else 0) =
      dyadicMass (B \ S).card * envelopeCoeff (B∩S) s := by
  have hf : modeWithin (B∩S) s ↔ modeWithin B s ∧ modeWithin S s := by
    constructor
    · intro h
      exact ⟨fun v hv => (Finset.mem_inter.mp (h v hv)).1, fun v hv => (Finset.mem_inter.mp (h v hv)).2⟩
    · exact fun h v hv => Finset.mem_inter.mpr ⟨h.1 v hv, h.2 v hv⟩
  by_cases hS : modeWithin S s <;> by_cases hB : modeWithin B s
  · simp only [envelopeCoeff, hf, hS, hB, and_self, if_true]
    change dyadicMass B.card = dyadicMass (B\S).card * dyadicMass (B∩S).card
    rw [← dyadicMass_add, Finset.card_sdiff_add_card_inter]
  · simp [envelopeCoeff, hf, hS, hB]
  · simp [envelopeCoeff, hf, hS, hB]
  · simp [envelopeCoeff, hf, hS, hB]

variable {K : Type*} [Fintype K]

def positiveEnvelope (B : K → Finset I) (c : K → ℝ) (x : Cube I) : ℝ :=
  ∑ k, c k * allTrue (B k) x

omit [Fintype I] [DecidableEq I] in
theorem positiveEnvelope_nonneg (B : K → Finset I) (c : K → ℝ) (hc : ∀ i, 0 ≤ c i) (x : Cube I) :
    0 ≤ positiveEnvelope B c x :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (hc i) (allTrue_nonneg _ _))

omit [Fintype I] [DecidableEq I] in
theorem positiveEnvelope_depends (B : K → Finset I) (c : K → ℝ) (S : Finset I)
    (hB : ∀ i, B i ⊆ S) {x y : Cube I} (hxy : ∀ v ∈ S, x v = y v) :
    positiveEnvelope B c x = positiveEnvelope B c y := by
  unfold positiveEnvelope
  apply Finset.sum_congr rfl
  intro i _
  have he : (∀ v ∈ B i, x v = true) ↔ ∀ v ∈ B i, y v = true := by
    constructor
    · exact fun h v hv => (hxy v (hB i hv)).symm.trans (h v hv)
    · exact fun h v hv => (hxy v (hB i hv)).trans (h v hv)
  unfold allTrue indicator
  by_cases h : ∀ v ∈ B i, x v = true
  · rw [if_pos h, if_pos (he.mp h)]
  · rw [if_neg h, if_neg (fun hy => h (he.mpr hy))]

def cutSideEnvelope (L : Finset I) (B : K → Finset I) (c : K → ℝ) : Cube I → ℝ :=
  positiveEnvelope (fun i => B i ∩ L) (fun i => c i * dyadicMass (B i\L).card)

def cutCrossWeight (L : Finset I) (a : Cube I → ℂ) (c : K → ℝ) (i : K) : ℝ :=
  if hasCrossingMode L a then c i else 0

def cutCrossEnvelope (L : Finset I) (a : Cube I → ℂ) (B : K → Finset I) (c : K → ℝ) : Cube I → ℝ :=
  positiveEnvelope B (cutCrossWeight L a c)

def separatedEnvelope (L : Finset I) (B : K → Finset I) (c : K → ℝ) (x : Cube I) : ℝ :=
  (1+cutSideEnvelope L B c x)*(1+cutSideEnvelope Lᶜ B c x)

def correctionEnvelope (L : Finset I) (a : Cube I → ℂ) (B : K → Finset I) (c : K → ℝ)
    (x : Cube I) : ℝ := cutCrossEnvelope L a B c x + cutSideEnvelope L B c x * cutSideEnvelope Lᶜ B c x

theorem cutSide_majorized (S : Finset I) (B : K → Finset I) (c : K → ℝ)
    (hc : ∀ i, 0 ≤ c i) (a : Cube I → ℂ) (ha : ∀ s, ‖a s‖ ≤ ∑ i, c i * envelopeCoeff (B i) s)
    (P : Cube I → Prop) (hP : ∀ s, P s → modeWithin S s) :
    WalshMajorized (complexWalshExpansion (selectModes P a)) (cutSideEnvelope S B c) := by
  apply envelope_majorizes
  intro s
  by_cases hs : P s
  · simp only [selectModes, if_pos hs]
    refine (ha s).trans_eq ?_
    exact Finset.sum_congr rfl (fun i _ => by
      rw [mul_assoc, ← projected_envelopeCoeff, if_pos (hP s hs)])
  · simp only [selectModes, if_neg hs, norm_zero]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg
      (mul_nonneg (hc i) (dyadicMass_pos _).le) (envelopeCoeff_nonneg _ _))

theorem cutCross_majorized (L : Finset I) (B : K → Finset I) (c : K → ℝ)
    (hc : ∀ i, 0 ≤ c i) (a : Cube I → ℂ) (ha : ∀ s, ‖a s‖ ≤ ∑ i, c i*envelopeCoeff (B i) s) :
    WalshMajorized (cutCrossPiece L a) (cutCrossEnvelope L a B c) := by
  apply envelope_majorizes
  intro s
  by_cases hs : hasCrossingMode L a
  · simp only [cutCrossWeight, if_pos hs]
    by_cases h : crossingModes L s
    · simpa only [selectModes, if_pos h] using ha s
    · simp only [selectModes, if_neg h, norm_zero]
      exact Finset.sum_nonneg (fun i _ => mul_nonneg (hc i) (envelopeCoeff_nonneg _ _))
  · have he : selectModes (crossingModes L) a s = 0 := by
      unfold selectModes
      split
      · rename_i h
        exact not_not.mp (fun hn => hs ⟨s, h, hn⟩)
      · rfl
    simp [cutCrossWeight, hs, he]

theorem regularCut_majorized (L : Finset I) (B : K → Finset I) (c : K → ℝ)
    (hc : ∀ i, 0 ≤ c i) (a : Cube I → ℂ) (ha : ∀ s, ‖a s‖ ≤ ∑ i, c i*envelopeCoeff (B i) s) :
    WalshMajorized (regularCutSeparated L a) (separatedEnvelope L B c) ∧
      WalshMajorized (regularCutCorrection L a) (correctionEnvelope L a B c) := by
  have hL := cutSide_majorized L B c hc a ha (leftModes L) (fun _ h => h)
  have hR := cutSide_majorized Lᶜ B c hc a ha (rightModes L) (fun _ h => h.2)
  refine ⟨(WalshMajorized.one.add hL).mul (WalshMajorized.one.add hR), ?_⟩
  have hX := cutCross_majorized L B c hc a ha
  simpa only [regularCutCorrection, sub_eq_add_neg, correctionEnvelope] using hX.add (hL.mul hR).neg

end
end LeanPapers.LowRankCuts
