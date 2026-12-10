import LeanPapers.LowRankCuts.BinaryJacobiEnergy
import LeanPapers.LowRankCuts.BinaryJacobiBisection

/-! The Jacobi control path, with a checked binary rotation matrix as output. -/

namespace LeanPapers.LowRankCuts

open scoped Matrix

abbrev BinaryMatrix (a b w : ℕ) := Matrix (Fin a) (Fin b) (BinaryFraction w)

def BinaryMatrix.Represents {a b w : ℕ} (A : BinaryMatrix a b w)
    (A₀ : Matrix (Fin a) (Fin b) ℚ) : Prop :=
  (∀ i j, (A i j).Valid) ∧ (∀ i j, (A i j).interpret = A₀ i j)

def BinaryMatrix.encode {a b : ℕ} (w : ℕ) (A : Matrix (Fin a) (Fin b) ℚ) : BinaryMatrix a b w :=
  fun i j => BinaryFraction.encodeRat w (A i j)

theorem BinaryMatrix.encode_spec {a b w : ℕ} (A : Matrix (Fin a) (Fin b) ℚ)
    (h : ∀ i j, RationalWordFits w (A i j)) : (BinaryMatrix.encode w A).Represents A :=
  ⟨fun i j => (BinaryFraction.encodeRat_spec (h i j)).1, fun i j => (BinaryFraction.encodeRat_spec (h i j)).2⟩

def binaryIdentity (m w : ℕ) : BinaryMatrix m m w := BinaryMatrix.encode w 1

theorem binaryIdentity_spec {m w : ℕ} (h : 2 ≤ w) :
    (binaryIdentity m w).Represents (1 : Matrix (Fin m) (Fin m) ℚ) := by
  apply BinaryMatrix.encode_spec
  intro i j
  rw [Matrix.one_apply]
  split
  · exact (show RationalWordFits 2 (1 : ℚ) by unfold RationalWordFits; decide).mono h
  · exact (show RationalWordFits 2 (0 : ℚ) by unfold RationalWordFits; decide).mono h

private def binaryFrameEntry {Rest : Type*} [DecidableEq Rest] {w : ℕ} (c s : BinaryFraction w) :
    Matrix (Bool ⊕ Rest) (Bool ⊕ Rest) (BinaryFraction w)
  | .inl false, .inl false | .inl true, .inl true => c
  | .inl false, .inl true => s.negate
  | .inl true, .inl false => s
  | .inr i, .inr j => if i = j then BinaryFraction.encodeRat w 1 else binaryFractionZero w
  | _, _ => binaryFractionZero w

def binaryPivotMatrix {m w : ℕ} {p q : Fin m} (h : p ≠ q) (c s : BinaryFraction w) :
    BinaryMatrix m m w :=
  (binaryFrameEntry c s).submatrix (pivotEquiv p q h).symm (pivotEquiv p q h).symm

theorem binaryPivotMatrix_spec {m w : ℕ} {p q : Fin m} (h : p ≠ q) (c s : BinaryFraction w)
    (hc : c.Valid) (hs : s.Valid) {t : ℚ} (hce : c.interpret = rationalCos t)
    (hse : s.interpret = rationalSin t) (hw : 2 ≤ w) :
    (binaryPivotMatrix h c s).Represents ((rationalPivotRotation t).submatrix
      (pivotEquiv p q h).symm (pivotEquiv p q h).symm) := by
  obtain ⟨hz, hzv⟩ := binaryFractionZero_spec (n := w) (by omega)
  have h₁ : RationalWordFits 2 (1 : ℚ) := by unfold RationalWordFits; decide
  obtain ⟨hov, hoe⟩ := BinaryFraction.encodeRat_spec (h₁.mono hw)
  suffices hstep : ∀ i j : Bool ⊕ PivotRest p q, (binaryFrameEntry c s i j).Valid ∧
      (binaryFrameEntry c s i j).interpret = rationalPivotRotation t i j by
    exact ⟨fun i j => (hstep _ _).1, fun i j => (hstep _ _).2⟩
  intro i j
  rcases i with (i | i) <;> rcases j with (j | j)
  · cases i <;> cases j
    · exact ⟨hc, hce⟩
    · exact ⟨hs, s.negate_value.trans (congrArg Neg.neg hse)⟩
    · exact ⟨hs, hse⟩
    · exact ⟨hc, hce⟩
  · cases i <;> exact ⟨hzv, hz⟩
  · cases j <;> exact ⟨hzv, hz⟩
  · by_cases h : i = j
    · simpa only [binaryFrameEntry, rationalPivotRotation, if_pos h] using And.intro hov hoe
    · simpa only [binaryFrameEntry, rationalPivotRotation, if_neg h] using And.intro hzv hz

def binaryJacobiRound {m w : ℕ} (A : BinaryMatrix m m w) (τ : BinaryFraction w) (depth : ℕ) :
    BinaryWork (Option (BinaryMatrix m m w)) :=
  let stop := binaryJacobiStop A τ
  match stop.value with
  | none => ⟨none, stop.gates⟩
  | some true => ⟨some (binaryIdentity m w), stop.gates⟩
  | some false =>
    let pivot := binaryLargestPivot A
    match pivot.value with
    | none => ⟨some (binaryIdentity m w), stop.gates + pivot.gates⟩
    | some (p, q) =>
      if h : p ≠ q then
        let coeff := binaryJacobiCoefficients (A p q) (A p p) (A q q) depth
        ⟨coeff.value.map (fun (c, s) => binaryPivotMatrix h c s),
          stop.gates + pivot.gates + coeff.gates + m ^ 2⟩
      else ⟨none, stop.gates + pivot.gates⟩

def binaryJacobiRoundGateBound (m w depth : ℕ) : ℕ :=
  binaryJacobiStopGateBound m w + m ^ 2 * binaryComparisonGateBound w +
    binaryJacobiCoefficientsGateBound w depth + m ^ 2

theorem binaryJacobiRound_spec {m w : ℕ} (A : BinaryMatrix m m w)
    (A₀ : Matrix (Fin m) (Fin m) ℚ) (hr : A.Represents A₀)
    {D : ℤ} (hD : 0 < D) {p b : ℕ} (hcap : D ≤ (2 : ℤ) ^ p)
    (hclear : ∀ i j, ClearsDenominator D (A₀ i j)) (hmag : ∀ i j, |A₀ i j| ≤ (2 : ℚ) ^ b)
    (henergy : matrixEntryRegisterWidth (m * m) p p b b ≤ w)
    (τ : BinaryFraction w) (hτ : τ.Valid) (ht : RationalWordFits w (τ.interpret ^ 2)) (depth : ℕ)
    (hw : RationalExpression.width (fractionWidth (p + b + 1) + depth + 3) 7 ≤ w) :
    ∃ Q, (binaryJacobiRound A τ depth).value = some Q ∧
      Q.Represents (rationalJacobiRound A₀ τ.interpret depth) ∧
      (binaryJacobiRound A τ depth).gates ≤ binaryJacobiRoundGateBound m w depth := by
  have hw₁ : 2 ≤ w := by
    have h := (RationalExpression.width_mono (n := fractionWidth (p + b + 1) + depth + 3)
      (show 0 ≤ 7 by decide)).trans hw
    rw [RationalExpression.width_zero] at h
    omega
  obtain ⟨hs, hsg⟩ := binaryJacobiStop_spec A A₀ hr.1 hr.2 hD hcap hclear hmag henergy τ hτ ht
  by_cases hstop : rationalOffEnergy A₀ ≤ τ.interpret ^ 2
  · rw [decide_eq_true hstop] at hs
    refine ⟨binaryIdentity m w, ?_, ?_, ?_⟩
    · simp only [binaryJacobiRound, hs]
    · simpa only [rationalJacobiRound, if_pos hstop] using binaryIdentity_spec (m := m) hw₁
    · simp only [binaryJacobiRound, hs, binaryJacobiRoundGateBound]
      omega
  · rw [decide_eq_false hstop] at hs
    obtain ⟨hp, hpg⟩ := binaryLargestPivot_spec A A₀ hr.1 hr.2
    cases hp₀ : largestRationalPivot A₀ with
    | none =>
      rw [hp₀] at hp
      refine ⟨binaryIdentity m w, ?_, ?_, ?_⟩
      · simp only [binaryJacobiRound, hs, hp]
      · rw [rationalJacobiRound, if_neg hstop]
        split
        · exact binaryIdentity_spec hw₁
        · rename_i _ _ hh
          rw [hp₀] at hh
          contradiction
      · simp only [binaryJacobiRound, hs, hp, binaryJacobiRoundGateBound]
        omega
    | some pq =>
      obtain ⟨i, j⟩ := pq
      have hij := (largestRationalPivot_spec hp₀).1
      rw [hp₀] at hp
      have hf (i j : Fin m) : RationalWordFits (p + b + 1) (A i j).interpret := by
        rw [hr.2 i j]
        exact (rationalEncodingBound_of_common_den hD hcap (hclear i j) (hmag i j)).wordFits_of_le
          (by omega) le_rfl
      obtain ⟨c, s, hc, hcv, hsv, hce, hse, hcg⟩ := binaryJacobiCoefficients_spec
        (A i j) (A i i) (A j j) depth (hr.1 i j) (hr.1 i i) (hr.1 j j)
        (hf i j) (hf i i) (hf j j) hw
      rw [hr.2 i j, hr.2 i i, hr.2 j j] at hce hse
      refine ⟨binaryPivotMatrix hij c s, ?_, ?_, ?_⟩
      · simp only [binaryJacobiRound, hs, hp, dif_pos hij, hc, Option.map_some]
      · rw [rationalJacobiRound, if_neg hstop]
        split
        · rename_i hh
          rw [hp₀] at hh
          contradiction
        · rename_i i' j' hh
          rw [hp₀] at hh
          cases hh
          exact binaryPivotMatrix_spec hij c s hcv hsv hce hse hw₁
      · simp only [binaryJacobiRound, hs, hp, dif_pos hij, binaryJacobiRoundGateBound]
        omega

end LeanPapers.LowRankCuts
