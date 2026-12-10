import LeanPapers.LowRankCuts.BinaryJacobiRound

/-! Eager matrix updates using the output registers of the preceding product. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix

theorem BinaryMatrix.Represents.transpose {a b w : ℕ} {A : BinaryMatrix a b w}
    {B : Matrix (Fin a) (Fin b) ℚ} (h : A.Represents B) :
    BinaryMatrix.Represents (Aᵀ : BinaryMatrix b a w) Bᵀ :=
  ⟨fun i j => h.1 j i, fun i j => h.2 j i⟩

def binaryMatrixMultiplyEntry {a m b w : ℕ} (A : BinaryMatrix a m w) (B : BinaryMatrix m b w)
    (i : Fin a) (j : Fin b) : BinaryWork (Option (BinaryFraction w)) :=
  let r := binaryReplay (dotProductTrace w (A i) (fun k => B k j) m (finiteCoordinateTape m)) []
  ⟨r.value.bind (readBinaryScalar · 0), r.gates⟩

def binaryMatrixMultiply {a m b w : ℕ} (A : BinaryMatrix a m w) (B : BinaryMatrix m b w) :
    BinaryWork (BinaryMatrix a b w) :=
  let rows := Vector.ofFn fun i => Vector.ofFn fun j => binaryMatrixMultiplyEntry A B i j
  let entries (i : Fin a) (j : Fin b) := (rows.get i).get j
  ⟨fun i j => (entries i j).value.getD (binaryFractionZero w), ∑ i, ∑ j, (entries i j).gates⟩

private theorem binaryMatrixMultiply_eq {a m b w : ℕ} (A : BinaryMatrix a m w) (B : BinaryMatrix m b w) :
    binaryMatrixMultiply A B =
      ⟨fun i j => (binaryMatrixMultiplyEntry A B i j).value.getD (binaryFractionZero w),
        ∑ i, ∑ j, (binaryMatrixMultiplyEntry A B i j).gates⟩ := by
  have hget {m : ℕ} {X : Type} (f : Fin m → X) (k : Fin m) :
      (Vector.ofFn f).get k = f k := Vector.getElem_ofFn k.isLt
  simp only [binaryMatrixMultiply, hget]

theorem binaryMatrixMultiply_spec {a m b w : ℕ} (A : BinaryMatrix a m w) (B : BinaryMatrix m b w)
    (A₀ : Matrix (Fin a) (Fin m) ℚ) (B₀ : Matrix (Fin m) (Fin b) ℚ)
    (ha : A.Represents A₀) (hb : B.Represents B₀)
    {D E : ℤ} (hD : 0 < D) (hE : 0 < E) {p q u v : ℕ}
    (hDp : D ≤ (2 : ℤ) ^ p) (hEq : E ≤ (2 : ℤ) ^ q)
    (hac : ∀ i j, ClearsDenominator D (A₀ i j)) (hbc : ∀ i j, ClearsDenominator E (B₀ i j))
    (ham : ∀ i j, |A₀ i j| ≤ (2 : ℚ) ^ u) (hbm : ∀ i j, |B₀ i j| ≤ (2 : ℚ) ^ v)
    (hw : matrixEntryRegisterWidth m p q u v ≤ w) :
    (binaryMatrixMultiply A B).value.Represents (A₀ * B₀) ∧
      (binaryMatrixMultiply A B).gates ≤ a * b * ((4 * m + 1) * registerInstructionGateBound w) := by
  have hentry (i : Fin a) (j : Fin b) :
      ∃ x, (binaryMatrixMultiplyEntry A B i j).value = some x ∧ x.Valid ∧
        x.interpret = (A₀ * B₀) i j ∧
        (binaryMatrixMultiplyEntry A B i j).gates ≤ (4 * m + 1) * registerInstructionGateBound w := by
    obtain ⟨x, rest, hval, hv, hvalue, hg⟩ := binaryReplay_matrixEntry A B i j (ha.1 i) (hb.1 · j)
      hD hE hDp hEq (fun k => (ha.2 i k).symm ▸ hac i k) (fun k => (hb.2 k j).symm ▸ hbc k j)
      (fun k => (ha.2 i k).symm ▸ ham i k) (fun k => (hb.2 k j).symm ▸ hbm k j) hw
    refine ⟨x, ?_, hv, hvalue.trans ?_, hg⟩
    · simp only [binaryMatrixMultiplyEntry, hval, Option.bind_some, readBinaryScalar]
      rfl
    · simp only [Matrix.mul_apply, Matrix.of_apply, ha.2, hb.2]
  constructor
  · constructor
    · intro i j
      obtain ⟨x, hv, hp, _, _⟩ := hentry i j
      simpa only [binaryMatrixMultiply_eq, hv, Option.getD_some] using hp
    · intro i j
      obtain ⟨x, hv, _, he, _⟩ := hentry i j
      simpa only [binaryMatrixMultiply_eq, hv, Option.getD_some] using he
  · rw [binaryMatrixMultiply_eq]
    change (∑ i, ∑ j, (binaryMatrixMultiplyEntry A B i j).gates) ≤ _
    calc
      _ ≤ ∑ _i : Fin a, ∑ _j : Fin b, (4 * m + 1) * registerInstructionGateBound w := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        obtain ⟨_, _, _, _, hg⟩ := hentry i j
        exact hg
      _ = _ := by simp; ring

def binaryJacobiUpdate {m w : ℕ} (B U : BinaryMatrix m m w) (τ : BinaryFraction w) (depth : ℕ) :
    BinaryWork (Option (BinaryMatrix m m w × BinaryMatrix m m w)) :=
  let rotation := binaryJacobiRound B τ depth
  match rotation.value with
  | none => ⟨none, rotation.gates⟩
  | some Q =>
    let left := binaryMatrixMultiply Qᵀ B
    let conjugate := binaryMatrixMultiply left.value Q
    let accumulated := binaryMatrixMultiply U Q
    ⟨some (conjugate.value, accumulated.value),
      rotation.gates + left.gates + conjugate.gates + accumulated.gates⟩

def binaryJacobiUpdateGateBound (m w depth : ℕ) : ℕ :=
  binaryJacobiRoundGateBound m w depth + 3 * (m * m * ((4 * m + 1) * registerInstructionGateBound w))

/-- Width requirements for the round control and the three dense products. -/
def binaryJacobiUpdateFits (m p u b w depth : ℕ) : Prop :=
  let e := jacobiSingleMapBits depth
  matrixEntryRegisterWidth (m * m) p p b b ≤ w ∧
  RationalExpression.width (fractionWidth (p + b + 1) + depth + 3) 7 ≤ w ∧
  matrixEntryRegisterWidth m e p 0 b ≤ w ∧
  matrixEntryRegisterWidth m (e + p) e (m + b) 0 ≤ w ∧
  matrixEntryRegisterWidth m u e 0 0 ≤ w

theorem binaryJacobiUpdate_spec {m w : ℕ} (B U : BinaryMatrix m m w)
    (B₀ U₀ : Matrix (Fin m) (Fin m) ℚ) (hB : B.Represents B₀) (hU : U.Represents U₀)
    {D F : ℤ} (hD : 0 < D) (hF : 0 < F) {p u b : ℕ} (hDp : D ≤ (2 : ℤ) ^ p)
    (hFu : F ≤ (2 : ℤ) ^ u)
    (hBc : ∀ i j, ClearsDenominator D (B₀ i j)) (hUc : ∀ i j, ClearsDenominator F (U₀ i j))
    (hBm : ∀ i j, |B₀ i j| ≤ (2 : ℚ) ^ b) (hUm : ∀ i j, |U₀ i j| ≤ 1)
    (τ : BinaryFraction w) (hτ : τ.Valid) (ht : RationalWordFits w (τ.interpret ^ 2)) (depth : ℕ)
    (hw : binaryJacobiUpdateFits m p u b w depth) :
    let Q₀ := rationalJacobiRound B₀ τ.interpret depth
    ∃ next map, (binaryJacobiUpdate B U τ depth).value = some (next, map) ∧
      next.Represents (Q₀ᵀ * B₀ * Q₀) ∧ map.Represents (U₀ * Q₀) ∧
      (binaryJacobiUpdate B U τ depth).gates ≤ binaryJacobiUpdateGateBound m w depth := by
  obtain ⟨henergy, hpivot, hleft, hright, hmap⟩ := hw
  let Q₀ := rationalJacobiRound B₀ τ.interpret depth
  let e := jacobiSingleMapBits depth
  obtain ⟨Q, hq, hQ, hcost⟩ :=
    binaryJacobiRound_spec B B₀ hB hD hDp hBc hBm henergy τ hτ ht depth hpivot
  obtain ⟨C, hC, hCc, hQc⟩ := rationalJacobiRound_denominator_bits B₀ τ.interpret depth
  have hQm (i j : Fin m) : |Q₀ i j| ≤ (2 : ℚ) ^ (0 : ℕ) := by
    rw [pow_zero]
    exact rationalOrthogonal_entry_bound (rationalJacobiRound_orthogonal B₀ τ.interpret depth).1 i j
  let left := binaryMatrixMultiply Qᵀ B
  obtain ⟨hL, hLg⟩ := binaryMatrixMultiply_spec Qᵀ B Q₀ᵀ B₀ (BinaryMatrix.Represents.transpose hQ) hB
    hC hD hCc hDp (fun i j => hQc j i) hBc (fun i j => hQm j i) hBm hleft
  let L₀ := Q₀ᵀ * B₀
  have hLc (i j : Fin m) : ClearsDenominator (C * D) (L₀ i j) := by
    rw [show L₀ i j = ∑ k, Q₀ k i * B₀ k j from Matrix.mul_apply]
    exact ClearsDenominator.sum _ _ (fun k => (hQc k i).mul (hBc k j))
  have hLm (i j : Fin m) : |L₀ i j| ≤ (2 : ℚ) ^ (m + b) := by
    have hfactor : rationalFullEnergy L₀ ≤ ((m : ℚ) * 2 ^ b) ^ 2 := by
      unfold L₀
      rw [← rationalFullEnergy_transpose (Q₀ᵀ * B₀), Matrix.transpose_mul, Matrix.transpose_transpose,
        rationalFullEnergy_right _ _ (rationalJacobiRound_orthogonal B₀ τ.interpret depth).2,
        rationalFullEnergy_transpose]
      exact rationalFullEnergy_of_entry_bound B₀ hBm
    have hdim : (m : ℚ) ≤ 2 ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
    rw [pow_add]
    exact (rationalEntry_of_fullEnergy_bound (by positivity) hfactor i j).trans
      (mul_le_mul_of_nonneg_right hdim (by positivity))
  have hDC : C * D ≤ (2 : ℤ) ^ (e + p) := by
    rw [pow_add]
    exact mul_le_mul hCc hDp hD.le (by positivity)
  obtain ⟨hN, hNg⟩ := binaryMatrixMultiply_spec left.value Q L₀ Q₀ hL hQ
    (mul_pos hC hD) hC hDC hCc hLc hQc hLm hQm hright
  obtain ⟨hV, hVg⟩ := binaryMatrixMultiply_spec U Q U₀ Q₀ hU hQ
    hF hC hFu hCc hUc hQc (fun i j => by simpa only [pow_zero] using hUm i j) hQm hmap
  refine ⟨(binaryMatrixMultiply left.value Q).value, (binaryMatrixMultiply U Q).value, ?_, hN, hV, ?_⟩
  · simp only [binaryJacobiUpdate, hq, left]
  · simp only [binaryJacobiUpdate, hq, binaryJacobiUpdateGateBound]
    dsimp only [left] at hNg
    omega

end LeanPapers.LowRankCuts
