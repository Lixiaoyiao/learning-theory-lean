import LeanPapers.LowRankCuts.BinaryDotTrace
import LeanPapers.LowRankCuts.JacobiEncodingBounds

/-! Encoded matrix inputs and concrete Jacobi operand widths. -/

namespace LeanPapers.LowRankCuts

open scoped Matrix

def BinaryFraction.encodeRat (n : ℕ) (a : ℚ) : BinaryFraction n :=
  ⟨decide (a.num < 0), binaryEncode n a.num.natAbs, binaryEncode n a.den⟩

theorem BinaryFraction.encodeRat_spec {n : ℕ} {a : ℚ} (h : RationalWordFits n a) :
    (BinaryFraction.encodeRat n a).Valid ∧ (BinaryFraction.encodeRat n a).interpret = a := by
  obtain ⟨hnum, hden⟩ := h
  have hn := binaryEncode_value n a.num.natAbs hnum
  have hd := binaryEncode_value n a.den hden
  constructor
  · change 0 < binaryValue n (binaryEncode n a.den)
    rw [hd]
    exact a.den_pos
  · unfold BinaryFraction.encodeRat BinaryFraction.interpret
    rw [hn, hd]
    have hs : ((if decide (a.num < 0) then -1 else (1 : ℚ)) * (a.num.natAbs : ℚ)) = (a.num : ℚ) := by
      by_cases hsign : a.num < 0
      · have hi := Int.ofNat_natAbs_of_nonpos hsign.le
        have hq : (a.num.natAbs : ℚ) = -(a.num : ℚ) := by
          simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (Int.cast : ℤ → ℚ) hi
        simp [hsign, hq]
      · have hi := Int.natAbs_of_nonneg (le_of_not_gt hsign)
        have hq : (a.num.natAbs : ℚ) = (a.num : ℚ) := by
          simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℚ) hi
        simp [hsign, hq]
    rw [hs]
    exact Rat.num_div_den a

def matrixEntryRegisterWidth (m p q u v : ℕ) : ℕ := p + q + (unsignedBits m + (u + v)) + 1

def encodedMatrixEntryTrace {a m b : ℕ} (w : ℕ) (A : Matrix (Fin a) (Fin m) ℚ)
    (B : Matrix (Fin m) (Fin b) ℚ) (i : Fin a) (j : Fin b) : List (RegisterInstruction w) :=
  dotProductTrace w (fun k => BinaryFraction.encodeRat w (A i k)) (fun k => BinaryFraction.encodeRat w (B k j))
    m (finiteCoordinateTape m)

/-- The row and column bounds determine the width before replay starts. -/
theorem binaryReplay_encodedMatrixEntry {a m b : ℕ} (A : Matrix (Fin a) (Fin m) ℚ)
    (B : Matrix (Fin m) (Fin b) ℚ) (i : Fin a) (j : Fin b)
    {D E : ℤ} (hD : 0 < D) (hE : 0 < E) {p q u v : ℕ}
    (hDp : D ≤ (2 : ℤ) ^ p) (hEq : E ≤ (2 : ℤ) ^ q)
    (hac : ∀ x, ClearsDenominator D (A i x)) (hbc : ∀ x, ClearsDenominator E (B x j))
    (ham : ∀ x, |A i x| ≤ (2 : ℚ) ^ u) (hbm : ∀ x, |B x j| ≤ (2 : ℚ) ^ v) :
    let w := matrixEntryRegisterWidth m p q u v
    let run := binaryReplay (encodedMatrixEntryTrace w A B i j) []
    ∃ answer : BinaryFraction w, ∃ rest : List (BinaryCell w),
      run.value = some (.scalar answer :: rest) ∧ answer.Valid ∧ answer.interpret = (A * B) i j ∧
        run.gates ≤ (4 * m + 1) * registerInstructionGateBound w := by
  let w := matrixEntryRegisterWidth m p q u v
  let Ac : Fin a → Fin m → BinaryFraction w := fun i j => BinaryFraction.encodeRat w (A i j)
  let Bc : Fin m → Fin b → BinaryFraction w := fun i j => BinaryFraction.encodeRat w (B i j)
  have ha (k : Fin m) : (Ac i k).Valid ∧ (Ac i k).interpret = A i k :=
    BinaryFraction.encodeRat_spec
      ((rationalEncodingBound_of_common_den hD hDp (hac k) (ham k)).wordFits_of_le
        (by unfold w matrixEntryRegisterWidth; omega) (by unfold w matrixEntryRegisterWidth; omega))
  have hb (k : Fin m) : (Bc k j).Valid ∧ (Bc k j).interpret = B k j :=
    BinaryFraction.encodeRat_spec
      ((rationalEncodingBound_of_common_den hE hEq (hbc k) (hbm k)).wordFits_of_le
        (by unfold w matrixEntryRegisterWidth; omega) (by unfold w matrixEntryRegisterWidth; omega))
  obtain ⟨answer, rest, hev, hvalid, hval, hcost⟩ :=
    binaryReplay_matrixEntry Ac Bc i j (fun k => (ha k).1) (fun k => (hb k).1)
      hD hE hDp hEq (fun k => (ha k).2.symm ▸ hac k) (fun k => (hb k).2.symm ▸ hbc k)
      (fun k => (ha k).2.symm ▸ ham k) (fun k => (hb k).2.symm ▸ hbm k) le_rfl
  refine ⟨answer, rest, hev, hvalid, hval.trans ?_, hcost⟩
  simp only [Matrix.mul_apply, Matrix.of_apply, (ha _).2, (hb _).2]

def jacobiSingleMapBits (depth : ℕ) : ℕ := 1 + 2 * (depth + 1)

theorem rationalJacobiRound_denominator_bits {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ)
    (τ : ℚ) (depth : ℕ) :
    ∃ D : ℤ, 0 < D ∧ D ≤ (2 : ℤ) ^ jacobiSingleMapBits depth ∧
      ∀ i j, ClearsDenominator D (rationalJacobiRound A τ depth i j) := by
  obtain ⟨D, hD, hbound, hclear⟩ := rationalJacobi_map_common_den A τ depth 1
  have hmat : (rationalJacobi A τ depth 1).2 = rationalJacobiRound A τ depth := by
    simp [rationalJacobi]
  rw [hmat] at hclear
  refine ⟨D, hD, ?_, hclear⟩
  change D ≤ (2 * (2 : ℤ) ^ (2 * (depth + 1))) ^ 1 at hbound
  simpa only [pow_one, jacobiSingleMapBits, pow_add, mul_assoc] using hbound

/-- First dense multiplication in the actual eager Jacobi step. Its fixed
width is explicit in the input size, number of preceding steps, and pivot
bisection depth. The bound applies even if the convergence event fails. -/
theorem binaryReplay_jacobiLeftProductEntry {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ)
    (τ : ℚ) (depth k : ℕ) (i j : Fin m)
    {E : ℤ} (hE : 0 < E) {p b : ℕ} (hcap : E ≤ (2 : ℤ) ^ p)
    (hclear : ∀ i j, ClearsDenominator E (A i j)) (hA : ∀ i j, |A i j| ≤ (2 : ℚ) ^ b) :
    let B := (rationalJacobiEager A τ depth k).1
    let Q := rationalJacobiRound B τ depth
    let e := jacobiSingleMapBits depth
    let w := matrixEntryRegisterWidth m e (p + 2 * (e * k)) 0 (m + b)
    let run := binaryReplay (encodedMatrixEntryTrace w Qᵀ B i j) []
    ∃ answer : BinaryFraction w, ∃ rest : List (BinaryCell w),
      run.value = some (.scalar answer :: rest) ∧ answer.Valid ∧ answer.interpret = (Qᵀ * B) i j ∧
        run.gates ≤ (4 * m + 1) * registerInstructionGateBound w := by
  let B := (rationalJacobiEager A τ depth k).1
  let Q := rationalJacobiRound B τ depth
  let e := jacobiSingleMapBits depth
  obtain ⟨D, hD, hDcap, _, hB⟩ := rationalJacobi_common_den A τ depth k E hclear
  have hD' : D ≤ (2 : ℤ) ^ (e * k) := by
    change D ≤ (2 * (2 : ℤ) ^ (2 * (depth + 1))) ^ k at hDcap
    simpa only [e, jacobiSingleMapBits, pow_add, pow_one, pow_mul] using hDcap
  have hc : E * D ^ 2 ≤ (2 : ℤ) ^ (p + 2 * (e * k)) := by
    rw [pow_add, Nat.mul_comm 2 (e * k), pow_mul]
    exact mul_le_mul hcap (pow_le_pow_left₀ hD.le hD' 2) (sq_nonneg _) (by positivity)
  have hrot (i j : Fin m) : ClearsDenominator (E * D ^ 2) (B i j) := by
    unfold B
    rw [rationalJacobiEager_eq]
    exact hB i j
  have hfull : rationalFullEnergy B ≤ ((m : ℚ) * (2 : ℚ) ^ b) ^ 2 := by
    unfold B
    rw [rationalJacobiEager_eq]
    have hq := rationalJacobi_spec A τ depth k
    rw [hq.2.2, rationalFullEnergy_rotate _ _ hq.2.1]
    exact rationalFullEnergy_of_entry_bound A hA
  have hm : (m : ℚ) ≤ (2 : ℚ) ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  have hB' (i j : Fin m) : |B i j| ≤ (2 : ℚ) ^ (m + b) := by
    rw [pow_add]
    exact (rationalEntry_of_fullEnergy_bound (by positivity) hfull i j).trans
      (mul_le_mul_of_nonneg_right hm (by positivity))
  obtain ⟨F, hF, hFcap, hQ⟩ := rationalJacobiRound_denominator_bits B τ depth
  have hQ' (i j : Fin m) : |Q i j| ≤ (2 : ℚ) ^ (0 : ℕ) := by
    rw [pow_zero]
    exact rationalOrthogonal_entry_bound (rationalJacobiRound_orthogonal B τ depth).1 i j
  exact binaryReplay_encodedMatrixEntry Qᵀ B i j hF (mul_pos hE (pow_pos hD 2)) hFcap hc
    (fun x => hQ x i) (fun x => hrot x j) (fun x => hQ' x i) (fun x => hB' x j)

/-- The accumulated map also has a checked replay at the width given by
the old map and the single new rotation. -/
theorem binaryReplay_jacobiMapProductEntry {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ)
    (τ : ℚ) (depth k : ℕ) (i j : Fin m) :
    let B := (rationalJacobiEager A τ depth k).1
    let U := (rationalJacobiEager A τ depth k).2
    let Q := rationalJacobiRound B τ depth
    let e := jacobiSingleMapBits depth
    let w := matrixEntryRegisterWidth m (e * k) e 0 0
    let run := binaryReplay (encodedMatrixEntryTrace w U Q i j) []
    ∃ answer : BinaryFraction w, ∃ rest : List (BinaryCell w),
      run.value = some (.scalar answer :: rest) ∧ answer.Valid ∧ answer.interpret = (U * Q) i j ∧
        run.gates ≤ (4 * m + 1) * registerInstructionGateBound w := by
  let B := (rationalJacobiEager A τ depth k).1
  let U := (rationalJacobiEager A τ depth k).2
  let Q := rationalJacobiRound B τ depth
  let e := jacobiSingleMapBits depth
  obtain ⟨D, hD, hbound, hu⟩ := rationalJacobi_map_common_den A τ depth k
  have hDcap : D ≤ (2 : ℤ) ^ (e * k) := by
    change D ≤ (2 * (2 : ℤ) ^ (2 * (depth + 1))) ^ k at hbound
    rw [← pow_succ', ← pow_mul] at hbound
    simpa only [e, jacobiSingleMapBits, Nat.add_comm 1] using hbound
  have hu' (i j : Fin m) : ClearsDenominator D (U i j) := by
    unfold U
    rw [rationalJacobiEager_eq]
    exact hu i j
  have hU : Uᵀ * U = 1 := by
    unfold U
    rw [rationalJacobiEager_eq]
    exact (rationalJacobi_spec A τ depth k).1
  obtain ⟨F, hF, hFcap, hQ⟩ := rationalJacobiRound_denominator_bits B τ depth
  have hq : Qᵀ * Q = 1 := (rationalJacobiRound_orthogonal B τ depth).1
  exact binaryReplay_encodedMatrixEntry U Q i j hD hF hDcap hFcap
    (hu' i) (fun x => hQ x j)
    (fun x => by rw [pow_zero]; exact rationalOrthogonal_entry_bound hU i x)
    (fun x => by rw [pow_zero]; exact rationalOrthogonal_entry_bound hq x j)

/-- The second dense multiplication takes the materialized left product.
Its width accounts for that product's common denominator and norm. -/
theorem binaryReplay_jacobiConjugateProductEntry {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ)
    (τ : ℚ) (depth k : ℕ) (i j : Fin m)
    {E : ℤ} (hE : 0 < E) {p b : ℕ} (hcap : E ≤ (2 : ℤ) ^ p)
    (hclear : ∀ i j, ClearsDenominator E (A i j)) (hA : ∀ i j, |A i j| ≤ (2 : ℚ) ^ b) :
    let B := (rationalJacobiEager A τ depth k).1
    let Q := rationalJacobiRound B τ depth
    let L := materializeMatrix (Qᵀ * B)
    let e := jacobiSingleMapBits depth
    let w := matrixEntryRegisterWidth m (e + (p + 2 * (e * k))) e (m + b) 0
    let run := binaryReplay (encodedMatrixEntryTrace w L Q i j) []
    ∃ answer : BinaryFraction w, ∃ rest : List (BinaryCell w),
      run.value = some (.scalar answer :: rest) ∧ answer.Valid ∧ answer.interpret = (L * Q) i j ∧
        run.gates ≤ (4 * m + 1) * registerInstructionGateBound w := by
  let B := (rationalJacobiEager A τ depth k).1
  let Q := rationalJacobiRound B τ depth
  let L := materializeMatrix (Qᵀ * B)
  let e := jacobiSingleMapBits depth
  obtain ⟨D, hD, hDcap, _, hB⟩ := rationalJacobi_common_den A τ depth k E hclear
  have hD' : D ≤ (2 : ℤ) ^ (e * k) := by
    change D ≤ (2 * (2 : ℤ) ^ (2 * (depth + 1))) ^ k at hDcap
    rw [← pow_succ', ← pow_mul] at hDcap
    simpa only [e, jacobiSingleMapBits, Nat.add_comm 1] using hDcap
  have hDc : E * D ^ 2 ≤ (2 : ℤ) ^ (p + 2 * (e * k)) := by
    rw [pow_add, Nat.mul_comm 2 (e * k), pow_mul]
    exact mul_le_mul hcap (pow_le_pow_left₀ hD.le hD' 2) (sq_nonneg _) (by positivity)
  have hrot (i j : Fin m) : ClearsDenominator (E * D ^ 2) (B i j) := by
    unfold B
    rw [rationalJacobiEager_eq]
    exact hB i j
  obtain ⟨F, hF, hFcap, hQ⟩ := rationalJacobiRound_denominator_bits B τ depth
  have hLcap : F * (E * D ^ 2) ≤ (2 : ℤ) ^ (e + (p + 2 * (e * k))) := by
    rw [pow_add]
    exact mul_le_mul hFcap hDc (mul_nonneg hE.le (sq_nonneg _)) (by positivity)
  have hLc (i j : Fin m) : ClearsDenominator (F * (E * D ^ 2)) (L i j) := by
    unfold L
    rw [materializeMatrix_eq, Matrix.mul_apply]
    exact ClearsDenominator.sum _ _ (fun x => (hQ x i).mul (hrot x j))
  have hbo : rationalFullEnergy B = rationalFullEnergy A := by
    unfold B
    rw [rationalJacobiEager_eq]
    have h := rationalJacobi_spec A τ depth k
    rw [h.2.2, rationalFullEnergy_rotate _ _ h.2.1]
  obtain ⟨hQ₁, hQ₂⟩ := rationalJacobiRound_orthogonal B τ depth
  have hlo : rationalFullEnergy L = rationalFullEnergy B := by
    unfold L
    rw [materializeMatrix_eq, ← rationalFullEnergy_transpose (Qᵀ * B),
      Matrix.transpose_mul, Matrix.transpose_transpose, rationalFullEnergy_right _ _ hQ₂,
      rationalFullEnergy_transpose]
  have hm : (m : ℚ) ≤ (2 : ℚ) ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  have hLm (i j : Fin m) : |L i j| ≤ (2 : ℚ) ^ (m + b) := by
    have hfull : rationalFullEnergy L ≤ ((m : ℚ) * (2 : ℚ) ^ b) ^ 2 := by
      rw [hlo, hbo]
      exact rationalFullEnergy_of_entry_bound A hA
    rw [pow_add]
    exact (rationalEntry_of_fullEnergy_bound (by positivity) hfull i j).trans
      (mul_le_mul_of_nonneg_right hm (by positivity))
  exact binaryReplay_encodedMatrixEntry L Q i j (mul_pos hF (mul_pos hE (pow_pos hD 2))) hF hLcap hFcap
    (hLc i) (fun x => hQ x j) (hLm i)
    (fun x => by rw [pow_zero]; exact rationalOrthogonal_entry_bound hQ₁ x j)

end LeanPapers.LowRankCuts
