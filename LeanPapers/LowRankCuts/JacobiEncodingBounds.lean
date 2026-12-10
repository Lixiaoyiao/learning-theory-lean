import LeanPapers.LowRankCuts.RationalBitBounds

/-! Operand sizes of the stored conjugates and maps in rational Jacobi. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix

theorem rationalFullEnergy_of_entry_bound {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) {B : ℚ}
    (hA : ∀ i j, |A i j| ≤ B) : rationalFullEnergy A ≤ ((m : ℚ) * B) ^ 2 := by
  unfold rationalFullEnergy
  calc
    _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, B ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hA i j) 2
    _ = _ := by simp; ring

theorem rationalEntry_of_fullEnergy_bound {m : ℕ} {A : Matrix (Fin m) (Fin m) ℚ} {B : ℚ}
    (hB : 0 ≤ B) (hA : rationalFullEnergy A ≤ B ^ 2) (i j : Fin m) : |A i j| ≤ B := by
  have hi : (∑ l : Fin m, A i l ^ 2) ≤ rationalFullEnergy A :=
    Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun l _ => sq_nonneg (A k l))) (Finset.mem_univ i)
  have hj : A i j ^ 2 ≤ ∑ l : Fin m, A i l ^ 2 :=
    Finset.single_le_sum (fun l _ => sq_nonneg (A i l)) (Finset.mem_univ j)
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) hB
  rw [sq_abs]
  exact hj.trans (hi.trans hA)

theorem rationalOrthogonal_entry_bound {m : ℕ} {U : Matrix (Fin m) (Fin m) ℚ}
    (hU : Uᵀ * U = 1) (i j : Fin m) : |U i j| ≤ 1 := by
  have hj := congrArg (fun V : Matrix (Fin m) (Fin m) ℚ => V j j) hU
  have hs : ∑ l : Fin m, U l j ^ 2 = 1 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, pow_two] using hj
  have h₀ : U i j ^ 2 ≤ ∑ l : Fin m, U l j ^ 2 :=
    Finset.single_le_sum (fun l _ => sq_nonneg (U l j)) (Finset.mem_univ i)
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by decide)
  rw [sq_abs, one_pow, ← hs]
  exact h₀

/-- The actual stored Jacobi states have bounded canonical encodings on
every tape prefix. No successful-convergence or bounded-norm event is required. -/
theorem rationalJacobiEncoding_bound {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (τ : ℚ)
    (depth k : ℕ) {E : ℤ} (hE : 0 < E) {p b : ℕ} (hcap : E ≤ (2 : ℤ) ^ p)
    (hclear : ∀ i j, ClearsDenominator E (A i j)) (hA : ∀ i j, |A i j| ≤ (2 : ℚ) ^ b) :
    let t := (1 + 2 * (depth + 1)) * k
    let P := rationalJacobiEager A τ depth k
    (∀ i j, RationalEncodingBound t t (P.2 i j)) ∧
      (∀ i j, RationalEncodingBound (p + 2 * t) (p + 2 * t + (m + b)) (P.1 i j)) := by
  let t := (1 + 2 * (depth + 1)) * k
  let P := rationalJacobi A τ depth k
  change (∀ i j, RationalEncodingBound t t ((rationalJacobiEager A τ depth k).2 i j)) ∧
    (∀ i j, RationalEncodingBound (p + 2 * t) (p + 2 * t + (m + b))
      ((rationalJacobiEager A τ depth k).1 i j))
  rw [rationalJacobiEager_eq]
  obtain ⟨D, hD, hDcap, hU, hB⟩ := rationalJacobi_common_den A τ depth k E hclear
  have hD' : D ≤ (2 : ℤ) ^ t := by
    change D ≤ (2 * (2 : ℤ) ^ (2 * (depth + 1))) ^ k at hDcap
    rw [← pow_succ', ← pow_mul] at hDcap
    simpa only [t, Nat.add_comm 1] using hDcap
  have hspec := rationalJacobi_spec A τ depth k
  change P.2ᵀ * P.2 = 1 ∧ P.2 * P.2ᵀ = 1 ∧ P.1 = P.2ᵀ * A * P.2 at hspec
  constructor
  · intro i j
    have hmag := rationalOrthogonal_entry_bound hspec.1 i j
    simpa only [pow_zero, add_zero] using rationalEncodingBound_of_common_den hD hD'
      (hU i j) (b := 0) (by simpa only [pow_zero] using hmag)
  · have hBcap : E * D ^ 2 ≤ (2 : ℤ) ^ (p + 2 * t) := by
      have hsq := pow_le_pow_left₀ hD.le hD' 2
      rw [pow_add, Nat.mul_comm 2 t, pow_mul]
      exact mul_le_mul hcap hsq (sq_nonneg _) (by positivity)
    have hfull := rationalFullEnergy_of_entry_bound A hA
    have hnorm : rationalFullEnergy P.1 ≤ ((m : ℚ) * (2 : ℚ) ^ b) ^ 2 := by
      rw [hspec.2.2, rationalFullEnergy_rotate _ _ hspec.2.1]
      exact hfull
    have hm : (m : ℚ) ≤ (2 : ℚ) ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
    intro i j
    have hmagnitude : |P.1 i j| ≤ (2 : ℚ) ^ (m + b) := by
      rw [pow_add]
      exact (rationalEntry_of_fullEnergy_bound (by positivity) hnorm i j).trans
        (mul_le_mul_of_nonneg_right hm (by positivity))
    exact rationalEncodingBound_of_common_den (by positivity) hBcap (hB i j) hmagnitude

end LeanPapers.LowRankCuts
