import LeanPapers.LowRankCuts.JacobiStep

/-! An input-independent denominator bound for the computed rational rotations. -/

namespace LeanPapers.LowRankCuts

theorem dyadicBracket_denominator (f : ℚ → ℚ) (depth : ℕ) :
    ∃ a b : ℤ, dyadicBracket f depth = ((a : ℚ) / 2 ^ (depth + 1), (b : ℚ) / 2 ^ (depth + 1)) ∧
      0 ≤ a ∧ a ≤ b ∧ b ≤ (2 : ℤ) ^ (depth + 1) := by
  induction depth with
  | zero => exact ⟨0, 1, by norm_num [dyadicBracket]⟩
  | succ n ih =>
    obtain ⟨a, b, hab, ha, hab', hb⟩ := ih
    have hm : ((a : ℚ) / 2 ^ (n + 1) + (b : ℚ) / 2 ^ (n + 1)) / 2 =
        ((a + b : ℤ) : ℚ) / 2 ^ (n + 1 + 1) := by
      push_cast
      rw [pow_succ]
      field_simp
      ring
    have hscale (v : ℤ) : (v : ℚ) / 2 ^ (n + 1) = ((2 * v : ℤ) : ℚ) / 2 ^ (n + 1 + 1) := by
      push_cast
      rw [pow_succ]
      field_simp
      ring
    simp only [dyadicBracket, hab, hm]
    split
    · refine ⟨a + b, 2 * b, ?_, by omega, by omega, ?_⟩
      · rw [← hscale]
      · rw [pow_succ]
        omega
    · refine ⟨2 * a, a + b, ?_, by omega, by omega, ?_⟩
      · rw [← hscale]
      · rw [pow_succ]
        omega

theorem jacobiParameter_dyadic (b δ : ℚ) (depth : ℕ) :
    ∃ a : ℤ, jacobiParameter b δ depth = (a : ℚ) / 2 ^ (depth + 1) ∧
      |a| ≤ (2 : ℤ) ^ (depth + 1) := by
  obtain ⟨a, c, h, ha, hac, hc⟩ := dyadicBracket_denominator (normalizedPivot |b| |δ|) depth
  have habs : |a| ≤ (2 : ℤ) ^ (depth + 1) := by
    rw [abs_of_nonneg ha]
    exact hac.trans hc
  unfold jacobiParameter
  rw [h]
  split
  · exact ⟨a, rfl, habs⟩
  · refine ⟨-a, ?_, by rwa [abs_neg]⟩
    push_cast
    rw [neg_div]

/-- There is one positive denominator for both entries of every computed
rotation, with at most (2(mathrm{depth}+1)+2) binary digits. -/
theorem jacobiParameter_rotation_denominator (b δ : ℚ) (depth : ℕ) :
    ∃ D c s : ℤ, 0 < D ∧ D ≤ 2 * (2 : ℤ) ^ (2 * (depth + 1)) ∧
      rationalCos (jacobiParameter b δ depth) = (c : ℚ) / (D : ℚ) ∧
      rationalSin (jacobiParameter b δ depth) = (s : ℚ) / (D : ℚ) := by
  obtain ⟨a, ha, hA⟩ := jacobiParameter_dyadic b δ depth
  let z : ℤ := (2 : ℤ) ^ (depth + 1)
  have hz : 0 < z := by dsimp [z]; positivity
  have hsz : a ^ 2 ≤ z ^ 2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) hA 2
    simpa only [sq_abs, z] using hh
  have hzQ : (z : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hz)
  have hpos : 0 < z ^ 2 + a ^ 2 := by positivity
  have hD : (z : ℚ) ^ 2 + (a : ℚ) ^ 2 ≠ 0 := by exact_mod_cast (ne_of_gt hpos)
  refine ⟨z ^ 2 + a ^ 2, z ^ 2 - a ^ 2, 2 * a * z, hpos, ?_, ?_, ?_⟩
  · have hz₂ : z ^ 2 = (2 : ℤ) ^ (2 * (depth + 1)) := by
      dsimp only [z]
      rw [Nat.mul_comm 2 (depth + 1), pow_mul]
    rw [← hz₂]
    linarith
  · have he : (z : ℚ) = (2 : ℚ) ^ (depth + 1) := by
      dsimp [z]
      push_cast
      rfl
    rw [ha, ← he]
    change rationalCos ((a : ℚ) / (z : ℚ)) = _
    unfold rationalCos
    push_cast
    field_simp [hzQ, hD]
  · have he : (z : ℚ) = (2 : ℚ) ^ (depth + 1) := by
      dsimp [z]
      push_cast
      rfl
    rw [ha, ← he]
    change rationalSin ((a : ℚ) / (z : ℚ)) = _
    unfold rationalSin
    push_cast
    field_simp [hzQ, hD]

end LeanPapers.LowRankCuts
