import LeanPapers.LowRankCuts.Basic

/-!
The rational rotations and a dyadic pivot search used in Appendices A.1 and A.3.
-/

namespace LeanPapers.LowRankCuts

def rationalCos (t : ℚ) : ℚ := (1 - t ^ 2) / (1 + t ^ 2)

def rationalSin (t : ℚ) : ℚ := (2 * t) / (1 + t ^ 2)

theorem rational_rotation_unit (t : ℚ) : rationalCos t ^ 2 + rationalSin t ^ 2 = 1 := by
  have hden : (1 + t ^ 2) ≠ 0 := by positivity
  unfold rationalCos rationalSin
  field_simp
  ring

theorem rational_rotation_preserves_squares (t x y : ℚ) :
    (rationalCos t * x + rationalSin t * y) ^ 2 +
      (-rationalSin t * x + rationalCos t * y) ^ 2 = x ^ 2 + y ^ 2 := by
  calc
    _ = (rationalCos t ^ 2 + rationalSin t ^ 2) * (x ^ 2 + y ^ 2) := by ring
    _ = _ := by rw [rational_rotation_unit, one_mul]

/-- The original pivot sign is factored out. `diagDiff` is the absolute
difference between the two diagonal entries. -/
def normalizedPivot (pivot diagDiff t : ℚ) : ℚ :=
  pivot * (rationalCos t ^ 2 - rationalSin t ^ 2) -
    diagDiff * rationalCos t * rationalSin t

theorem normalizedPivot_brackets {pivot diagDiff : ℚ} (hb : 0 ≤ pivot) (hd : 0 ≤ diagDiff) :
    0 ≤ normalizedPivot pivot diagDiff 0 ∧ normalizedPivot pivot diagDiff (1 / 2) ≤ 0 := by
  constructor
  · simpa [normalizedPivot, rationalCos, rationalSin] using hb
  · norm_num [normalizedPivot, rationalCos, rationalSin]
    linarith

theorem rational_rotation_abs (t : ℚ) :
    |rationalCos t| ≤ 1 ∧ |rationalSin t| ≤ 1 := by
  have h := rational_rotation_unit t
  constructor
  · apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℚ) ≤ 1)).mp
    rw [sq_abs, one_pow]
    linarith [sq_nonneg (rationalSin t)]
  · apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℚ) ≤ 1)).mp
    rw [sq_abs, one_pow]
    linarith [sq_nonneg (rationalCos t)]

theorem rational_rotation_lipschitz {x y : ℚ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    |rationalCos y - rationalCos x| ≤ 2 * (y - x) ∧
      |rationalSin y - rationalSin x| ≤ 2 * (y - x) := by
  let d := (1 + y ^ 2) * (1 + x ^ 2)
  have hdx : 0 < 1 + x ^ 2 := by positivity
  have hdy : 0 < 1 + y ^ 2 := by positivity
  have hd : 0 < d := mul_pos hdy hdx
  have hd' : 1 ≤ d := by
    dsimp [d]
    exact (one_mul (1 : ℚ)).symm.trans_le
      (mul_le_mul (by nlinarith [sq_nonneg y]) (by nlinarith [sq_nonneg x]) zero_le_one hdy.le)
  have hdiff : 0 ≤ y - x := sub_nonneg.mpr hxy
  have hsum : 0 ≤ x + y := by linarith
  have hsum' : x + y ≤ 1 := by linarith
  have hprod : 0 ≤ x * y := mul_nonneg hx (hx.trans hxy)
  have hprod' : x * y ≤ 1 := by
    have h := mul_le_mul (hxy.trans hy) hy (hx.trans hxy) (by norm_num : (0 : ℚ) ≤ 1 / 2)
    linarith
  have hcform : rationalCos y - rationalCos x = -(2 * (y - x) * (x + y)) / d := by
    unfold rationalCos d
    field_simp
    ring
  have hsform : rationalSin y - rationalSin x = (2 * (y - x) * (1 - x * y)) / d := by
    unfold rationalSin d
    field_simp
    ring
  have hh : (0 : ℚ) ≤ 2 * (y - x) := mul_nonneg (by norm_num) hdiff
  constructor
  · rw [hcform, abs_div, abs_neg, abs_of_nonneg (mul_nonneg hh hsum), abs_of_pos hd,
      div_le_iff₀ hd]
    exact mul_le_mul_of_nonneg_left (hsum'.trans hd') hh
  · rw [hsform, abs_div, abs_of_nonneg (mul_nonneg hh (sub_nonneg.mpr hprod')),
      abs_of_pos hd, div_le_iff₀ hd]
    exact mul_le_mul_of_nonneg_left ((sub_le_self _ hprod).trans hd') hh

private theorem abs_pair_product_difference (a b c d : ℚ) (ha : |a| ≤ 1) (hd : |d| ≤ 1) :
    |a * b - c * d| ≤ |b - d| + |a - c| := by
  have heq : a * b - c * d = a * (b - d) + (a - c) * d := by ring
  rw [heq]
  calc
    _ ≤ |a * (b - d)| + |(a - c) * d| := abs_add_le _ _
    _ = |a| * |b - d| + |a - c| * |d| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * |b - d| + |a - c| * 1 :=
      add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hd (abs_nonneg _))
    _ = _ := by rw [one_mul, mul_one]

theorem normalizedPivot_lipschitz {pivot diagDiff x y : ℚ}
    (hb : 0 ≤ pivot) (hb' : pivot ≤ 2) (hd : 0 ≤ diagDiff) (hd' : diagDiff ≤ 4)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    |normalizedPivot pivot diagDiff y - normalizedPivot pivot diagDiff x| ≤
      32 * (y - x) := by
  have hcS := (rational_rotation_abs y).1
  have hsS := (rational_rotation_abs y).2
  have hcT := (rational_rotation_abs x).1
  have hsT := (rational_rotation_abs x).2
  obtain ⟨hc, hs⟩ := rational_rotation_lipschitz hx hxy hy
  let cd := rationalCos y ^ 2 - rationalCos x ^ 2
  let sd := rationalSin y ^ 2 - rationalSin x ^ 2
  have hc' : |cd| ≤ 4 * (y - x) := by
    have h := abs_pair_product_difference (rationalCos y) (rationalCos y)
      (rationalCos x) (rationalCos x) hcS hcT
    simp only [← pow_two] at h
    change |cd| ≤ _ at h
    linarith
  have hs' : |sd| ≤ 4 * (y - x) := by
    have h := abs_pair_product_difference (rationalSin y) (rationalSin y)
      (rationalSin x) (rationalSin x) hsS hsT
    simp only [← pow_two] at h
    change |sd| ≤ _ at h
    linarith
  let mixed := rationalCos y * rationalSin y - rationalCos x * rationalSin x
  have hm' : |mixed| ≤ 4 * (y - x) := by
    have h := abs_pair_product_difference (rationalCos y) (rationalSin y)
      (rationalCos x) (rationalSin x) hcS hsT
    change |mixed| ≤ _ at h
    linarith
  have heq : normalizedPivot pivot diagDiff y - normalizedPivot pivot diagDiff x =
      pivot * (cd - sd) - diagDiff * mixed := by unfold normalizedPivot cd sd mixed; ring
  have hcd : |cd - sd| ≤ 8 * (y - x) := by
    have h : |cd - sd| ≤ |cd| + |sd| := by
      simpa using abs_sub_le cd 0 sd
    linarith
  rw [heq]
  calc
    _ ≤ |pivot * (cd - sd)| + |diagDiff * mixed| := by
      simpa using abs_sub_le (pivot * (cd - sd)) 0 (diagDiff * mixed)
    _ = pivot * |cd - sd| + diagDiff * |mixed| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hb, abs_of_nonneg hd]
    _ ≤ 2 * (8 * (y - x)) + 4 * (4 * (y - x)) :=
      add_le_add (mul_le_mul hb' hcd (abs_nonneg _) (by norm_num))
        (mul_le_mul hd' hm' (abs_nonneg _) (by norm_num))
    _ = _ := by ring

/-- One bisection evaluation per step. All values are rational. -/
def dyadicBracket (f : ℚ → ℚ) : ℕ → ℚ × ℚ
  | 0 => (0, 1 / 2)
  | n + 1 =>
    let a := dyadicBracket f n
    let mid := (a.1 + a.2) / 2
    if 0 < f mid then (mid, a.2) else (a.1, mid)

theorem dyadicBracket_spec (f : ℚ → ℚ) (hzero : 0 ≤ f 0) (hhalf : f (1 / 2) ≤ 0)
    (N : ℕ) :
    let endpoints := dyadicBracket f N
    0 ≤ endpoints.1 ∧ endpoints.1 ≤ endpoints.2 ∧ endpoints.2 ≤ 1 / 2 ∧
      0 ≤ f endpoints.1 ∧ f endpoints.2 ≤ 0 ∧
      endpoints.2 - endpoints.1 = (1 / 2) ^ (N + 1) := by
  induction N with
  | zero => norm_num [dyadicBracket, hzero, hhalf]
  | succ n ih =>
    simp only [dyadicBracket]
    let a := dyadicBracket f n
    let mid := (a.1 + a.2) / 2
    have hi : a.2 - a.1 = (1 / 2) ^ (n + 1) := ih.2.2.2.2.2
    have lo : 0 ≤ a.1 := ih.1
    have le : a.1 ≤ a.2 := ih.2.1
    have hi' : a.2 ≤ 1 / 2 := ih.2.2.1
    split_ifs with h
    · refine ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith,
        hi', h.le, ih.2.2.2.2.1, ?_⟩
      rw [pow_succ]
      dsimp [mid]
      linarith
    · refine ⟨lo, by dsimp [mid]; linarith, by dsimp [mid]; linarith,
        ih.2.2.2.1, le_of_not_gt h, ?_⟩
      rw [pow_succ]
      dsimp [mid]
      linarith

theorem dyadicBracket_residual (f : ℚ → ℚ) (hzero : 0 ≤ f 0) (hhalf : f (1 / 2) ≤ 0)
    (N : ℕ) {L : ℚ}
    (hLip : ∀ a b : ℚ, 0 ≤ a → a ≤ b → b ≤ 1 / 2 →
      |f b - f a| ≤ L * (b - a)) :
    0 ≤ f (dyadicBracket f N).1 ∧
      f (dyadicBracket f N).1 ≤ L * (1 / 2) ^ (N + 1) := by
  rcases dyadicBracket_spec f hzero hhalf N with ⟨ha, hab, hb, hsa, hsb, hdist⟩
  have h := hLip _ _ ha hab hb
  rw [hdist, abs_of_nonpos (by linarith)] at h
  exact ⟨hsa, by linarith⟩

theorem rationalPivot_search {pivot diagDiff : ℚ} (hb : 0 ≤ pivot) (hb' : pivot ≤ 2)
    (hd : 0 ≤ diagDiff) (hd' : diagDiff ≤ 4) (N : ℕ) :
    let f := normalizedPivot pivot diagDiff
    0 ≤ f (dyadicBracket f N).1 ∧
      f (dyadicBracket f N).1 ≤ 32 * (1 / 2 : ℚ) ^ (N + 1) := by
  obtain ⟨hzero, hhalf⟩ := normalizedPivot_brackets hb hd
  exact dyadicBracket_residual _ hzero hhalf N (fun _ _ hx hxy hy =>
    normalizedPivot_lipschitz hb hb' hd hd' hx hxy hy)

/-- If the rotated pivot is at most half as large, this bound is the one-step
geometric decrease of the sum of off-diagonal squares. -/
theorem jacobi_offDiagonal_drop {before after rest pivot rotated : ℝ}
    {m : ℕ} (hm : 0 < m)
    (hbefore : before = rest + 2 * pivot ^ 2) (hafter : after = rest + 2 * rotated ^ 2)
    (hmax : before ≤ (m : ℝ) ^ 2 * pivot ^ 2) (hsmall : |rotated| ≤ |pivot| / 2) :
    after ≤ before - before / (m : ℝ) ^ 2 := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hfrac : before / (m : ℝ) ^ 2 ≤ pivot ^ 2 :=
    (div_le_iff₀ (pow_pos hm' _)).mpr (by simpa [mul_comm] using hmax)
  have hsq : rotated ^ 2 ≤ pivot ^ 2 / 4 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hsmall 2
    rw [sq_abs, div_pow, sq_abs] at h
    norm_num at h
    exact h
  linarith [sq_nonneg pivot]

end LeanPapers.LowRankCuts
