import Juntas.CriticalDistance

/-! Certified decimal interval for the full-matrix exponent. The
logarithm inequalities are exact, with no floating point evaluation. -/
noncomputable section
open Real
namespace Juntas.Decoding

theorem binary_floor {x : ℝ} (hx : 0 < x) (hy : x < 1) :
    log 2 - (1-2*x)^2 ≤ binEntropy x := by
  have hh := log_le_sub_one_of_pos (show 0 < 2*x by positivity)
  have ht := log_le_sub_one_of_pos (show 0 < 2*(1-x) by linarith)
  rw [log_mul (by norm_num) hx.ne'] at hh
  rw [log_mul (by norm_num) (by linarith : 1-x ≠ 0)] at ht
  rw [binEntropy,log_inv,log_inv]
  linarith only [mul_le_mul_of_nonneg_left hh hx.le,
    mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hy.le)]

theorem almost_power {q : ℕ} (hq : 65537 ≤ q) :
    log (q:ℝ) - 1/65536 ≤ log (q-1:ℝ) ∧ log (q-1:ℝ) ≤ log q := by
  have hn : (65537:ℝ) ≤ q := by exact_mod_cast hq
  have hp : 0 < (q:ℝ)-1 := by linarith
  have hh : (q:ℝ)/(q-1) ≤ 1+1/65536 := by rw [div_le_iff₀ hp]; linarith
  have he := log_le_sub_one_of_pos (div_pos (by linarith : (0:ℝ)<q) hp)
  rw [log_div (by linarith : (q:ℝ) ≠ 0) hp.ne'] at he
  exact ⟨by linarith,log_le_log hp (by linarith)⟩

set_option exponentiation.threshold 1024 in
theorem Critical.digits {δ : ℝ} (h : Critical (2^512) δ) :
    1245117/10000000 < δ/4 ∧ δ/4 < 1245118/10000000 := by
  obtain ⟨h₀,h₁,he⟩ := h
  have hq : 65537 ≤ (2:ℕ)^512 := by
    exact le_trans (by decide : 65537 ≤ (2:ℕ)^17) (Nat.pow_le_pow_right (by decide) (by decide))
  have hl : 1/2 ≤ log 2 := by
    have hx := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at hx
    linarith
  have hu : log (↑((2:ℕ)^512):ℝ) = 512*log 2 := by
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
    norm_num
  rw [qaryEntropy,Int.cast_sub,Int.cast_natCast,Int.cast_one,hu] at he
  obtain ⟨ha,hb⟩ := almost_power hq
  rw [hu] at ha hb
  have hd : 255/512 ≤ δ := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < log 2)
    have ht : binEntropy δ ≤ log 2 := binEntropy_le_log_two
    have hh : 512*log 2/2 ≤ δ*(512*log 2) + log 2 :=
      he.symm.le.trans (add_le_add (mul_le_mul_of_nonneg_left hb h₀.le) ht)
    linarith only [hh]
  have hx : (1-2*δ)^2 ≤ 1/65536 := by
    have h' : 0 ≤ 1-2*δ := by linarith
    nlinarith
  have h₃ : δ ≤ 1245118/2500000 := by
    have hp : 0 ≤ δ-255/512 := by linarith
    have hf := binary_floor h₀ (show δ < 1 by linarith)
    linarith only [he,hf,hx,h₁,mul_le_mul_of_nonneg_left ha h₀.le,
      mul_le_mul_of_nonneg_left hl hp]
  refine ⟨by linarith,?_⟩
  have hf := binary_floor h₀ (show δ < 1 by linarith)
  linarith only [he,hf,hx,h₃,mul_le_mul_of_nonneg_left ha h₀.le,
    mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hd)]

end Juntas.Decoding
