import Juntas.ShortScale

/-! The power-of-two padding has an integral double logarithm. The
chosen relevance therefore fits even when ε is an arbitrarily small
positive constant. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas.LWE.Small
variable {ε : ℝ} {d : ℕ}

theorem original_lower (ε : ℝ) (d : ℕ) : columns ε d ≤ original ε d := by
  have h := qBits_pos d
  exact le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ (by omega))

theorem index_lower (ε : ℝ) {d : ℕ} (hd : 2 ≤ d) (h : 4*(stretch ε d)^2 ≤ d) :
    Nat.clog 2 d ≤ 2*ddIndex (original ε d) := by
  let j := ddIndex (original ε d)
  have hv : block ε d ≤ 2^j := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (show 2^block ε d ≤ 2^(2^j:ℕ) from
      (original_lower ε d).trans (padding_lower _))
  have hb := block_large (stretch_pos ε hd) h (show block ε d = d/stretch ε d from rfl)
  apply Nat.clog_le_of_le_pow
  rw [mul_comm 2,pow_mul]
  exact hb.trans (Nat.pow_le_pow_left hv _)

theorem target_bits {a b L j : ℕ} (he : 0 < ε)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hl : 1 ≤ L) (hba : b ≤ 960*a)
    (hla : (L:ℝ) ≤ 2*(a:ℝ)^(ε/2))
    (hj : a ≤ 2*j)
    (hbig : 72000000*(2:ℝ)^(2+ε) ≤ (a:ℝ)^(ε/2)) :
    9*b*(3*b*L+1) ≤ ⌊(j:ℝ)^(2+ε)⌋₊ := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have h₁ : 9*b*(3*b*L+1) ≤ 36*b^2*L := by
    have h : 1 ≤ b*L := one_le_mul_of_one_le_of_one_le hb hl
    nlinarith [Nat.mul_le_mul_left b h]
  have h₂ : 36*b^2*L ≤ 36000000*a^2*L := by
    have ht := Nat.pow_le_pow_left hba 2
    rw [mul_pow] at ht
    exact Nat.mul_le_mul_right _ (by linarith only [ht,Nat.zero_le (a^2)])
  have h₃ : (2:ℝ)^(2+ε) * (a:ℝ)^(ε/2) * 72000000 ≤ (a:ℝ)^ε := by
    have hm := mul_le_mul_of_nonneg_right hbig (rpow_nonneg ha'.le (ε/2))
    rw [show (a:ℝ)^ε=(a:ℝ)^(ε/2)*(a:ℝ)^(ε/2) by
      rw [← rpow_add ha']; congr 1; ring]
    linarith only [hm]
  have h₄ : (a:ℝ)^(2+ε) ≤ (2:ℝ)^(2+ε)*(j:ℝ)^(2+ε) := by
    rw [← mul_rpow (by norm_num) (by positivity)]
    exact rpow_le_rpow ha'.le (by exact_mod_cast hj) (by positivity)
  rw [Real.rpow_add ha',Real.rpow_ofNat] at h₄
  apply (h₁.trans h₂).trans
  apply Nat.le_floor
  push_cast
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^(2+ε) by positivity)
  have hh := mul_le_mul_of_nonneg_left hla
    (show 0 ≤ (2:ℝ)^(2+ε)*36000000*(a:ℝ)^2 by positivity)
  linarith only [hh,mul_le_mul_of_nonneg_left h₃ (sq_nonneg (a:ℝ)),h₄]

theorem fits_eventually (he : 0 < ε) :
    ∀ᶠ d in atTop, 9*qBits d*(chosen ε d+1) ≤ bound ε (size ε d) := by
  filter_upwards [eventually_ge_atTop 2,scale_room ε,
    (factor_tends he).eventually (eventually_ge_atTop (72000000*(2:ℝ)^(2+ε)))] with d hd hs hh
  rw [bound,size,ddPad,Nat.log_pow (by decide),Nat.log_pow (by decide)]
  have hc := (clog_adjacent hd).1
  refine target_bits he hc (qBits_pos _) (stretch_pos ε hd) (upper_clog_bits hd) ?_
    (index_lower ε hd hs.2) hh
  have hl : 1 ≤ (Nat.clog 2 d:ℝ)^(ε/2) := one_le_rpow (by exact_mod_cast hc) (by positivity)
  unfold stretch
  linarith [Nat.ceil_lt_add_one (show 0 ≤ (Nat.clog 2 d:ℝ)^(ε/2) by positivity)]

end Juntas.LWE.Small
