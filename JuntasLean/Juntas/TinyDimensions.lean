import Juntas.ShortScale

/-! Entropy and subexponential input length in the smaller regime. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas.LWE.Small
variable {ε : ℝ}

theorem dimension_eventually (ε : ℝ) :
    ∀ᶠ d in atTop, 1 ≤ chosen ε d ∧ chosen ε d ≤ columns ε d ∧ chosen ε d ≤ d ∧
      modulus d ^ d * 2^d ≤ (columns ε d).choose (chosen ε d) := by
  filter_upwards [eventually_ge_atTop 2,scale_room ε] with d hd hs
  obtain ⟨hb,ht,hk⟩ := enough_entropy (stretch_pos ε hd) (qBits_pos d) hs.1
    (show block ε d = d/stretch ε d from rfl)
  have hN : d ≤ columns ε d := (kfits hd).trans (Nat.pow_le_pow_right (by decide) hb)
  refine ⟨?_,hk.trans hN,hk,high_entropy hd hk hb ht⟩
  have h₁ := stretch_pos ε hd
  have h₂ := qBits_pos d
  unfold chosen
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

theorem tiny_entropy (ε : ℝ) : Entropy (columns ε) (chosen ε) :=
  entropy_of_choose ((dimension_eventually ε).mono (fun _ h => h.2.2.2))

theorem tiny_columns (he : 0 < ε) : Subexp (columns ε) := by
  intro a ha
  filter_upwards [(tendsto_natCast_atTop_atTop.comp (stretch_tends he)).eventually
    (eventually_ge_atTop (log 2/a))] with d hd
  change log 2/a ≤ (stretch ε d:ℝ) at hd
  rw [div_le_iff₀ ha] at hd
  rw [columns,Nat.cast_pow,Nat.cast_ofNat,← log_le_iff_le_exp (by positivity),log_pow]
  have hh : (block ε d:ℝ)*stretch ε d ≤ d := by
    exact_mod_cast Nat.div_mul_le_self d (stretch ε d)
  linarith only [mul_le_mul_of_nonneg_left hh ha.le,
    mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) (block ε d))]

theorem qBits_subexp : Subexp qBits := by
  apply ((Subexp.constant 480).mul (Subexp.index.add (Subexp.constant 1))).mono
  filter_upwards [eventually_ge_atTop 2] with d hd
  exact (bits_bound hd).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.log_le_self _ _) _))

theorem tiny_original (he : 0 < ε) : Subexp (original ε) :=
  ((Subexp.constant 9).mul qBits_subexp).mul ((tiny_columns he).add (Subexp.constant 1))

theorem original_tends (ε : ℝ) : Tendsto (original ε) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_ge_atTop 2,scale_room ε] with d hd hs
  obtain ⟨hb,_,_⟩ := enough_entropy (stretch_pos ε hd) (qBits_pos d) hs.1
    (show block ε d = d/stretch ε d from rfl)
  have hh : columns ε d ≤ original ε d := by
    have h := qBits_pos d
    exact le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ (by omega))
  exact (kfits hd).trans ((Nat.pow_le_pow_right (by decide) hb).trans hh)

theorem size_tends (ε : ℝ) : Tendsto (size ε) atTop atTop :=
  tendsto_atTop_mono (fun d => padding_lower (original ε d)) (original_tends ε)

theorem size_small (he : 0 < ε) : Subexp (size ε) :=
  ((tiny_original he).pow 2).mono (((original_tends ε).eventually (eventually_ge_atTop 2)).mono
    (fun _ hn => padding_upper hn))

end Juntas.LWE.Small
