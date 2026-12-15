import Juntas.LogPower

/-! Corollary 20, smaller juntas. The stretch is
ceil((ceil(log₂ d))^(ε/2)), and the code uses exactly 3bL positions. -/
noncomputable section
open Real Filter
open scoped Topology
namespace Juntas.LWE.Small

def stretch (ε : ℝ) (d : ℕ) := ⌈(Nat.clog 2 d:ℝ) ^ (ε/2)⌉₊
def block (ε : ℝ) (d : ℕ) := d / stretch ε d
def columns (ε : ℝ) (d : ℕ) := 2^block ε d
def chosen (ε : ℝ) (d : ℕ) := 3*qBits d*stretch ε d
def original (ε : ℝ) (d : ℕ) := 9*qBits d*(columns ε d+1)
def size (ε : ℝ) (d : ℕ) := ddPad (original ε d)
def bound (ε : ℝ) (n : ℕ) := ⌊(Nat.log 2 (Nat.log 2 n):ℝ) ^ (2+ε)⌋₊

variable {ε : ℝ} {d : ℕ}

theorem factor_tends (he : 0 < ε) :
    Tendsto (fun d : ℕ => (Nat.clog 2 d:ℝ)^(ε/2)) atTop atTop :=
  (tendsto_rpow_atTop (half_pos he)).comp (tendsto_natCast_atTop_atTop.comp clog_tends)

theorem stretch_tends (he : 0 < ε) : Tendsto (stretch ε) atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [(factor_tends he).eventually (eventually_ge_atTop (n:ℝ))] with d hd
  exact_mod_cast hd.trans (Nat.le_ceil _)

theorem stretch_pos (ε : ℝ) (hd : 2 ≤ d) : 1 ≤ stretch ε d := by
  have hc : 0 < (Nat.clog 2 d:ℝ) := by exact_mod_cast (clog_adjacent hd).1
  exact Nat.ceil_pos.mpr (rpow_pos_of_pos hc _)

theorem stretch_le (ε : ℝ) (hd : 2 ≤ d) :
    stretch ε d ≤ (Nat.clog 2 d)^⌈ε/2⌉₊ := by
  have hc : 1 ≤ (Nat.clog 2 d:ℝ) := by exact_mod_cast (clog_adjacent hd).1
  apply Nat.ceil_le.mpr
  rw [Nat.cast_pow,← Real.rpow_natCast]
  exact rpow_le_rpow_of_exponent_le hc (Nat.le_ceil _)

theorem scale_room (ε : ℝ) :
    ∀ᶠ d in atTop, 3*(qBits d+1)*stretch ε d ≤ d ∧ 4*(stretch ε d)^2 ≤ d := by
  let a := ⌈ε/2⌉₊
  filter_upwards [eventually_ge_atTop 2,clog_power 3000 (1+a),clog_power 4 (a*2)] with d hd hu hv
  have hc := (clog_adjacent hd).1
  have hb := upper_clog_bits hd
  have ht := stretch_le ε hd
  rw [pow_add,pow_one,← mul_assoc] at hu
  rw [pow_mul] at hv
  exact ⟨(Nat.mul_le_mul (by omega : 3*(qBits d+1) ≤ 3000*Nat.clog 2 d) ht).trans hu,
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2)).trans hv⟩

theorem enough_entropy {b L v : ℕ} (hL : 1 ≤ L) (hb : 1 ≤ b)
    (h : 3*(b+1)*L ≤ d) (hv : v = d/L) :
    b ≤ v ∧ 2*b*d ≤ (v-b)*(3*b*L) ∧ 3*b*L ≤ d := by
  have h₁ : 3*(b+1) ≤ v := by rw [hv]; exact (Nat.le_div_iff_mul_le hL).mpr h
  have h₂ : d < (v+1)*L := by rw [hv]; exact (Nat.div_lt_iff_lt_mul hL).mp (by omega)
  have hh : b ≤ v := by omega
  have h₃ : 2*d ≤ (v-b)*(3*L) := by
    have he := Nat.sub_add_cancel hh
    nlinarith only [h,h₂,congrArg (fun x : ℕ => x*L) he]
  refine ⟨hh,?_,by nlinarith⟩
  exact le_trans (b := b*(2*d)) (le_of_eq (by ring))
    ((Nat.mul_le_mul_left b h₃).trans_eq (by ring))

theorem block_large {L v : ℕ} (hL : 1 ≤ L) (h : 4*L^2 ≤ d) (hv : v = d/L) :
    d ≤ v^2 := by
  have hh : 2*L ≤ v := by
    rw [hv,Nat.le_div_iff_mul_le hL]
    nlinarith
  have he : d < (v+1)*L := by rw [hv]; exact (Nat.div_lt_iff_lt_mul hL).mp (by omega)
  nlinarith

end Juntas.LWE.Small
