import Juntas.TradeSequence

/-! Counting the tapes, example slots, and the number of centers.
Any fixed polynomial in this joint budget has sparse time N^o(k). -/
noncomputable section
open Real Filter
namespace Juntas.Trade
variable {r : ℕ → ℕ} {s : ℕ → ℝ} {M Q T : ℕ → ℕ}

def measure (n b m q t : ℕ) :=
  (n + 2^b + (m+checkCount q+2000)*b + t + 1) * 2^q

namespace Sequence
variable (h : Sequence r s)
include h

theorem centers : Fast (sparseScale r s) (fun N => 2^blocks (r N) (s N)) := by
  apply h.base_time.mono
  filter_upwards [h.fits] with N hn
  have hb : blocks (r N) (s N) ≤ precision N-1 := by have := hn.noise_ok.2; omega
  have he : 1 < N := by have := hn.enough; omega
  exact ((Nat.pow_le_pow_left (by decide : 2 ≤ 16) _).trans
    (Nat.pow_le_pow_right (by decide) hb)).trans (Nat.pow_pred_clog_lt_self (by decide) he).le

theorem trials (hm : Fast (learnerScale r s) M)
    (hq : Little (fun N => Q N) (learnerScale r s)) :
    Fast (sparseScale r s) (fun N => (M N+checkCount (Q N)+2000)*blocks (r N) (s N)) := by
  have hs := h.sparse_large
  have hq' := (h.base_time.pow 2 hs).mono (h.query_count hq)
  have he := (Fast.const hs 512).mul (hq'.add (Fast.const hs 8) hs)
  have hb : Fast (sparseScale r s) (fun N => blocks (r N) (s N)) :=
    h.centers.mono (Eventually.of_forall fun _ => Nat.lt_two_pow_self.le)
  exact (((h.run_time hm).add he hs).add (Fast.const hs 2000) hs).mul hb

theorem resource (hm : Fast (learnerScale r s) M)
    (hq : Little (fun N => Q N) (learnerScale r s))
    (ht : Fast (learnerScale r s) T) (p : ℕ) :
    Fast (sparseScale r s) (fun N => measure N (blocks (r N) (s N)) (M N) (Q N) (T N)^p) := by
  have hs := h.sparse_large
  exact ((((((h.base_time.add h.centers hs).add (h.trials hm hq) hs).add
    (h.run_time ht) hs).add (Fast.const hs 1) hs).mul (h.query_time hq)).pow p hs)

theorem polynomial (p : ℕ) :
    Fast (learnerScale r s) (fun N => (N^2)^p) := by
  refine ((h.base_time.pow 2 h.sparse_large).pow p h.sparse_large).rescale
    (by norm_num : (0:ℝ)<1) ?_
  filter_upwards [h.fits,eventually_ge_atTop 1] with N hn hp
  unfold sparseScale sparse learnerScale
  rw [Nat.cast_pow,log_pow,Nat.cast_ofNat,one_mul]
  linarith only [mul_le_mul_of_nonneg_right hn.exponent.2
    (log_nonneg (by exact_mod_cast hp : (1:ℝ) ≤ N))]

theorem zero_queries : Little (fun _ => 0) (learnerScale r s) := by
  intro ε he
  filter_upwards [h.fits,eventually_ge_atTop 1] with N hn hp
  have ht : 0 ≤ log ((N^2:ℕ):ℝ) := log_nonneg (by exact_mod_cast one_le_pow₀ (n := 2) hp)
  exact mul_nonneg he.le (mul_nonneg ((sqrt_nonneg _).trans (le_max_left _ _)) ht)

end Sequence
end Juntas.Trade
