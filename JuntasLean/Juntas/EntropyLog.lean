import Juntas.Eventual
import Mathlib.Data.Nat.Sqrt

/-! Entropy of sparse binary secrets. The elementary induction avoids
rounding a real-valued Stirling bound. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas

theorem choose_lower {k N a : ℕ} (ha : 1 ≤ a) (h : k*a ≤ N) : a^k ≤ N.choose k := by
  induction k generalizing N with
  | zero => simp
  | succ k ih =>
    cases N with
    | zero =>
      rw [Nat.succ_mul] at h
      omega
    | succ N =>
      change (k+1)*a ≤ N+1 at h
      have hp : k*a ≤ N := by rw [Nat.succ_mul] at h; omega
      apply Nat.le_of_mul_le_mul_right _ (show 0 < k+1 by omega)
      rw [← Nat.add_one_mul_choose_eq,pow_succ]
      calc
        _ = (k+1)*a*a^k := by ring
        _ ≤ _ := Nat.mul_le_mul h (ih hp)

namespace LWE

def sparsity (d : ℕ) := Nat.sqrt (d-1) + 1
def logDim (d : ℕ) := 12*qBits d*(sparsity d + 1)
def logColumns (d : ℕ) := 2^(logDim d)
def logInput (d : ℕ) := 9*qBits d*(logColumns d+1)
def logRelevance (d : ℕ) := Nat.log 2 (logInput d)

theorem qBits_pos (d : ℕ) : 0 < qBits d := by unfold qBits cBits; omega

theorem kfits {d : ℕ} (hd : 2 ≤ d) : d ≤ 2^qBits d := by
  have he : d ≤ widthBound d := Nat.le_self_pow (by decide) d
  have hb : widthBound d ≤ base d := by have := (base_bounds hd).1; omega
  rw [← bit_length,modulus]
  exact (he.trans hb).trans (Nat.le_self_pow (by decide) _)

theorem sqrt_parameters {d : ℕ} (hd : 1 ≤ d) :
    1 ≤ sparsity d ∧ sparsity d ≤ d ∧ d ≤ sparsity d * sparsity d ∧
    sparsity d ≤ Nat.sqrt d + 1 := by
  have h := Nat.lt_succ_sqrt (d-1)
  simp only [Nat.succ_eq_add_one] at h
  have he := Nat.sqrt_le_self (d-1)
  have hh := Nat.sqrt_le_sqrt (show d-1 ≤ d by omega)
  unfold sparsity
  omega

theorem size_log {d : ℕ} (hd : 2 ≤ d) :
    sparsity d ≤ logColumns d ∧
    9*qBits d*(sparsity d+1) ≤ logRelevance d ∧ logColumns d ≤ logInput d := by
  have hv := qBits_pos d
  have hx : qBits d ≤ logDim d := by
    unfold logDim
    exact le_trans (by omega : qBits d ≤ 12*qBits d) (Nat.le_mul_of_pos_right _ (by omega))
  have hs := (sqrt_parameters (show 1 ≤ d by omega)).2.1
  have hn : logColumns d ≤ logInput d := by
    unfold logInput
    exact le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ (by omega))
  refine ⟨hs.trans ((kfits hd).trans (Nat.pow_le_pow_right (by decide) hx)),?_,hn⟩
  apply Nat.le_log_of_pow_le (by decide)
  refine le_trans (b := logColumns d) ?_ hn
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.mul_le_mul_right _ (by omega)

theorem high_entropy {k d v : ℕ} (hd : 2 ≤ d) (hk : k ≤ d)
    (hv : qBits d ≤ v) (he : 2*qBits d*d ≤ (v-qBits d)*k) :
    modulus d ^ d * 2^d ≤ (2^v).choose k := by
  have hh : k*2^(v-qBits d) ≤ 2^v := by
    refine le_trans (Nat.mul_le_mul_right _ (hk.trans (kfits hd))) ?_
    rw [← pow_add,Nat.add_sub_of_le hv]
  refine le_trans ?_ (choose_lower (one_le_pow₀ (by decide)) hh)
  rw [bit_length,← pow_mul,← pow_add,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have := Nat.le_mul_of_pos_left d (qBits_pos d)
  linarith

theorem entropy_of_choose {N k : ℕ → ℕ} (h : ∀ᶠ d in atTop,
    modulus d^d * 2^d ≤ (N d).choose (k d)) : Entropy N k := by
  have he : ExpDecay (fun d => 1/(2:ℝ)^d) := by
    refine ⟨log 2,Real.log_pos (by norm_num),?_⟩
    filter_upwards with d
    rw [abs_of_pos (by positivity),Real.exp_neg,mul_comm,exp_nat_mul,exp_log (by norm_num),one_div]
  apply ExpDecay.tendsto
  apply he.mono
  filter_upwards [h] with d hd
  have hq := NeZero.pos (modulus d)
  have hn : 0 < ((N d).choose (k d) : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by positivity) hd)
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity),
    div_le_div_iff₀ hn (by positivity),one_mul]
  exact_mod_cast hd

theorem log_entropy : Entropy logColumns sparsity := by
  apply entropy_of_choose
  filter_upwards [eventually_ge_atTop 2] with d hd
  obtain ⟨hk,hu,hl,_⟩ := sqrt_parameters (show 1 ≤ d by omega)
  have hv : qBits d ≤ logDim d := by
    unfold logDim
    exact le_trans (by omega : qBits d ≤ 12*qBits d) (Nat.le_mul_of_pos_right _ (by omega))
  apply high_entropy hd hu hv
  have hx : 2*qBits d*sparsity d ≤ logDim d - qBits d := by
    unfold logDim
    rw [mul_add,mul_one]
    have := Nat.mul_le_mul_right (sparsity d) (by omega : 2*qBits d ≤ 12*qBits d)
    omega
  have hh := Nat.mul_le_mul_left (2*qBits d) hl
  exact hh.trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hx)

end LWE
end Juntas
