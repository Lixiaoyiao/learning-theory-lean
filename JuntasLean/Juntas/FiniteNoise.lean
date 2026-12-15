import Juntas.TicketLaw
import Juntas.Asymptotics

/-! A single support and precision schedule for every auxiliary
Gaussian in the transposed hybrid and the source reuse step. The
input width supplied by the challenger is never rounded here. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas.LWE
open Gaussian

def auxiliary (d q : ℕ) [NeZero q] (V : ℚ) :=
  (Law.uniform (Fin (2^(2*d^2+1)))).map
    (fun i => (Numeric.takeTicket V (2*d^2) (d^10) i : ZMod q))

def auxLoss (d : ℕ) := 4 * exp (-(1*(d:ℝ))) + (2*d^10+1:ℕ)/(finitePrecision d:ℝ)

variable {d q k : ℕ} [NeZero q]
theorem aux_nonneg (d : ℕ) : 0 ≤ auxLoss d := by unfold auxLoss; positivity

theorem aux_decay : ExpDecay auxLoss := by
  have h₁ := (exp_decay (by norm_num : (0:ℝ)<1)).times (Subexp.constant 4)
  have h₂ := precision_decay.times (((Subexp.constant 2).mul (Subexp.index.pow 10)).add
    (Subexp.constant 1))
  simpa only [auxLoss,Nat.cast_ofNat,mul_one_div] using h₁.add h₂

theorem aux_close (hd : 2 ≤ d) {U : ℝ} (hu : 0 < U) (h₀ : 1 ≤ U)
    (h₁ : U ≤ (d:ℝ)^16) {V : ℚ} (h : (V:ℝ) = U) :
    Close (auxLoss d) (wrap hu q) (auxiliary d q V) := by
  subst U
  have hh := Numeric.ticket_gaussian (V := V) (by exact_mod_cast h₀) (2*d^2) (d^10) q hu
  refine hh.weaken ?_
  rw [auxLoss,finitePrecision,Nat.cast_pow,Nat.cast_ofNat]
  refine add_le_add ?_ le_rfl
  unfold cutLoss
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [exp_le_exp,Nat.cast_pow,← pow_mul,div_le_iff₀ (by positivity)]
  have hp : 1 ≤ (d:ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hl : (d:ℝ)^17 ≤ (d:ℝ)^(10*2) := pow_le_pow_right₀ hp (by decide)
  have he := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) d)
  rw [← pow_succ'] at he
  norm_num at he hl ⊢
  have hh' := he.trans hl
  linarith only [hh',mul_le_mul_of_nonneg_right pi_gt_three.le
    (show 0 ≤ (d:ℝ)^20 by positivity),pow_nonneg (Nat.cast_nonneg (α := ℝ) d) 20]

theorem primary_close (hd : 2 ≤ d) :
    Close (auxLoss d) (wrap (sigma_pos hd) q) (auxiliary d q ((d:ℚ)^14)) := by
  have hp : 1 ≤ (d:ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  exact aux_close hd _ (one_le_pow₀ hp) (pow_le_pow_right₀ hp (by decide)) (by push_cast; rfl)

theorem extra_close (hd : 2 ≤ d) (hk : 0 < k) (hkd : k ≤ d) :
    Close (auxLoss d) (wrap (extra_pos (sigma_pos hd) hk) q)
      (auxiliary d q (2*k*(d:ℚ)^14)) := by
  have hp : 1 ≤ (d:ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hh : (2:ℝ)*k ≤ (d:ℝ)^2 := by
    have h₁ : (2:ℝ) ≤ d := by exact_mod_cast hd
    have h₂ : (k:ℝ) ≤ d := by exact_mod_cast hkd
    nlinarith
  refine aux_close hd _ ((one_le_pow₀ hp).trans (extra_ge (sigma_pos hd) hk)) ?_ ?_
  · rw [extraWidth,show 16=2+14 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  simp [extraWidth]

theorem short_close (hd : 2 ≤ d) :
    Close (auxLoss d) (wrap (tau_pos hd) q) (auxiliary d q ((d:ℚ)^4)) := by
  have hp : 1 ≤ (d:ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  exact aux_close hd _ (one_le_pow₀ hp) (pow_le_pow_right₀ hp (by decide)) (by push_cast; rfl)

theorem correction_close (hd : 2 ≤ d) (t : Guess d) :
    Close (auxLoss d) (wrap (correction_pos hd t) q)
      (auxiliary d q ((d:ℚ)^14 - t.val*(d:ℚ)^4)) := by
  have hp : 1 ≤ (d:ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  refine aux_close hd _ ((one_le_pow₀ hp).trans
    (correction_large hd (Nat.le_of_lt_succ t.isLt))) ?_ ?_
  · exact (sub_le_self _ (by positivity)).trans (pow_le_pow_right₀ hp (by decide))
  simp [correction]

end Juntas.LWE
