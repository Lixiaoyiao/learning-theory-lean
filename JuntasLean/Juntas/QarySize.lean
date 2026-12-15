import Juntas.BinomialMass
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! Two-sided entropy estimates in nats. The constant factor lost on
the lower side is at most n+1. -/
noncomputable section
open Finset Real
namespace Juntas.Decoding
variable {q n w : ℕ} {p : ℝ}

def sphereSize (q n w : ℕ) := (n.choose w:ℝ)*((q-1:ℕ):ℝ)^w

theorem binMass_bounds (hw : w ≤ n) (hp : 0 < p) (h : p < 1) (hm : n*p = (w:ℝ)) :
    1/((n:ℝ)+1) ≤ binMass n p w ∧ binMass n p w ≤ 1 := by
  have he := binMass_sum n p
  constructor
  · rw [div_le_iff₀ (by positivity)]
    conv_lhs => rw [← he]
    refine (sum_le_sum (s := range (n+1)) (g := fun _ => binMass n p w)
      (fun _ hi => binMass_mode hp h hw hm (Nat.lt_succ_iff.mp (mem_range.mp hi)))).trans_eq ?_
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_comm]
  exact (single_le_sum (f := binMass n p) (fun i _ => binMass_pos hp.le h.le n i)
    (mem_range.mpr (Nat.lt_succ_of_le hw))).trans_eq he

theorem entropy_weight (hq : 2 ≤ q) (hw : w ≤ n) (hp : 0 < p) (h : p < 1)
    (hm : n*p = (w:ℝ)) :
    sphereSize q n w = exp (n*qaryEntropy q p) * binMass n p w := by
  have he : n*qaryEntropy q p = log (((q-1:ℕ):ℝ)^w) -
      log (p^w) - log ((1-p)^(n-w)) := by
    rw [qaryEntropy,binEntropy,log_inv,log_inv,log_pow,log_pow,log_pow,
      Nat.cast_sub hw,Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one]
    push_cast
    rw [← hm]
    ring
  have hq' : 0 < ((q-1:ℕ):ℝ) := by exact_mod_cast (show 0 < q-1 by omega)
  rw [he,exp_sub,exp_sub,exp_log (by positivity),exp_log (by positivity),
    exp_log (by exact pow_pos (sub_pos.mpr h) _),sphereSize,binMass]
  have : 0 < 1-p := sub_pos.mpr h
  field_simp

theorem shell_bounds (hq : 2 ≤ q) (hw : w < n) :
    exp (n*qaryEntropy q (w/n)) / ((n:ℝ)+1) ≤ sphereSize q n w ∧
    sphereSize q n w ≤ exp (n*qaryEntropy q (w/n)) := by
  by_cases h₀ : w = 0
  · subst w
    simp [sphereSize]
    exact inv_le_one_of_one_le₀ (by simp)
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp : 0 < (w:ℝ)/n := by positivity
  have h : (w:ℝ)/n < 1 := (div_lt_one hn).mpr (by exact_mod_cast hw)
  have he : (n:ℝ)*(w/n) = (w:ℝ) := mul_div_cancel₀ _ hn.ne'
  rw [entropy_weight hq hw.le hp h he]
  obtain ⟨h₁,h₂⟩ := binMass_bounds hw.le hp h he
  constructor
  · rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h₁ (exp_pos _).le
  exact mul_le_of_le_one_right (exp_pos _).le h₂

end Juntas.Decoding
