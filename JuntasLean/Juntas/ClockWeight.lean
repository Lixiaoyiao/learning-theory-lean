import Juntas.IntermediateWeight
import Juntas.LearnRate

/-! Adaptive choice of k from a constructible clock at precision 1/(16n).
This is the additional quantifier choice after Corollary 25. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas.Decoding
variable {T : ℕ → ℕ}

def clockWeight (T : ℕ → ℕ) (u : ℕ) := middle (units u (T (bitLength u))) u

theorem units_pos (u t : ℕ) : 1 ≤ units u t := le_max_left _ _

theorem unit_cover (u t : ℕ) (hu : 0 < u) :
    (t:ℝ) ≤ exp (units u t * sizeLog u) := by
  by_cases ht : t = 0
  · rw [ht,Nat.cast_zero]; exact (exp_pos _).le
  have hp : 0 < sizeLog u := lt_of_lt_of_le (by positivity) (size_sandwich u).1
  rw [← log_le_iff_le_exp (by positivity),← div_le_iff₀ hp]
  exact le_trans (Nat.le_ceil _) (by exact_mod_cast (le_max_right 1 ⌈log (t:ℝ)/sizeLog u⌉₊))

theorem unit_upper (u t : ℕ) :
    (units u t:ℝ) ≤ log t/sizeLog u + 1 := by
  have he : 0 ≤ log t := by
    by_cases ht : t = 0
    · simp [ht]
    exact log_nonneg (by exact_mod_cast (show 1 ≤ t by omega))
  have hh := div_nonneg he (sizeLog_nonneg u)
  rw [units,Nat.cast_max,Nat.cast_one]
  exact max_le (by linarith) (Nat.ceil_lt_add_one hh).le

theorem units_small (hT : Fast (targetScale logarithmic) T) :
    Little (fun u => (units u (T (bitLength u)):ℝ)) (fun u => 8*u) := by
  intro ε he
  filter_upwards [bits_tend.eventually (hT (ε/8) (by positivity)),
    eventual_real (1/ε),eventually_ge_atTop 2] with u ht hh hu
  have hp : 0 < sizeLog u := lt_of_lt_of_le
    (by exact mul_pos (by norm_num) (by exact_mod_cast (by omega : 0 < u))) (size_sandwich u).1
  have hr : (logarithmic (bitLength u):ℝ) ≤ 2*(8*u) := by
    exact_mod_cast (by rw [logarithmic,input_log]; omega :
      logarithmic (bitLength u) ≤ 2*(8*u))
  have hl : log (bitLength u) ≤ 2*sizeLog u := by
    rw [input_bits,Nat.cast_pow,Nat.cast_ofNat,log_pow,sizeLog_eq]
    push_cast
    have hle : (2:ℝ) ≤ u := by exact_mod_cast hu
    have hlog := log_pos (by norm_num : (1:ℝ)<2)
    linarith only [mul_le_mul_of_nonneg_right hle hlog.le,hlog]
  have h₁ : targetScale logarithmic (bitLength u) ≤ 4*(8*u)*sizeLog u := by
    exact le_trans (mul_le_mul_of_nonneg_left hl (by positivity)) (by
      linarith only [mul_le_mul_of_nonneg_right hr hp.le])
  have hx : log (T (bitLength u)) ≤ ε/8*targetScale logarithmic (bitLength u) := by
    by_cases h₀ : T (bitLength u) = 0
    · rw [h₀,Nat.cast_zero,log_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (log_nonneg
        (by exact_mod_cast (by rw [input_bits]; exact one_le_pow₀ (by decide) : 1 ≤ bitLength u))))
    exact (log_le_iff_le_exp (by positivity)).mpr ht
  refine (unit_upper u _).trans ?_
  rw [← le_sub_iff_add_le,div_le_iff₀ hp]
  rw [div_le_iff₀ he] at hh
  linarith only [hx,mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ ε/8),
    mul_le_mul_of_nonneg_right hh hp.le,hp]

theorem clock_regime (hT : Fast (targetScale logarithmic) T) :
    Regime (clockWeight T) ∧
    (∀ᶠ u in atTop, juntaSize (clockWeight T u) ≤ logarithmic (bitLength u)) ∧
    AtRate (clockWeight T) 0 (fun u => (guesses (clockWeight T u):ℝ)) ∧
    AtRate (clockWeight T) 0 (fun u => (T (bitLength u):ℝ)) := by
  have ht := units_small hT
  obtain ⟨h,h₁⟩ := middle_regime (fun u => units_pos _ _) ht
  refine ⟨h,h₁,guesses_sublinear (middle_less ht),?_⟩
  intro ε he
  filter_upwards [middle_more ht ε he,eventually_ge_atTop 1] with u hh hu
  rw [abs_of_nonneg (by positivity),zero_add]
  refine (unit_cover u _ hu).trans (exp_le_exp.mpr ?_)
  rw [scale,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (sizeLog_nonneg u)

end Juntas.Decoding
