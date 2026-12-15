import Juntas.Growth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Exponent calculus. A clock is a natural-valued function, including
the zero clock. The scale is the natural logarithm of the reference
time. The theorems concern bounds on clocks, independent of the
computational hypotheses. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas

def Fast (scale : ℕ → ℝ) (T : ℕ → ℕ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, (T i:ℝ) ≤ exp (ε*scale i)

def Little (x y : ℕ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, x i ≤ ε*y i

variable {a b c : ℕ → ℝ} {f g : ℕ → ℕ}

namespace Fast
theorem mono (hf : Fast a f) (h : ∀ᶠ i in atTop, g i ≤ f i) : Fast a g := by
  intro ε he
  filter_upwards [hf ε he,h] with i hh hg
  exact le_trans (by exact_mod_cast hg) hh

theorem const (ha : Tendsto a atTop atTop) (r : ℕ) : Fast a (fun _ => r) := by
  intro ε he
  exact (tendsto_exp_atTop.comp (ha.const_mul_atTop he)).eventually (eventually_ge_atTop _)

theorem mul (hf : Fast a f) (hg : Fast a g) : Fast a (fun i => f i*g i) := by
  intro ε he
  filter_upwards [hf (ε/2) (by positivity),hg (ε/2) (by positivity)] with i hh h'
  rw [Nat.cast_mul,show ε*a i = ε/2*a i + ε/2*a i by ring,exp_add]
  exact mul_le_mul hh h' (by positivity) (exp_pos _).le

theorem pow (hf : Fast a f) (m : ℕ) (ha : Tendsto a atTop atTop) :
    Fast a (fun i => f i^m) := by
  induction m with
  | zero => simpa using const ha 1
  | succ m ih => simpa only [pow_succ] using ih.mul hf

theorem add (hf : Fast a f) (hg : Fast a g) (ha : Tendsto a atTop atTop) :
    Fast a (fun i => f i+g i) := by
  have hm : Fast a (fun i => max (f i) (g i)) := by
    intro ε he
    filter_upwards [hf ε he,hg ε he] with i h₁ h₂
    simpa using max_le h₁ h₂
  apply ((const ha 2).mul hm).mono
  filter_upwards with i
  omega

theorem rescale (hf : Fast a f) {r : ℝ} (hr : 0 < r)
    (hab : ∀ᶠ i in atTop, a i ≤ r*b i) : Fast b f := by
  intro ε he
  filter_upwards [hf (ε/r) (by positivity),hab] with i h₁ h₂
  refine h₁.trans (exp_le_exp.mpr ?_)
  have hh := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ ε/r by positivity)
  rwa [← mul_assoc,div_mul_cancel₀ _ hr.ne'] at hh

theorem comp (hf : Fast a f) (hg : Tendsto g atTop atTop) : Fast (a ∘ g) (f ∘ g) :=
  fun ε he => hg.eventually (hf ε he)

theorem of_log (h : Little (fun i => log (f i)) a) : Fast a f := by
  intro ε he
  filter_upwards [h ε he] with i hi
  by_cases h₀ : f i = 0
  · rw [h₀,Nat.cast_zero]; exact (exp_pos _).le
  exact (log_le_iff_le_exp (by positivity)).mp hi

theorem tape (h : Little (fun i => (f i:ℝ)) a) : Fast a (fun i => 2^f i) := by
  apply of_log
  intro ε he
  filter_upwards [h ε he] with i hi
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
  exact le_trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])) hi

end Fast

theorem Little.rescale (h : Little a b) {r : ℝ} (hr : 0 < r)
    (hbc : ∀ᶠ i in atTop, b i ≤ r*c i) : Little a c := by
  intro ε he
  filter_upwards [h (ε/r) (by positivity),hbc] with i h₁ h₂
  have hh := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ ε/r by positivity)
  rw [← mul_assoc,div_mul_cancel₀ _ hr.ne'] at hh
  exact h₁.trans hh

theorem Little.mult (h : Little a b) (hc : ∀ᶠ i in atTop, 0 ≤ c i) :
    Little (fun i => a i*c i) (fun i => b i*c i) := by
  intro ε he
  filter_upwards [h ε he,hc] with i hh hi
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh hi

theorem logScale_index (a : ℕ → ℝ) (ha : Tendsto a atTop atTop) :
    Fast (fun i => a i*log i) (fun i => i) := by
  apply Fast.of_log
  intro ε he
  filter_upwards [ha.eventually (eventually_ge_atTop (1/ε)),eventually_ge_atTop 1] with i hh hi
  rw [← mul_assoc]
  apply le_mul_of_one_le_left (log_nonneg (by exact_mod_cast hi))
  rw [div_le_iff₀ he] at hh
  linarith

end Juntas
