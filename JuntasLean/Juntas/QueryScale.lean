import Juntas.DecodeBounds
import Juntas.Growth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Scale for the exponent statements. The normalization is
k log N, with N = 2^(8u) and natural log, so budget u k a = N^(a*k). -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas.Decoding

structure Regime (k : ℕ → ℕ) : Prop where
  grows : Tendsto k atTop atTop
  fits : ∀ᶠ u in atTop, k u ≤ 8*u

def sizeLog (u : ℕ) : ℝ := log (population u)
def scale (u k : ℕ) := (k:ℝ) * sizeLog u
def budget (u k : ℕ) (a : ℝ) := exp (a*scale u k)

theorem sizeLog_eq (u : ℕ) : sizeLog u = 8*u*log 2 := by
  simp [sizeLog,population,log_pow]

theorem sizeLog_nonneg (u : ℕ) : 0 ≤ sizeLog u := by
  rw [sizeLog_eq]
  have := log_pos (by norm_num : (1:ℝ)<2)
  positivity

theorem scale_nonneg (u k : ℕ) : 0 ≤ scale u k :=
  mul_nonneg (by positivity) (sizeLog_nonneg u)

theorem sizeLog_tends : Tendsto sizeLog atTop atTop := by
  rw [funext sizeLog_eq]
  exact (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<8)).atTop_mul_const
    (log_pos (by norm_num))

theorem budget_power (u k : ℕ) (a : ℝ) :
    budget u k a = (population u:ℝ) ^ (a*k) := by
  have hn : 0 < population u := by unfold population; positivity
  rw [budget,scale,sizeLog,Real.rpow_def_of_pos (by positivity)]
  congr 1
  ring

theorem budget_mono (u m : ℕ) {a b : ℝ} (h : a ≤ b) :
    budget u m a ≤ budget u m b :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (scale_nonneg _ _))

theorem budget_add (u m : ℕ) (a b : ℝ) :
    budget u m (a+b) = budget u m a * budget u m b := by
  rw [budget,budget,budget,add_mul,exp_add]

variable {k : ℕ → ℕ} {a b : ℝ} {f g : ℕ → ℝ}

theorem Regime.scale_tends (h : Regime k) :
    Tendsto (fun u => scale u (k u)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ sizeLog_tends
  filter_upwards [h.grows.eventually (eventually_ge_atTop 1)] with u hu
  exact le_mul_of_one_le_left (sizeLog_nonneg u) (by exact_mod_cast hu)

def AtRate (k : ℕ → ℕ) (a : ℝ) (f : ℕ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ u in atTop, |f u| ≤ budget u (k u) (a+ε)

theorem AtRate.of_bound (h : ∀ᶠ u in atTop, |f u| ≤ budget u (k u) a) :
    AtRate k a f := by
  intro ε he
  exact h.mono (fun u hu => hu.trans (budget_mono _ _ (by linarith)))

theorem AtRate.mono (h : AtRate k a f) (hb : a ≤ b)
    (hf : ∀ᶠ u in atTop, |g u| ≤ |f u|) : AtRate k b g := by
  intro ε he
  filter_upwards [h ε he,hf] with u hu hh
  exact hh.trans (hu.trans (budget_mono _ _ (by linarith)))

theorem AtRate.mul (hf : AtRate k a f) (hg : AtRate k b g) :
    AtRate k (a+b) (fun u => f u*g u) := by
  intro ε he
  filter_upwards [hf (ε/2) (by positivity),hg (ε/2) (by positivity)] with u hx hy
  rw [abs_mul,show a+b+ε=a+ε/2+(b+ε/2) by ring,budget_add]
  exact mul_le_mul hx hy (abs_nonneg _) (exp_pos _).le

theorem AtRate.add (hf : AtRate k a f) (hg : AtRate k a g) (h : Regime k) :
    AtRate k a (fun u => f u+g u) := by
  intro ε he
  have ht := tendsto_exp_atTop.comp (h.scale_tends.const_mul_atTop (half_pos he))
  filter_upwards [hf (ε/2) (by positivity),hg (ε/2) (by positivity),
    ht.eventually (eventually_ge_atTop 2)] with u hx hy ht'
  rw [show a+ε=a+ε/2+ε/2 by ring,budget_add]
  refine (abs_add_le _ _).trans ((add_le_add hx hy).trans ?_)
  rw [← mul_two]
  exact mul_le_mul_of_nonneg_left ht' (exp_pos _).le

theorem AtRate.vanish (hf : AtRate k a f) (h : Regime k) (ha : a < 0) :
    Tendsto f atTop (𝓝 0) := by
  have ht := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (h.scale_tends.const_mul_atTop (show 0 < -a/2 by linarith)))
  have he : Tendsto (fun u => budget u (k u) (a+ -a/2)) atTop (𝓝 0) := by
    apply ht.congr
    intro u
    simp only [Function.comp_apply,budget]
    congr 1
    ring
  have hh := hf (-a/2) (by linarith)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun u => -budget u (k u) (a+ -a/2)) atTop (𝓝 0) by simpa using he.neg)
    he (hh.mono (fun _ h => (abs_le.mp h).1)) (hh.mono (fun _ h => (abs_le.mp h).2))

end Juntas.Decoding
