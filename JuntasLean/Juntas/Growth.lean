import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Asymptotic calculus for sample counts and error accumulation.
Subexp f is log(max 1 f) = o(n), written without taking log at zero. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas

def Subexp (f : ℕ → ℕ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, (f n:ℝ) ≤ exp (c*n)

def ExpDecay (f : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, |f n| ≤ exp (-(c*n))

theorem eventual_real (t : ℝ) : ∀ᶠ n : ℕ in atTop, t ≤ (n:ℝ) :=
  (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t))

variable {f g : ℕ → ℕ}
theorem Subexp.mono (h : Subexp f) (hgf : ∀ᶠ n in atTop, g n ≤ f n) : Subexp g := by
  intro c hc
  filter_upwards [h c hc,hgf] with n hn hh
  exact le_trans (by exact_mod_cast hh) hn

theorem Subexp.constant (k : ℕ) : Subexp (fun _ => k) := by
  intro c hc
  filter_upwards [eventual_real (k/c)] with n hn
  rw [div_le_iff₀ hc] at hn
  linarith [add_one_le_exp (c*n)]

theorem Subexp.index : Subexp (fun n => n) := by
  intro c hc
  filter_upwards [eventual_real (4/c^2)] with n hn
  rw [div_le_iff₀ (by positivity)] at hn
  have he : c*n/2 ≤ exp (c*n/2) := by linarith [add_one_le_exp (c*n/2)]
  have ht := pow_le_pow_left₀ (by positivity) he 2
  rw [← Real.exp_nat_mul,Nat.cast_ofNat,show 2*(c*n/2) = c*n by ring] at ht
  have hh := mul_le_mul_of_nonneg_left hn (show 0 ≤ (n:ℝ) by positivity)
  linarith

theorem Subexp.mul (hf : Subexp f) (hg : Subexp g) : Subexp (fun n => f n * g n) := by
  intro c hc
  filter_upwards [hf (c/2) (by positivity),hg (c/2) (by positivity)] with n hn hm
  rw [Nat.cast_mul,show c*n = (c/2)*n + c/2*n by ring,Real.exp_add]
  exact mul_le_mul hn hm (by positivity) (by positivity)

theorem Subexp.add (hf : Subexp f) (hg : Subexp g) : Subexp (fun n => f n + g n) := by
  have hm : Subexp (fun n => max (f n) (g n)) := by
    intro c hc
    filter_upwards [hf c hc,hg c hc] with n hn hm
    simpa using max_le hn hm
  apply ((Subexp.constant 2).mul hm).mono
  filter_upwards with n
  omega

theorem Subexp.pow (hf : Subexp f) (k : ℕ) : Subexp (fun n => f n ^ k) := by
  induction k with
  | zero => simpa using Subexp.constant 1
  | succ k ih => simpa only [pow_succ] using ih.mul hf

theorem Subexp.from_log (hpos : ∀ᶠ n in atTop, 0 < f n)
    (h : Tendsto (fun n : ℕ => log (f n : ℝ) / n) atTop (𝓝 0)) : Subexp f := by
  intro c hc
  filter_upwards [h.eventually (gt_mem_nhds hc),hpos,eventually_ge_atTop 1] with n hn hp h1
  have hn' : log (f n:ℝ) / n < c := hn
  exact (log_le_iff_le_exp (by positivity)).mp ((div_lt_iff₀ (by positivity)).mp hn').le

variable {p q : ℕ → ℝ}
theorem ExpDecay.tendsto (h : ExpDecay p) : Tendsto p atTop (𝓝 0) := by
  obtain ⟨c,hc,hh⟩ := h
  have ht := Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun n : ℕ => -exp (-(c*n))) atTop (𝓝 0) by simpa using ht.neg)
    (show Tendsto (fun n : ℕ => exp (-(c*n))) atTop (𝓝 0) from ht)
  · filter_upwards [hh] with n hn; exact (abs_le.mp hn).1
  filter_upwards [hh] with n hn
  exact (abs_le.mp hn).2

theorem ExpDecay.times (h : ExpDecay p) (hf : Subexp f) :
    ExpDecay (fun n => (f n:ℝ)*p n) := by
  obtain ⟨c,hc,hh⟩ := h
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [hf (c/2) (by positivity),hh] with n hn hp
  rw [abs_mul,Nat.abs_cast,show -(c/2*n) = c/2*n + -(c*n) by ring,exp_add]
  exact mul_le_mul hn hp (abs_nonneg _) (by positivity)

theorem ExpDecay.add (h : ExpDecay p) (k : ExpDecay q) : ExpDecay (fun n => p n + q n) := by
  obtain ⟨a,ha,he⟩ := h
  obtain ⟨b,hb,hf⟩ := k
  let c := min a b
  have hc : 0 < c := lt_min ha hb
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [he,hf,Subexp.constant 2 (c/2) (by positivity)] with n hn hm ht
  have h₁ := hn.trans (exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right (min_le_left a b) (Nat.cast_nonneg (α := ℝ) n))))
  have h₂ := hm.trans (exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right (min_le_right a b) (Nat.cast_nonneg (α := ℝ) n))))
  refine le_trans (abs_add_le _ _) (le_trans (add_le_add h₁ h₂) ?_)
  rw [← two_mul,show -(c/2*n) = c/2*n + -(c*n) by ring,exp_add]
  exact mul_le_mul_of_nonneg_right (by simpa using ht) (exp_pos _).le

theorem ExpDecay.mono (h : ExpDecay p) (he : ∀ᶠ n in atTop, |q n| ≤ |p n|) : ExpDecay q := by
  obtain ⟨c,hc,hh⟩ := h
  exact ⟨c,hc,(he.and hh).mono (fun _ hx => hx.1.trans hx.2)⟩

theorem exp_decay {c : ℝ} (hc : 0 < c) :
    ExpDecay (fun n => exp (-(c*n))) :=
  ⟨c,hc,Eventually.of_forall fun _ => (abs_of_pos (exp_pos _)).le⟩


theorem ExpDecay.congr (h : ExpDecay p) (he : ∀ᶠ d in atTop, p d = q d) : ExpDecay q :=
  h.mono (he.mono fun _ hn => (congrArg abs hn.symm).le)

theorem ExpDecay.many (h : ExpDecay p) (hf : Subexp f) :
    ExpDecay (fun d => p d * (f d:ℝ)) :=
  (h.times hf).congr (Eventually.of_forall fun _ => mul_comm _ _)

theorem exp_le_decay {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ n in atTop, p n ≤ -(c*n)) : ExpDecay (fun n => exp (p n)) := by
  apply (exp_decay hc).mono
  filter_upwards [h] with n hn
  rw [abs_of_pos (exp_pos _),abs_of_pos (exp_pos _)]
  exact Real.exp_le_exp.mpr hn

theorem ExpDecay.half_root (h : ExpDecay p) :
    ExpDecay (fun n => √(p n) / 2) := by
  obtain ⟨c,hc,hh⟩ := h
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [hh] with d hd
  rw [abs_of_nonneg (by positivity)]
  have he : √(p d) ≤ exp (-(c/2*d)) := by
    rw [Real.sqrt_le_iff]
    refine ⟨(exp_pos _).le,?_⟩
    rw [sq,← exp_add,show -(c/2*d)+ -(c/2*d) = -(c*d) by ring]
    exact le_trans (le_abs_self _) hd
  linarith [Real.sqrt_nonneg (p d)]

theorem shrink_eventually (h : Tendsto p atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, p n ≤ δ := (h.eventually (gt_mem_nhds hδ)).mono fun _ hn => le_of_lt hn

end Juntas
