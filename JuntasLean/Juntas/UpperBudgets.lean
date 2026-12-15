import Juntas.ReadDecay
import Juntas.DistanceWindow
import Juntas.TrialUpper

/-! Explicit query counts, and their upper exponents. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas.Decoding
variable {Q u k : ℕ} {τ δ : ℝ}

def readBudget (Q : ℕ) (τ : ℝ) (u k : ℕ) :=
  nBlocks Q τ u k * Q^threshold Q τ u k

def trialCount (δ : ℝ) (u k : ℕ) := ⌈budget u k (δ/4+slack k)⌉₊

def spanBudget (Q : ℕ) (τ δ : ℝ) (u k : ℕ) :=
  deletionBudget Q (k/2) (trialCount δ u k) (trialSize Q τ u k)

theorem trial_pos (δ : ℝ) (u k : ℕ) : 0 < trialCount δ u k :=
  Nat.ceil_pos.mpr (exp_pos _)

variable {K : ℕ → ℕ}

theorem Regime.read_price (h : Regime K) (hQ : 2 ≤ Q) (hτ : 0 < τ) :
    AtRate K τ (fun u => (readBudget Q τ u (K u):ℝ)) := by
  have ht : AtRate K 0 (fun u => (nBlocks Q τ u (K u):ℝ)) := by
    apply (h.population.mul_zero h.k_rate).le (Eventually.of_forall fun _ => by positivity)
    filter_upwards [h.large hQ hτ] with u hu
    have hb := height_bounds hu.large hu.bound
    exact_mod_cast hu.block_count.2.trans (Nat.mul_le_mul
      (hb.1.trans hb.2) (Nat.div_le_self _ _))
  have hg := (h.constant Q).zero_mul (rate_exact τ)
  simp only [readBudget,Nat.cast_mul,Nat.cast_pow]
  exact ht.zero_mul (hg.le (Eventually.of_forall fun _ => by positivity)
    (Eventually.of_forall fun u => (power_threshold hQ hτ.le _ _).2))

theorem Regime.trial_rate (h : Regime K) (hd : Critical Q δ) :
    AtRate K (δ/4) (fun u => (trialCount δ u (K u):ℝ)) := by
  have hs : Tendsto (fun u => δ/4+slack (K u)) atTop (𝓝 (δ/4)) := by
    simpa only [add_zero,Function.comp_apply] using (slack_tends.comp h.grows).const_add (δ/4)
  have h₀ := (h.constant 1).weaken (show 0 ≤ δ/4 from by linarith [hd.1])
  apply ((rate_param hs).add h₀ h).le (Eventually.of_forall fun _ => by positivity)
  exact Eventually.of_forall fun _ => (Nat.ceil_lt_add_one (exp_pos _).le).le

theorem Regime.span_price (h : Regime K) (hQ : 2 ≤ Q) (hτ : 0 < τ) (hd : Critical Q δ) :
    AtRate K (δ/4) (fun u => (spanBudget Q τ δ u (K u):ℝ)) := by
  have hs : AtRate K 0 (fun u => (trialSize Q τ u (K u):ℝ)+1) := by
    refine AtRate.add (h.population.le (Eventually.of_forall fun _ => by positivity) ?_) (h.constant 1) h
    exact (h.large hQ hτ).mono (fun _ hu => by exact_mod_cast hu.geometry.2.2.2.1)
  have hv : AtRate K 0 (fun u => (Q:ℝ)^(K u/2)) :=
    (linear_power Q (by omega)).le (Eventually.of_forall (fun _ => by positivity))
      (Eventually.of_forall fun _ => pow_le_pow_right₀
        (by exact_mod_cast (by omega : 1 ≤ Q)) (Nat.div_le_self _ _))
  simp only [spanBudget,deletionBudget,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  exact (hv.zero_mul (h.trial_rate hd)).mul_zero hs

end Juntas.Decoding
