import Juntas.HitExponent
import Juntas.QueryPrice

/-! Simultaneous risk of all trial sets, including recovery of the
entire matrix when the decoder can inspect B. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas.Decoding
variable {Q u k : ℕ} {τ δ : ℝ}

def spanError (Q : ℕ) (δ : ℝ) (u k : ℕ) := risk27 Q δ k +
  (k*exp (-(k:ℝ)) + (trialCount δ u k * (Q:ℝ)^k)*budget u k (-4))

theorem SizeOK.span_small (h : SizeOK Q τ u k) (hw : Window δ k) (hm : 8 ≤ width k) :
    risk27 Q δ k + deletionRisk Q (height u k) (population u) k
      (trialSize Q τ u k) (weightAt δ k) (trialCount δ u k) ≤ spanError Q δ u k := by
  unfold spanError deletionRisk columnFailure
  refine add_le_add le_rfl (add_le_add (h.cover_small hw hm) ?_)
  rw [h.column_ratio,← mul_assoc]
  have he := (inv_power h.field (show 0 ≤ max τ 4 by positivity) u k).trans
    (budget_mono u k (neg_le_neg (le_max_right _ _)))
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem span_error_tends {K : ℕ → ℕ} (h : Regime K) (hQ : 2 ≤ Q) (hd : Critical Q δ) :
    Tendsto (fun u => spanError Q δ u (K u)) atTop (𝓝 0) := by
  have hc := ((h.trial_rate hd).mul_zero (linear_power Q (by omega))).squeeze h (rate_exact (-4))
    (by linarith [hd.2.1])
  have hm := (((exp_decay (by norm_num : (0:ℝ)<1)).times Subexp.index).tendsto).comp h.grows
  simpa only [Function.comp_apply,spanError,one_mul,zero_add] using
    ((risk27_tends hQ hd).comp h.grows).add (hm.add hc)

end Juntas.Decoding
