import Juntas.PrecisePAC
import Juntas.ClockWeight

/-! Corollary 25 as a quantitative reduction. No computational
intractability is introduced as an axiom. The decoder and LPN
alternative use the very same learner that is quantified here. -/
noncomputable section
open Real Filter
open scoped Topology
namespace Juntas.Decoding

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Module F2 K] (c : Codec K)
    {r k M T A : ℕ → ℕ} {a γ b : ℝ} {ε : ℕ → ℝ}

structure RegimeTransfer (k r T M : ℕ → ℕ) (ε : ℕ → ℝ) (a : ℝ) : Prop where
  legal : Regime k
  price : ∀ᶠ u in atTop, 40*M u ≤ challengeCap u
  branch : ∀ p : ℕ, ∀ᶠ u in atTop, branchData u (k u) (T u) (M u)^p ≤ challengeCap u
  overall : ∀ p : ℕ, AtRate k a (fun u => (fullCost u (k u) (T u) (M u) p:ℝ))
  actual : ∀ᶠ u in atTop, ReductionAt c u (k u) (M u) (r (bitLength u)) (ε u)

theorem regime_transfer (h : Regime k)
    (hr : ∀ᶠ u in atTop, juntaSize (k u) ≤ r (bitLength u))
    (he : ∀ᶠ u in atTop, ε u ≤ 1/2^(juntaSize (k u)+4))
    (hm : ∀ᶠ u in atTop, 0 < M u ∧ M u ≤ T u)
    (ht : AtRate k 0 (fun u => (T u:ℝ)))
    (hg : AtRate k a (fun u => (guesses (k u):ℝ))) :
    RegimeTransfer c k r T M ε a := by
  obtain ⟨hM,hp,hb⟩ := learner_envelope h (hm.mono fun _ h => h.2) ht
  refine ⟨h,hp,hb,decoder_time h hg ht hM,?_⟩
  filter_upwards [h.grows.eventually (eventually_ge_atTop 32),h.fits,
    eventually_ge_atTop 512,hr,he,hm] with u hk hu h₁ h₂ h₃ h₄
  exact reduce_at c h₁ hk hu h₄.1 h₂ h₃

def accuracy (k : ℕ → ℕ) (u : ℕ) := 1/(2:ℝ)^(juntaSize (k u)+4)

theorem fixed_schedule (h : Schedule r k) (ha : Fast (targetScale r) A) (p : ℕ)
    (ht : ∀ᶠ u in atTop, T u ≤ A (bitLength u) * (2^(juntaSize (k u)+4))^p)
    (hm : ∀ᶠ u in atTop, 0 < M u ∧ M u ≤ T u)
    (hg : AtRate k a (fun u => (guesses (k u):ℝ))) :
    RegimeTransfer c k r T M (accuracy k) a :=
  regime_transfer c h.toRegime h.relevant (Eventually.of_forall (fun _ => le_rfl))
    hm (h.learn ha p ht) hg

theorem logarithmic_25 (hc : 0 < b) (hu : b < 1/1024) (hγ : 256*b < γ)
    (ha : Fast (targetScale logarithmic) A) (p : ℕ)
    (ht : ∀ᶠ u in atTop, T u ≤ A (bitLength u)*(2^(juntaSize (fractional b u)+4))^p)
    (hm : ∀ᶠ u in atTop, 0 < M u ∧ M u ≤ T u) :
    RegimeTransfer c (fractional b) logarithmic T M (accuracy (fractional b)) (256*b) ∧
    ∀ p : ℕ, ∀ᶠ u in atTop, (fullCost u (fractional b u) (T u) (M u) p:ℝ) ≤
      budget u (fractional b u) γ := by
  have h := fixed_schedule c (log_schedule hc hu) ha p ht hm
    (guesses_linear (Eventually.of_forall (fractional_bound hc)))
  refine ⟨h,fun p => ?_⟩
  filter_upwards [h.overall p (γ-256*b) (sub_pos.mpr hγ)] with u hu
  rwa [show 256*b+(γ-256*b) = γ by ring,abs_of_nonneg (Nat.cast_nonneg _)] at hu

theorem iterated_25 (ha : Fast (targetScale iterated) A) (p : ℕ)
    (ht : ∀ᶠ u in atTop, T u ≤ A (bitLength u)*(2^(juntaSize (slowWeight u)+4))^p)
    (hm : ∀ᶠ u in atTop, 0 < M u ∧ M u ≤ T u) :
    RegimeTransfer c slowWeight iterated T M (accuracy slowWeight) 0 :=
  fixed_schedule c iterated_schedule ha p ht hm (guesses_sublinear slow_sublinear)

theorem clock_25 (ht : Fast (targetScale logarithmic) T)
    (hm : ∀ᶠ u in atTop, 0 < M u ∧ M u ≤ T (bitLength u)) :
    RegimeTransfer c (clockWeight T) logarithmic (T ∘ bitLength) M
      (fun u => 1/(16*bitLength u:ℝ)) 0 := by
  obtain ⟨h,hr,hg,ht'⟩ := clock_regime ht
  refine regime_transfer c h hr ?_ hm ht' hg
  filter_upwards [hr] with u hu
  rw [exact_input_precision]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num)
    (Nat.add_le_add_right hu 4))

end Juntas.Decoding
