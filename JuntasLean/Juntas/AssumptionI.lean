import Juntas.AssumptionP

/-! Joint implications of P and I in the two regimes and the
clock-dependent logarithmic choice of k. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas.Decoding
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Module F2 K]
    {c : Codec K} {k T M r U : ℕ → ℕ}
    {A : Learners M} {C : BinaryModel} {G : DecoderModel K k}
    {b γ : ℝ}

theorem scheduled_accuracy (h : Schedule r k)
    (ha : ∀ᶠ u in atTop, (A u).good (r (bitLength u)) (accuracy k u)) :
    GoodFamily k A := by
  filter_upwards [ha,h.relevant] with u hu hr
  exact PACMachine.weaken (A := A u) hu hr le_rfl

theorem no_sublinear (V : Execution C G c A T)
    (hP : P C) (hi : I_sublinear c k G) (h : Regime k)
    (hg : AtRate k 0 (fun u => (guesses (k u):ℝ)))
    (hm : ∀ᶠ u in atTop, 0 < M u ∧ M u ≤ T u)
    (ht : AtRate k 0 (fun u => (T u:ℝ))) :
    ¬ GoodFamily k A := by
  intro ha
  obtain ⟨B,hb,hr⟩ := search_bound V h (hm.mono (fun _ hu => hu.2)) ht hg
  exact hi _ _ hb hr (from_p V hP h ha hm ht)

theorem logarithmic_hardness {G : DecoderModel K (fractional b)}
    (V : Execution C G c A T)
    (hP : P C) (hi : I c (fractional b) G γ)
    (hc : 0 < b) (hb : b < 1/1024) (hγ : 256*b < γ)
    (hu : Fast (targetScale logarithmic) U) (p : ℕ)
    (ht : ∀ᶠ u in atTop, T u ≤ U (bitLength u)*(2^(juntaSize (fractional b u)+4))^p)
    (hm : ∀ᶠ u in atTop, 0 < M u ∧ M u ≤ T u) :
    ¬ (∀ᶠ u in atTop, (A u).good (logarithmic (bitLength u)) (accuracy (fractional b) u)) := by
  intro hA
  have h := log_schedule hc hb
  have hh := h.learn hu p ht
  obtain ⟨B,hb',hr⟩ := search_bound V h.toRegime (hm.mono (fun _ hx => hx.2)) hh
    (guesses_linear (Eventually.of_forall (fractional_bound hc)))
  refine hi _ B hb' ?_ (from_p V hP h.toRegime (scheduled_accuracy h hA) hm hh)
  filter_upwards [hr (γ-256*b) (sub_pos.mpr hγ)] with u hu'
  rwa [show 256*b+(γ-256*b) = γ by ring,abs_of_nonneg (Nat.cast_nonneg _)] at hu'

theorem iterated_hardness {G : DecoderModel K slowWeight}
    (V : Execution C G c A T) (hP : P C) (hi : I_sublinear c slowWeight G)
    (hu : Fast (targetScale iterated) U) (p : ℕ)
    (ht : ∀ᶠ u in atTop, T u ≤ U (bitLength u)*(2^(juntaSize (slowWeight u)+4))^p)
    (hm : ∀ᶠ u in atTop, 0 < M u ∧ M u ≤ T u) :
    ¬ (∀ᶠ u in atTop, (A u).good (iterated (bitLength u)) (accuracy slowWeight u)) := by
  intro hA
  exact no_sublinear V hP hi iterated_schedule.toRegime (guesses_sublinear slow_sublinear) hm
    (iterated_schedule.learn hu p ht) (scheduled_accuracy iterated_schedule hA)

theorem clock_hardness {G : DecoderModel K (clockWeight T)}
    (V : Execution C G c A (T ∘ bitLength))
    (hP : P C) (hi : I_sublinear c (clockWeight T) G)
    (ht : Fast (targetScale logarithmic) T)
    (hm : ∀ᶠ u in atTop, 0 < M u ∧ M u ≤ T (bitLength u)) :
    ¬ (∀ᶠ u in atTop, (A u).good (logarithmic (bitLength u)) (1/(16*bitLength u:ℝ))) := by
  intro hA
  obtain ⟨h,hr,hg,hu⟩ := clock_regime ht
  apply no_sublinear V hP hi h hg hm hu
  filter_upwards [hA,hr] with u ha hh
  rw [exact_input_precision] at ha
  exact PACMachine.weaken (A := A u) ha hh (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num)
    (Nat.add_le_add_right hh 4)))

end Juntas.Decoding
