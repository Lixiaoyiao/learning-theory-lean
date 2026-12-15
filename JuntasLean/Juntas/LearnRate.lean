import Juntas.DecoderSchedule
import Juntas.GuessRate

/-! Time translation from a learner with a polynomial accuracy
factor, including evaluation of its returned hypothesis. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas.Decoding
variable {r k T A M : ℕ → ℕ}

def targetScale (r : ℕ → ℕ) := fun n => r n * log (n:ℝ)

theorem Schedule.scale_bound (h : Schedule r k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ u in atTop, targetScale r (bitLength u) ≤ C * scale u (k u) := by
  obtain ⟨C,hC,hc⟩ := h.comparable
  refine ⟨3*C,by positivity,?_⟩
  filter_upwards [hc,eventually_ge_atTop 1] with u hu h₁
  have hl : log (bitLength u) ≤ 3*sizeLog u := by
    rw [input_bits,Nat.cast_pow,Nat.cast_ofNat,log_pow,sizeLog_eq]
    push_cast
    have hs : (1:ℝ) ≤ u := by exact_mod_cast h₁
    linarith only [mul_le_mul_of_nonneg_right hs (log_pos (by norm_num : (1:ℝ)<2)).le,
      log_pos (by norm_num : (1:ℝ)<2)]
  have he : 0 ≤ log (bitLength u) := log_nonneg (by
    exact_mod_cast (by rw [input_bits]; exact one_le_pow₀ (by decide) : 1 ≤ bitLength u))
  unfold targetScale scale
  linarith only [mul_le_mul hu hl he (by positivity)]

theorem Schedule.learn (h : Schedule r k) (ha : Fast (targetScale r) A)
    (p : ℕ) (ht : ∀ᶠ u in atTop, T u ≤ A (bitLength u) * (2^(juntaSize (k u)+4))^p) :
    AtRate k 0 (fun u => (T u:ℝ)) := by
  obtain ⟨C,hC,hb⟩ := h.scale_bound
  have hh : Fast (fun u => scale u (k u)) (A ∘ bitLength) :=
    (ha.comp bits_tend).rescale hC hb
  have hp := (rate_fast h.toRegime.inverse_accuracy).pow p h.toRegime.scale_tends
  exact as_rate ((hh.mul hp).mono ht)

theorem learner_envelope (h : Regime k) (hM : ∀ᶠ u in atTop, M u ≤ T u)
    (ht : AtRate k 0 (fun u => (T u:ℝ))) :
    AtRate k 0 (fun u => (M u:ℝ)) ∧ (∀ᶠ u in atTop, 40*M u ≤ challengeCap u) ∧
    ∀ p : ℕ, ∀ᶠ u in atTop, branchData u (k u) (T u) (M u)^p ≤ challengeCap u := by
  have hm := as_rate ((rate_fast ht).mono hM)
  exact ⟨hm,price_cap h hm,fun p => rate_cap h (h.branch_rate ht hm p)⟩

theorem exact_input_precision (u : ℕ) :
    1/(16*bitLength u:ℝ) = 1/(2:ℝ)^(logarithmic (bitLength u)+4) := by
  rw [logarithmic,input_log,pow_add _ (8*u+10) 4,input_bits,Nat.cast_pow,Nat.cast_ofNat]
  ring

end Juntas.Decoding
