import Juntas.HeightCaps
import Juntas.Threshold
import Juntas.BadFlats

/-! A concrete common range for the dimensional estimates. -/
noncomputable section
open Real Filter
open scoped Topology
namespace Juntas.Decoding

structure SizeOK (Q : ℕ) (τ : ℝ) (u k : ℕ) : Prop where
  field : 2 ≤ Q
  positive : 0 < τ
  large : 4 ≤ u
  high : 32 ≤ k
  bound : k ≤ 8*u
  coeff : 64*max τ 4+log Q ≤ u

variable {Q u k : ℕ} {τ : ℝ}

theorem Regime.large {k : ℕ → ℕ} (h : Regime k) (hQ : 2 ≤ Q) (hτ : 0 < τ) :
    ∀ᶠ u in atTop, SizeOK Q τ u (k u) := by
  filter_upwards [h.fits,h.grows.eventually (eventually_ge_atTop 32),
    eventually_ge_atTop 4,eventual_real (64*max τ 4+log Q)] with u h₁ h₂ h₃ h₄
  exact ⟨hQ,hτ,h₃,h₂,h₁,h₄⟩

namespace SizeOK
variable (h : SizeOK Q τ u k)
include h

theorem threshold_cubic {σ : ℝ} (hl : 0 ≤ σ) (hh : σ ≤ max τ 4) :
    threshold Q σ u k * log Q ≤ (u:ℝ)^3 := by
  have he := threshold_size h.field hl (by have := h.large; omega) h.bound
  refine he.trans ?_
  rw [show (u:ℝ)^3 = u*(u:ℝ)^2 by ring]
  exact mul_le_mul_of_nonneg_right (by linarith [h.coeff]) (sq_nonneg _)

theorem threshold_max :
    4*threshold Q (max τ 4) u k ≤ dimension u := by
  have hs := h.threshold_cubic (by positivity) le_rfl
  have hl := mul_le_mul_of_nonneg_left (log_field h.field)
    (show (0:ℝ) ≤ threshold Q (max τ 4) u k by positivity)
  have he : 4*threshold Q (max τ 4) u k ≤ 4096*u^3 := by
    have hh : 4*(threshold Q (max τ 4) u k:ℝ) ≤ 4096*(u:ℝ)^3 := by
      linarith [show 0 ≤ (u:ℝ)^3 by positivity]
    exact_mod_cast hh
  exact he.trans (dimension_cubic h.large)

theorem geometry :
    0 < threshold Q τ u k ∧
    threshold Q τ u k ≤ height u k*(k/2) ∧
    trialSize Q τ u k + threshold Q τ u k ≤ height u k ∧
    trialSize Q τ u k ≤ population u ∧
    2*k + dimension u ≤ 2*trialSize Q τ u k := by
  have hg := threshold_mono h.field (le_max_left τ 4) u k
  have hd := h.threshold_max
  have hc := dimension_covers h.large h.bound
  have hn := (height_bounds h.large h.bound).1.trans (height_bounds h.large h.bound).2
  have hk := h.high
  have hu := h.large
  have ht := Nat.le_mul_of_pos_right (height u k) (by omega : 0 < k/2)
  refine ⟨threshold_pos h.field h.positive (by omega) (by omega),?_⟩
  unfold trialSize height at *
  omega

theorem risk_small :
    flatRisk Q (height u k*(k/2)) (threshold Q τ u k) (momentOrder u k) ≤ exp (-(u:ℝ)) := by
  let D := height u k
  let g := threshold Q τ u k
  have hu := h.large
  have hk := h.bound
  have hD : 1 ≤ D := height_pos u k
  have h₀ : (0:ℝ) < Q := by exact_mod_cast (show 0 < Q from (by have := h.field; omega))
  have h₁ : (D*(k/2)+1:ℕ) ≤ 9*D*u := by
    have he := Nat.mul_le_mul_left D (show k/2 + 1 ≤ 9*u by omega)
    rw [Nat.mul_add,Nat.mul_one,← mul_assoc,mul_comm D 9] at he
    omega
  have he : (g:ℝ)*log Q * (D*((k/2:ℕ):ℝ)+1) ≤ (u:ℝ)^3*(9*D*u) := by
    apply mul_le_mul (h.threshold_cubic h.positive.le (le_max_left _ _))
      (by exact_mod_cast h₁) (by positivity) (by positivity)
  have hl := mul_le_mul_of_nonneg_left natural_log_two
    (by positivity : 0 ≤ (D:ℝ)*(8*(u:ℝ))^4)
  have hm : (u:ℝ) ≤ D*(u:ℝ)^4 := by
    exact_mod_cast (Nat.le_self_pow (by decide : 4 ≠ 0) u).trans
      (Nat.le_mul_of_pos_left _ (by omega : 0 < D))
  unfold flatRisk momentOrder
  rw [← log_le_iff_le_exp (by positivity),log_div (by positivity) (by positivity),
    log_pow,log_pow]
  push_cast
  unfold D g at *
  linarith only [he,hl,hm,Nat.cast_nonneg (α := ℝ) u]

end SizeOK
end Juntas.Decoding
