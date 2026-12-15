import Juntas.CriticalDistance
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Real.Archimedean

/-! The shrinking k^(-1/4) window in the distance lemma. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas.Decoding

def slack (k : ℕ) := (k:ℝ) ^ (-(1/4:ℝ))
def width (k : ℕ) := (k:ℝ) ^ (3/4:ℝ)
def minimum (δ : ℝ) (k : ℕ) := ⌊k*(δ-slack k)⌋₊+1
def weightAt (δ : ℝ) (k : ℕ) := ⌊k*(δ+slack k)⌋₊

theorem slack_tends : Tendsto slack atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop

theorem width_tends : Tendsto width atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/4)).comp tendsto_natCast_atTop_atTop

theorem scale_width {k : ℕ} (hk : 0 < k) : (k:ℝ)*slack k = width k := by
  unfold slack width
  rw [show (3/4:ℝ) = 1 + -(1/4:ℝ) by norm_num,Real.rpow_add (by positivity),Real.rpow_one]

structure Window (δ : ℝ) (k : ℕ) : Prop where
  large : 32 ≤ k
  left : 0 ≤ δ-slack k
  right : δ+slack k < 1/2
  many : 2 ≤ width k

variable {δ : ℝ} {k q : ℕ}

theorem Critical.window (hd : Critical q δ) : ∀ᶠ k in atTop, Window δ k := by
  filter_upwards [eventually_ge_atTop 32,slack_tends.eventually (gt_mem_nhds hd.1),
    slack_tends.eventually (gt_mem_nhds (sub_pos.mpr hd.2.1)),
    width_tends.eventually (eventually_ge_atTop 2)] with k hk h₁ h₂ h₃
  exact ⟨hk,sub_nonneg.mpr (le_of_lt h₁),by linarith [show slack k < 1/2-δ from h₂],h₃⟩

theorem Window.pos (h : Window δ k) : 0 < k := by have := h.large; omega

theorem minimum_lower (δ : ℝ) (k : ℕ) :
    k*(δ-slack k) < (minimum δ k:ℝ) := by
  simpa only [minimum,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (k*(δ-slack k))

theorem minimum_upper {j : ℕ} (h : Window δ k) (hj : j < minimum δ k) :
    (j:ℝ) ≤ k*(δ-slack k) := by
  have he : j ≤ ⌊k*(δ-slack k)⌋₊ := Nat.lt_succ_iff.mp hj
  exact le_trans (by exact_mod_cast he)
    (Nat.floor_le (mul_nonneg (by positivity) h.left))

theorem Window.fits (h : Window δ k) : minimum δ k ≤ k := by
  have hs : 0 < slack k := by have := h.pos; unfold slack; positivity
  by_contra! he
  have := minimum_upper h he
  linarith [mul_lt_mul_of_pos_left (by linarith [h.right] : δ-slack k < 1)
    (by exact_mod_cast h.pos : 0 < (k:ℝ))]

theorem Window.weight_le (h : Window δ k) :
    (weightAt δ k:ℝ) ≤ k*(δ+slack k) := by
  have hs : 0 < slack k := by have := h.pos; unfold slack; positivity
  exact Nat.floor_le (mul_nonneg (by positivity) (by linarith [h.left]))

theorem Window.weight_sandwich (h : Window δ k) :
    δ+slack k/2 ≤ (weightAt δ k:ℝ)/k ∧ (weightAt δ k:ℝ)/k < 1/2 := by
  have hp : (0:ℝ) < k := by exact_mod_cast h.pos
  rw [le_div_iff₀ hp,div_lt_iff₀ hp]
  have hh : k*(δ+slack k) < (weightAt δ k:ℝ)+1 := Nat.lt_floor_add_one _
  constructor
  · linarith [scale_width h.pos,h.many]
  exact h.weight_le.trans_lt (by linarith [mul_lt_mul_of_pos_left h.right hp])

theorem Window.weight_range (h : Window δ k) :
    0 < weightAt δ k ∧ weightAt δ k < k := by
  have hp : (0:ℝ) < k := by exact_mod_cast h.pos
  have hs : 0 < slack k := by unfold slack; positivity
  obtain ⟨h₁,h₂⟩ := h.weight_sandwich
  have hh := mul_pos (show 0 < δ+slack k/2 by linarith [h.left]) hp
  rw [le_div_iff₀ hp] at h₁
  rw [div_lt_iff₀ hp] at h₂
  exact ⟨by exact_mod_cast (hh.trans_le h₁),
    by exact_mod_cast (by linarith : (weightAt δ k:ℝ) < k)⟩

end Juntas.Decoding
