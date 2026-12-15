import Juntas.TradeCut

/-! Uniform constants allow the sample exponent to oscillate between
the capped and uncapped regimes. -/
noncomputable section
open Real
namespace Juntas.Trade
variable {r : ℕ} {s : ℝ}

structure Parameters (r : ℕ) (s : ℝ) : Prop where
  large : 131072^2 ≤ r
  nontrivial : 1 ≤ s

namespace Parameters
variable (h : Parameters r s)
include h

theorem root : 131072 ≤ √(r:ℝ) :=
  (Real.le_sqrt (by norm_num) (by positivity)).mpr (by exact_mod_cast h.large)

theorem block_bounds : 3 ≤ blocks r s ∧
    min s (√(r:ℝ)) ≤ 2*(blocks r s:ℝ) ∧
    (blocks r s:ℝ) ≤ 2050 * min s (√(r:ℝ)) := by
  have hh := h.root
  have hs := h.nontrivial
  unfold blocks
  split
  · rename_i he
    rw [min_eq_left he]
    obtain ⟨ha,hb⟩ := above (show 0 ≤ 1024*(s+1) by linarith)
    have hl : 3 ≤ (oddAbove (1024*(s+1)):ℝ) := by linarith
    exact ⟨by exact_mod_cast hl,by linarith,by linarith⟩
  rename_i he
  rw [min_eq_right (le_of_not_ge he)]
  obtain ⟨ha,hb⟩ := below (show 1 ≤ √(r:ℝ) by linarith)
  have hl : 3 ≤ (oddBelow (√(r:ℝ)):ℝ) := by linarith
  exact ⟨by exact_mod_cast hl,by linarith,by linarith⟩

theorem compatible : 16*(2*blocks r s+1) ≤ r := by
  have he := h.block_bounds.2.2.trans
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
  have hr := h.root
  have hh : 16*(2*(blocks r s:ℝ)+1) ≤ r := by
    nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) r)]
  exact_mod_cast hh

theorem sparse : 1 ≤ weight r s ∧ blocks r s*(weight r s+1) ≤ r ∧
    r ≤ 2*blocks r s*weight r s ∧ 2*weight r s ≤ r :=
  sparse_weight_bounds h.block_bounds.1 (by have := h.compatible; omega)

theorem exponent :
    expense r s ≤ 4100*(weight r s:ℝ) ∧ (weight r s:ℝ) ≤ 2*expense r s := by
  have h₁ := h.block_bounds.2.1
  have h₂ := h.block_bounds.2.2
  have h₃ := h.sparse.2.2.1
  have h₄ := h.sparse.2.1
  have hm := expense_eq (by have := h.large; omega : 1 ≤ r) h.nontrivial
  have hp : 0 < min s (√(r:ℝ)) := lt_min (by linarith [h.nontrivial]) (by linarith [h.root])
  have hh : (r:ℝ) ≤ 2*(blocks r s:ℝ)*weight r s := by exact_mod_cast h₃
  have hu : (blocks r s:ℝ)*((weight r s:ℝ)+1) ≤ r := by exact_mod_cast h₄
  have h₂' := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) (weight r s))
  have h₁' := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) (weight r s))
  constructor
  · apply le_of_mul_le_mul_right _ hp
    linarith only [h₂',hh,hm]
  apply le_of_mul_le_mul_right _ hp
  linarith only [h₁',hu,hm,Nat.cast_nonneg (α := ℝ) (blocks r s)]

theorem sample_price :
    1 ≤ sampleExponent r s ∧ 1024*(sampleExponent r s+1) ≤ (blocks r s:ℝ) ∧
      (sampleExponent r s = s ∨ expense r s ≤ 4096*sampleExponent r s) := by
  have hh := h.root
  have hs := h.nontrivial
  unfold sampleExponent
  split
  · rename_i he
    have ht := (above (show 0 ≤ 1024*(s+1) by linarith)).1
    exact ⟨hs,by simpa [blocks,he] using ht.le,Or.inl rfl⟩
  rename_i he
  have hl : √(r:ℝ)-2 < (blocks r s:ℝ) := by
    rw [blocks,if_neg he]; exact (below (by linarith : 1 ≤ √(r:ℝ))).1
  have ht : r/s ≤ √(r:ℝ) := by
    rw [div_le_iff₀ (by linarith : 0 < s)]
    nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) r)]
  rw [expense,max_eq_left ht]
  exact ⟨by linarith,by linarith,.inr (by linarith)⟩

end Parameters
end Juntas.Trade
