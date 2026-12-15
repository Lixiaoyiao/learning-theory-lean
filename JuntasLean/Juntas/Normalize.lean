import Juntas.Statistics

/-! Stability of normalizing nonnegative finite weights. A pointwise
error ε costs at most card(X) ε when one raw atom has mass one. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Numeric
variable {X : Type} [Fintype X] {a b : X → ℝ}

structure Weights (a : X → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ a x
  unit : ∃ x, a x = 1

namespace Weights

theorem total (h : Weights a) : 1 ≤ ∑ x, a x := by
  obtain ⟨x,hx⟩ := h.unit
  exact hx.symm.le.trans (single_le_sum (fun i _ => h.nonneg i) (mem_univ x))

theorem positive (h : Weights a) : 0 < ∑ x, a x := zero_lt_one.trans_le h.total

def normalize (h : Weights a) : Law X where
  w x := a x / ∑ i, a i
  nonneg x := div_nonneg (h.nonneg x) h.positive.le
  total := by rw [← sum_div,div_self h.positive.ne']

theorem mean_sum (h : Weights a) (g : X → ℝ) :
    (∑ x, a x) * h.normalize.mean g = ∑ x, a x * g x := by
  rw [Law.mean,mul_sum]
  exact sum_congr rfl (fun i _ => by
    change _ * (a i / _ * _) = _
    rw [← mul_assoc,mul_div_cancel₀ _ h.positive.ne'])

theorem stable (h : Weights a) (k : Weights b) {ε : ℝ} (he : ∀ x, |a x-b x| ≤ ε) :
    Close (Fintype.card X*ε) h.normalize k.normalize := by
  intro g hg
  let p := k.normalize.mean g
  have hp : 0 ≤ p ∧ p ≤ 1 := k.normalize.test_mean hg
  have hh : (∑ x, a x)*(h.normalize.mean g - p) =
      ∑ x, (a x - b x)*(g x - p) := by
    have hs : (∑ x, b x) * p = ∑ x, b x * g x := k.mean_sum g
    rw [mul_sub,h.mean_sum]
    simp only [sub_mul,mul_sub,sum_sub_distrib,← sum_mul,hs]
    ring
  have hu : |(∑ x, a x)*(h.normalize.mean g - p)| ≤ Fintype.card X*ε := by
    rw [hh]
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    refine le_trans (b := ∑ _ : X, ε) (sum_le_sum ?_) (by simp)
    intro x _
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by
      rw [abs_le]; constructor <;> linarith [(hg x).1,(hg x).2])).trans (he x)
  rw [abs_mul,abs_of_pos h.positive] at hu
  exact le_trans (le_mul_of_one_le_left (abs_nonneg _) h.total) hu

end Weights
end Juntas.Numeric
