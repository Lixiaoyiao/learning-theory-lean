import Juntas.Channel
import Juntas.Condition

/-! Column control for a center-dependent family of error permutations.
Every fixed error contributes at most once to a given column. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
  [Zero X] [AddCommGroup Y]

def transition (K : Y → Law X) (F : X → Y) (a : Y) :=
  (K a).map fun x => a + F x

theorem transition_close [DecidableEq X] (K : Y → Law X) {F : X → Y} (hF : F 0 = 0)
    {b : ℝ} (hz : ∀ y, 1-b ≤ (K y).w 0)
    (v : X → ℝ) (hv : v 0 = 1) (hd : ∀ y x, (K y).w x ≤ v x)
    (ht : b + ((∑ x, v x)-1) < 1/2) :
    CloseColumns fun a => (transition K F a).w := by
  intro y
  let D (x : X) := if x = 0 then 0 else v x
  have hD (x : X) : 0 ≤ D x := by
    unfold D
    split
    · exact le_rfl
    exact ((K y).nonneg x).trans (hd y x)
  let e (a : Y) (x : X) := if a + F x = y then D x else 0
  have hn (a x) : 0 ≤ e a x := by unfold e; split; exact hD _; exact le_rfl
  have hsum (a) : |(transition K F a).w y - (if a = y then 1 else 0)| ≤
      (if a = y then b else 0) + ∑ x, e a x := by
    by_cases h : a = y
    · subst a
      rw [if_pos rfl,if_pos rfl,abs_of_nonpos
        (sub_nonpos.mpr ((transition K F y).w_le_one _))]
      have he : (K y).w 0 ≤ (transition K F y).w y := by
        rw [transition,Law.map_w,← (K y).prob_point]
        apply Law.prob_mono
        intro x hx
        rw [hx,hF,add_zero]
      linarith [hz y,sum_nonneg (s := univ) fun x _ => hn y x]
    rw [if_neg h,if_neg h,sub_zero,zero_add,abs_of_nonneg ((transition K F a).nonneg y),
      transition,Law.map_w,Law.prob,Law.mean]
    apply sum_le_sum
    intro x _
    by_cases hy : a + F x = y
    · have hne : x ≠ 0 := by rintro rfl; simp [hF,h] at hy
      simpa [e,D,hy,hne] using hd a x
    simp [e,hy]
  refine lt_of_le_of_lt (sum_le_sum (fun a _ => hsum a)) ?_
  have he : ∑ a, ∑ x, e a x = (∑ x, v x) - 1 := by
    rw [sum_comm]
    have hf (x) : ∑ a, e a x = D x := by
      unfold e
      simp [← eq_sub_iff_add_eq]
    simp_rw [hf]
    have he' (x) : D x = v x - if x = 0 then 1 else 0 := by
      by_cases hx : x = 0 <;> simp [hx,D,hv]
    simp [he',sum_sub_distrib]
  rw [sum_add_distrib,he]
  simp only [sum_ite_eq',mem_univ,if_true]
  exact ht

end Juntas
