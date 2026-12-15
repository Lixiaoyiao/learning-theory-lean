import Juntas.Channel
import Mathlib.Algebra.Module.Pi
import Juntas.Coordinate

/-! Independent uniform columns: translations prove universality for
arbitrary abelian groups, including rings with zero divisors. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas
variable {A G J : Type} [Fintype A] [Nonempty A] [AddCommGroup G] [Fintype G]
  [Fintype J] [DecidableEq J]

theorem uniform_of_action (f : A → G)
    (h : ∀ y, ∃ e : Equiv.Perm A, ∀ a, f (e a) = f a + y) :
    (Law.uniform A).map f = Law.uniform G := by
  apply Law.ext_mean
  intro g
  rw [Law.mean_map,Law.mean_uniform,Law.mean_uniform]
  have he (y : G) : avg (fun a => g (f a + y)) = avg (fun a => g (f a)) := by
    obtain ⟨e,he⟩ := h y
    exact avg_equiv e _ _ fun x => by rw [he x]
  have hh : avg (fun y => avg fun a => g (f a+y)) = avg (fun a => g (f a)) := by
    simp_rw [he]; rw [avg_const]
  rw [← hh,avg_comm]
  refine Eq.trans ?_ (avg_const (α := A) _)
  apply congrArg avg
  funext a
  exact avg_equiv (Equiv.addLeft (f a)) _ _ fun _ => rfl

theorem uniform_collision (f g : A → G)
    (h : (Law.uniform A).map (fun a => f a - g a) = Law.uniform G) :
    (Law.uniform A).prob (fun a => f a = g a) = 1 / (Fintype.card G : ℝ) := by
  have he := congrArg (fun p : Law G => p.w 0) h
  dsimp only at he
  rw [Law.map_w] at he
  simpa only [sub_eq_zero] using he

omit [Fintype G] [Fintype J] in
theorem sum_spike (S : Finset J) (i : J) (x : J → G) (y : G) :
    ∑ j ∈ S, (x + (fun k => if k = i then y else 0)) j =
      (∑ j ∈ S, x j) + (if i ∈ S then y else 0) := by
  simp [sum_add_distrib]

theorem subset_collision {S T : Finset J} (hne : S ≠ T) :
    (Law.uniform (J → G)).prob (fun A => ∑ j ∈ S, A j = ∑ j ∈ T, A j) =
      1 / (Fintype.card G : ℝ) := by
  apply uniform_collision
  apply uniform_of_action
  intro y
  have he : ¬(∀ i, i ∈ S ↔ i ∈ T) := fun h => hne (Finset.ext h)
  obtain ⟨i,hi⟩ := not_forall.mp he
  by_cases hs : i ∈ S
  · have ht : i ∉ T := fun hh => hi (iff_of_true hs hh)
    refine ⟨Equiv.addRight (fun k => if k = i then y else 0),fun a => ?_⟩
    change (∑ j ∈ S, (a + (fun k => if k = i then y else 0)) j) -
      (∑ j ∈ T, (a + (fun k => if k = i then y else 0)) j) = _
    rw [sum_spike,sum_spike,if_pos hs,if_neg ht]
    abel
  have ht : i ∈ T := by_contradiction (fun hh => hi (iff_of_false hs hh))
  refine ⟨Equiv.addRight (fun k => if k = i then -y else 0),fun a => ?_⟩
  change (∑ j ∈ S, (a + (fun k => if k = i then -y else 0)) j) -
    (∑ j ∈ T, (a + (fun k => if k = i then -y else 0)) j) = _
  rw [sum_spike,sum_spike,if_neg hs,if_pos ht]
  abel

variable {R : Type} [CommRing R] [Fintype R] [Module R G]

def applyRows (A : J → G) (r : J → R) := ∑ j, r j • A j

omit [Fintype R] in
theorem linear_collision {r s : J → R} {i : J} (hi : IsUnit (r i - s i)) :
    (Law.uniform (J → G)).prob (fun A => applyRows A r = applyRows A s) =
      1 / (Fintype.card G : ℝ) := by
  apply uniform_collision
  apply uniform_of_action
  intro y
  obtain ⟨c,hc⟩ := hi
  let v := (↑(c⁻¹):R) • y
  let u : J → G := fun j => if j = i then v else 0
  have hu (x : J → G) (t : J → R) : applyRows (x+u) t = applyRows x t + t i • v := by
    simp [applyRows,Pi.add_apply,smul_add,sum_add_distrib,u,smul_ite]
  have hv : (r i - s i) • v = y := by
    rw [← hc,show v = (↑(c⁻¹):R) • y from rfl,← mul_smul,Units.mul_inv,one_smul]
  refine ⟨Equiv.addRight u,fun x => ?_⟩
  change applyRows (x+u) r - applyRows (x+u) s = _
  rw [hu,hu,add_sub_add_comm,← sub_smul,hv]

end Juntas
