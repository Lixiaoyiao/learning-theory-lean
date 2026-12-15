import Juntas.UniversalSum
import Juntas.Joint

/-! Uniform matrix columns and the probability of any forbidden
linear relation. No estimate assumes independence between relations. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas

theorem finite_union {A X : Type} [Fintype A] (μ : Law A) (S : Finset X)
    (P : X → A → Prop) {d : ℝ} (h : ∀ x ∈ S, μ.prob (P x) ≤ d) :
    μ.prob (fun a => ∃ x ∈ S, P x a) ≤ S.card * d := by
  have hh := μ.prob_union (fun a (x : S) => P x.val a)
  refine le_trans (μ.prob_mono ?_) (hh.trans ?_)
  · rintro a ⟨x,hx,hp⟩; exact ⟨⟨x,hx⟩,hp⟩
  refine le_trans (sum_le_sum (fun (x : S) _ => h x.val x.property)) ?_
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]

theorem conditional_bound {A : Type} [Fintype A] (μ : Law A)
    (P : A → Prop) (hp : 0 < μ.prob P) (S : A → Prop) :
    (μ.condition P hp).prob S ≤ μ.prob S / μ.prob P := by
  rw [le_div_iff₀ hp,mul_comm]
  conv_lhs => rhs; rw [Law.prob]
  rw [Law.restrict_mean]
  apply μ.mean_mono
  intro x
  by_cases hx : P x
  · simp [hx]
  by_cases hs : S x <;> simp [hx,hs]

variable {J K G : Type} [Fintype J] [DecidableEq J] [Field K]
    [AddCommGroup G] [Fintype G] [Module K G]

theorem uniform_linear (r : J → K) (h : r ≠ 0) :
    (Law.uniform (J → G)).map (fun A => applyRows A r) = Law.uniform G := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  change r i ≠ 0 at hi
  apply uniform_of_action
  intro y
  let v := (r i)⁻¹ • y
  let u : J → G := fun j => if j = i then v else 0
  refine ⟨Equiv.addRight u,fun x => ?_⟩
  change applyRows (x+u) r = applyRows x r + y
  simp [applyRows,smul_add,sum_add_distrib,u,smul_ite,v,smul_smul,hi]

theorem relation_probability (r : J → K) (h : r ≠ 0) (v : G) :
    (Law.uniform (J → G)).prob (fun A => applyRows A r = v) =
      1/(Fintype.card G:ℝ) := by
  rw [← Law.map_w,uniform_linear _ h]
  rfl

omit [Module K G] in
theorem coordinate_uniform (i : J) :
    (Law.uniform (J → G)).map (fun x => x i) = Law.uniform G := by
  apply uniform_of_action
  intro y
  exact ⟨Equiv.addRight (fun _ => y),fun x => rfl⟩

def NonzeroRows (A : J → G) := ∀ i, A i ≠ 0

omit [Module K G] in
theorem nonzero_prob :
    1 - (Fintype.card J:ℝ) * (1 / Fintype.card G) ≤
      (Law.uniform (J → G)).prob NonzeroRows := by
  apply Law.prob_compl_le
  have h (i : J) : (Law.uniform (J → G)).prob (fun x => x i = 0) =
      1 / (Fintype.card G:ℝ) := by
    rw [← Law.map_w (Law.uniform (J → G)) (fun x => x i) (0:G),coordinate_uniform]
    rfl
  refine le_trans (Law.prob_mono _ ?_) ((Law.prob_union _ (fun x i => x i = 0)).trans ?_)
  · intro A hA
    unfold NonzeroRows at hA
    push Not at hA
    exact hA
  simp only [h,sum_const,card_univ,nsmul_eq_mul,le_refl]

end Juntas
