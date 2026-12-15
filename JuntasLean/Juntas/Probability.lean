import Juntas.Basic

/-! Exact finite probability. All averaging is with respect to counting
measure divided by the cardinality. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas

variable {α β ι : Type}

theorem avg_equiv [Fintype α] [Fintype β] (e : α ≃ β) (f : α → ℝ) (g : β → ℝ)
    (h : ∀ x, f x = g (e x)) : avg f = avg g := by
  unfold avg
  rw [Fintype.sum_equiv e f g h,Fintype.card_congr e]

theorem avg_prod [Fintype α] [Fintype β] (f : α × β → ℝ) :
    avg f = avg fun x => avg (fun y => f (x,y)) := by
  simp only [avg,Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    ← sum_div,div_div, mul_comm (Fintype.card β : ℝ)]

theorem avg_pi [Fintype ι] [DecidableEq ι] [Fintype α] (f : ι → α → ℝ) :
    avg (fun x : ι → α => ∏ i, f i (x i)) = ∏ i, avg (f i) := by
  simp only [avg,Fintype.card_fun,Nat.cast_pow,← Fintype.prod_sum,
    prod_div_distrib,prod_const,card_univ]

theorem avg_comm [Fintype α] [Fintype β] (f : α → β → ℝ) :
    avg (fun x => avg (f x)) = avg (fun y => avg (fun x => f x y)) := by
  simp only [avg, ← sum_div, div_div]
  rw [sum_comm,mul_comm]

theorem avg_sub [Fintype α] (f g : α → ℝ) :
    avg (fun x => f x - g x) = avg f - avg g := by
  simp only [avg, sum_sub_distrib,sub_div]

theorem avg_mul_right [Fintype α] (f : α → ℝ) (c : ℝ) :
    avg (fun x => f x * c) = avg f * c := by
  simp only [avg, ← sum_mul, div_mul_eq_mul_div]

theorem mass_mono [Fintype α] {P Q : α → Prop} (h : ∀ x, P x → Q x) :
    mass P ≤ mass Q := by
  apply avg_mono
  intro x
  by_cases hp : P x
  · simp [hp,h x hp]
  · simp [hp]; split <;> norm_num

theorem mass_nonneg [Fintype α] (P : α → Prop) : 0 ≤ mass P := by
  unfold mass avg
  refine div_nonneg (sum_nonneg fun x _ => ?_) (by positivity)
  split <;> norm_num

theorem mass_not [Fintype α] [Nonempty α] (P : α → Prop) :
    mass (fun x => ¬ P x) = 1 - mass P := by
  unfold mass
  rw [← avg_const (α := α) 1, ← avg_sub]
  apply congrArg avg
  funext x
  by_cases h : P x <;> simp [h,avg_const]

theorem mass_eq [Fintype α] (a : α) :
    mass (fun x => x = a) = 1 / (Fintype.card α : ℝ) := by
  simp [mass,avg]

theorem mass_exists_le [Fintype α] [Fintype β] (P : α → β → Prop) :
    mass (fun x => ∃ y, P x y) ≤ ∑ y, mass (fun x => P x y) := by
  unfold mass
  rw [← avg_sum univ (fun x y => if P x y then (1 : ℝ) else 0)]
  apply avg_mono
  intro x
  split
  · rename_i h
    obtain ⟨y,hy⟩ := h
    calc
      (1 : ℝ) = (if P x y then (1:ℝ) else 0) := by simp [hy]
      _ ≤ _ := single_le_sum (f := fun z => if P x z then (1:ℝ) else 0)
        (fun z _ => by by_cases hz : P x z <;> simp [hz]) (mem_univ _)
  · exact sum_nonneg fun _ _ => by split <;> norm_num

theorem mass_all [Fintype α] (P : α → Prop) (t : ℕ) :
    mass (fun xs : Fin t → α => ∀ i, P (xs i)) = mass P ^ t := by
  have h := avg_pi (fun _ : Fin t => fun x : α => if P x then (1:ℝ) else 0)
  simp only [Fintype.prod_ite_zero,prod_const_one,prod_const,card_univ,Fintype.card_fin] at h
  unfold mass
  refine Eq.trans ?_ h
  apply congrArg avg
  funext x
  by_cases hp : ∀ i, P (x i) <;> simp [hp]

theorem mass_fst [Fintype α] [Fintype β] [Nonempty β] (P : α → Prop) :
    mass (fun x : α × β => P x.1) = mass P := by
  unfold mass
  rw [avg_prod]
  apply congrArg avg
  funext a
  by_cases h : P a <;> simp [h,avg_const]

variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem cube_card (S : Finset ι) : Fintype.card (Cube S) = 2 ^ S.card := by
  simp [Cube]

theorem mass_restrict (S : Finset ι) (P : Cube S → Prop) :
    mass (fun x : Cube ι => P (fun i : S => x i)) = mass P := by
  let e := Equiv.piEquivPiSubtypeProd (fun i : ι => i ∈ S) (fun _ => Bool)
  have h : mass (fun x : Cube ι => P (fun i : S => x i)) =
      mass (fun z : Cube S × Cube {i : ι // i ∉ S} => P z.1) := by
    apply avg_equiv e
    intro x
    rfl
  rw [h,mass_fst]

theorem cylinder_mass (S : Finset ι) (x : Cube S) :
    mass (fun y : Cube ι => (fun i : S => y i) = x) = 1 / (2:ℝ)^S.card := by
  rw [mass_restrict S (fun z => z = x),mass_eq,cube_card]
  norm_cast

end Juntas
