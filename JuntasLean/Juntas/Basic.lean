import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! Uniform finite probability and Boolean juntas. -/
noncomputable section
open Finset
namespace Juntas

abbrev Cube (ι : Type) := ι → Bool

variable {ι : Type}
def Depends (f : Cube ι → Bool) (S : Finset ι) : Prop :=
  ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y

def IsJunta (f : Cube ι → Bool) (r : ℕ) : Prop :=
  ∃ S, S.card ≤ r ∧ Depends f S

def Relevant (f : Cube ι → Bool) (i : ι) : Prop :=
  ∃ x y, (∀ j, j ≠ i → x j = y j) ∧ f x ≠ f y

theorem Depends.mem_of_relevant {f : Cube ι → Bool} {S : Finset ι}
    (h : Depends f S) {i : ι} (hr : Relevant f i) : i ∈ S := by
  obtain ⟨x,y,hxy,hh⟩ := hr
  by_contra hi
  exact hh (h x y fun j hj => hxy j fun he => hi (he ▸ hj))

variable {α β : Type}

def avg [Fintype α] (g : α → ℝ) : ℝ :=
  (∑ x, g x) / Fintype.card α

def mass [Fintype α] (P : α → Prop) : ℝ := by
  classical
  exact avg fun x => if P x then 1 else 0

theorem avg_const [Fintype α] [Nonempty α] (c : ℝ) :
    avg (fun _ : α => c) = c := by
  have ha : (Fintype.card α : ℝ) ≠ 0 := by positivity
  simp [avg, mul_comm, ha]

theorem avg_add [Fintype α] (f g : α → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  simp only [avg, sum_add_distrib, add_div]

theorem avg_mul [Fintype α] (c : ℝ) (f : α → ℝ) :
    avg (fun x => c * f x) = c * avg f := by
  simp only [avg, ← mul_sum, mul_div_assoc]

theorem avg_mono [Fintype α] {f g : α → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

theorem avg_sum [Fintype α] (s : Finset β) (g : α → β → ℝ) :
    avg (fun x => ∑ i ∈ s, g x i) = ∑ i ∈ s, avg (fun x => g x i) := by
  unfold avg
  rw [sum_comm, sum_div]

end Juntas
