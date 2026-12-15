import Juntas.Condition
import Juntas.Batch

/-! Restricting a signed endpoint gap to a high-probability event.
The exceptional mass is charged once, before dividing by the length. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas
variable {X : Type} [Fintype X]

theorem Law.average_abs_le (μ : Law X) (f : X → ℝ) {c : ℝ} (h : ∀ x, |f x| ≤ c) :
    |μ.mean f| ≤ c := (μ.abs_mean _).trans (μ.mean_le h)

theorem mean_bound_abs [Nonempty X] {f : X → ℝ} {c : ℝ} (h : ∀ x, |f x| ≤ c) :
    |avg f| ≤ c := by
  rw [← Law.mean_uniform]
  exact Law.average_abs_le _ _ h

theorem Law.drop_bad (μ : Law X) (P : X → Prop) (g : X → ℝ)
    (h : ∀ x, |g x| ≤ 1) :
    |μ.mean g - μ.mean (fun x => if P x then g x else 0)| ≤ μ.prob (fun x => ¬P x) := by
  rw [← Law.mean_sub]
  refine le_trans (μ.abs_mean _) (μ.mean_mono ?_)
  intro x
  by_cases hx : P x <;> simp [hx,h x]

theorem avg_drop_bad [Nonempty X] (P : X → Prop) (g : X → ℝ)
    (h : ∀ x, |g x| ≤ 1) :
    |avg g - avg (fun x => if P x then g x else 0)| ≤ (Law.uniform X).prob (fun x => ¬P x) := by
  rw [← Law.mean_uniform,← Law.mean_uniform]
  exact Law.drop_bad _ _ _ h

theorem law_difference_le (μ ν : Law X) {g : X → ℝ} (h : Test g) :
    |μ.mean g - ν.mean g| ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := μ.test_mean h
  obtain ⟨h₃,h₄⟩ := ν.test_mean h
  rw [abs_le]
  constructor <;> linarith

end Juntas
