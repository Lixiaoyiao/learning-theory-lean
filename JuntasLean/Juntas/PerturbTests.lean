import Juntas.Trajectory
import Juntas.FiniteRow

/-! Perturbing two randomized tests of the same input. No
conditional-independence assumption is needed beyond their laws. -/
noncomputable section
namespace Juntas

variable {X Y : Type} [Fintype X] [Fintype Y] {μ ν : Law X} {δ ε : ℝ}

theorem Close.means (h : Close δ μ ν) {f g : X → ℝ}
    (hf : Test f) (he : ∀ x, |f x-g x| ≤ ε) :
    |μ.mean f - ν.mean g| ≤ δ + ε :=
  (abs_sub_le _ (ν.mean f) _).trans (add_le_add (h _ hf) (ν.mean_abs_diff he))

theorem splice_two {m : ℕ} (ρ : Law (Fin m)) {σ : Law (Fin m)}
    (hρ : Close δ ρ σ) {P P' N N' : Law X} (hP : Close ε P P') (hN : Close ε N N')
    {g : (Fin m → X) → ℝ} (hg : Test g) (x : X) :
    |spliceAt ρ P N g x - spliceAt σ P' N' g x| ≤ δ + m * ε := by
  apply hρ.means (fun _ => Law.test_mean _ (fun _ => hg _))
  intro i
  have he (j : Fin m) : Close ε (rowStage P N i.val j) (rowStage P' N' i.val j) := by
    unfold rowStage
    split
    · exact hP
    exact hN
  have hh := Law.pi_close he
  rw [Fintype.card_fin] at hh
  exact hh _ (fun _ => hg _)

theorem test_toggle {a b : ℝ} (h : |a-b| ≤ ε) (P : Prop) [Decidable P] :
    |(if P then 1-a else a) - (if P then 1-b else b)| ≤ ε := by
  split
  · rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact h
  exact h

end Juntas
