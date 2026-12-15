import Juntas.FixedMoment
import Juntas.Adaptive

/-! Finite lower bound, with arbitrary public-information dependent
decision trees and arbitrary private coins. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding
variable {N K L D Ω : Type} [Fintype Ω]
    [Field K] [Fintype K] [DecidableEq K]
    [Fintype N] [Nonempty N] [LinearOrder N] [Fintype L] [DecidableEq L]
    [Fintype D] [DecidableEq D] {k g q s t : ℕ} [Nonempty (Weight N k)]

theorem average_except (μ : Law Ω) (P : Ω → Prop) (f : Ω → ℝ) {d : ℝ}
    (hd : 0 ≤ d) (h : ∀ x, P x → f x ≤ d) (hu : ∀ x, f x ≤ 1) :
    μ.mean f ≤ μ.prob (fun x => ¬ P x) + d := by
  conv_rhs => rhs; rw [← μ.mean_const d]
  rw [Law.prob,← Law.mean_add]
  apply μ.mean_mono
  intro x
  by_cases hx : P x
  · simpa [hx] using h x hx
  simpa [hx] using (hu x).trans (le_add_of_nonneg_right hd)

omit [Nonempty N] [LinearOrder N] in
theorem support_guess (S : Finset N) :
    (Law.uniform (Weight N k)).prob (fun x => S = x.val) ≤
      1/((Fintype.card N).choose k:ℝ) := by
  by_cases h : S.card = k
  · let y : Weight N k := ⟨S,mem_powersetCard.mpr ⟨subset_univ _,h⟩⟩
    refine le_trans (Law.prob_mono _ (Q := fun x => x = y)
      (fun _ hx => Subtype.ext hx.symm)) ?_
    rw [Law.prob_point,← weight_count]
    exact le_rfl
  have he (x : Weight N k) : S ≠ x.val := fun hx => h (hx ▸ weight_card x)
  simp [Law.prob,he]

def lowerCost (Q n D l k g q s t : ℕ) :=
  flatRisk Q (D*l) g t + (2*q*perQuery Q n k g t s + 1/(n.choose k:ℝ))

theorem adaptive_lower (ν : Law Ω) (μ : Law (Fin k → L → K))
    (f : (Fin k → L → K) → (N → D → K) → Ω → (L → D → K) → Finset N)
    (hf : ∀ H A r, Queries K g q (f H A r)) (hs : s ≤ k) (t : ℕ) :
    μ.mean (fun H => (Law.uniform _).mean (fun A => ν.mean (fun r =>
      (Law.uniform (Weight N k)).prob (fun S => f H A r (planted H A S) = S.val)))) ≤
    μ.prob (fun H => ¬Distant H s) +
      lowerCost (Fintype.card K) (Fintype.card N) (Fintype.card D) (Fintype.card L)
        k g q s t := by
  apply average_except μ (fun H => Distant H s)
  · unfold lowerCost perQuery overlapCost flatRisk; positivity
  · intro H hH
    unfold lowerCost
    refine le_trans (average_except _ _ _ ?_
      ?_ (fun _ => ν.mean_le (fun _ => Law.prob_le_one _ _)))
      (add_le_add (query_concentration (N := N) (D := D) H hH hs) le_rfl)
    · unfold perQuery overlapCost; positivity
    intro A ha
    apply ν.mean_le
    intro r
    exact all_negative _ _ _ (by unfold perQuery overlapCost; positivity)
      ha support_guess (hf H A r)
  exact fun _ => Law.mean_le _ fun _ => ν.mean_le (fun _ => Law.prob_le_one _ _)

end Juntas.Decoding
