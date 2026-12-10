import LeanPapers.DirectSums.Risk.Derandomization
import LeanPapers.DirectSums.Risk.MenuTransfer

/-! The deterministic finite iid upper bound from the menu and forward prediction blocks. -/

noncomputable section
namespace LeanPapers.DirectSums.Risk

variable {X Y M : Type*} [Fintype X] [Fintype Y] [Fintype M] [Nonempty Y]

/-- Given the weighted menu guarantees and the forward regret, an additional iid reserve
gives one deterministic learner with the expected excess-risk bound under every law. -/
theorem exists_deterministic_menuBlockLearner_le {H : Set (X → Y)} (hH : H.Nonempty)
    {k n : ℕ} (reserve : ℕ) (learnMenu : LabeledSample X Y k → Law M)
    (menu : M → X → Law Y) (F : M → ForwardRule X Y (n + 1)) (placeholder : Y)
    {γ ρ miss moment : ℝ} (hγ : 0 ≤ γ)
    (hregret : ∀ (a : M) (h : X → Y), h ∈ H → ∀ s : LabeledSample X Y (n + 1),
      (∑ i, penalizedHit (menu a) γ h (s i)) - (∑ i, ((F a).predict s i).mass (s i).2) ≤ ρ)
    (hmiss : ∀ (p : Law (X × Y)) (h : X → Y), h ∈ H →
      (learnedMenuLaw p learnMenu).expect (fun a => p.expect (omittedHit (menu a) h)) ≤ miss)
    (hmoment : ∀ (p : Law (X × Y)) (h : X → Y), h ∈ H →
      (learnedMenuLaw p learnMenu).expect (fun a => p.expect (weightedHit (menu a) h)) ≤ moment) :
    ∃ B : Learner X Y ((reserve + 1) + (k + n)), ∀ p : Law (X × Y),
      agnosticExcess H p B ≤ ρ / ((n : ℝ) + 1) + miss + γ * moment + 2 / ((reserve : ℝ) + 1) := by
  obtain ⟨B, hB⟩ := exists_deterministic_of_randomized (menuBlockLearner learnMenu F placeholder) reserve
  refine ⟨B, fun p => ?_⟩
  have h := randomizedExcess_menuBlockLearner_le hH p learnMenu menu F placeholder hγ hregret (hmiss p) (hmoment p)
  unfold agnosticExcess randomizedExcess at *
  linarith [hB p]

end LeanPapers.DirectSums.Risk
