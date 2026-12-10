import LeanPapers.DirectSums.Risk.SequentialStage

/-! Backward induction for a finite sequential prediction game with terminal comparator payoff. -/

noncomputable section

namespace LeanPapers.DirectSums.Risk

universe u

/-- A finite-horizon prediction game. The ordinary alphabet can depend on the history.
Each stage independently includes a neutral outcome in addition to its ordinary labels. -/
inductive SequentialGame : Type (u + 1)
  | terminal (payoff : ℝ)
  | stage (Y : Type u) [Fintype Y] [Nonempty Y] (next : Option Y → SequentialGame)

namespace SequentialGame

/-- A strategy supplies a probability vector before the label is revealed. -/
def Strategy : SequentialGame.{u} → Type u
  | .terminal _ => PUnit
  | @stage Y _ _ next => Law Y × ((a : Option Y) → Strategy (next a))

def Path : SequentialGame.{u} → Type u
  | .terminal _ => PUnit
  | @stage Y _ _ next => Σ a : Option Y, Path (next a)

def regret : (g : SequentialGame.{u}) → g.Strategy → g.Path → ℝ
  | .terminal v, _, _ => v
  | @stage _ _ _ next, p, a => regret (next a.1) (p.2 a.1) a.2 - stageCharge p.1 a.1

def value : SequentialGame.{u} → ℝ
  | .terminal v => v
  | @stage Y _ _ next => stageValue (fun a : Option Y => value (next a))

/-- One deterministic choice of predictive probability vectors bounds regret on every path. -/
theorem exists_optimal_strategy (g : SequentialGame.{u}) :
    ∃ p : g.Strategy, ∀ a : g.Path, g.regret p a ≤ g.value := by
  induction g with
  | terminal v => exact ⟨PUnit.unit, fun _ => le_rfl⟩
  | @stage Y _ _ next ih =>
      choose p hp using ih
      obtain ⟨prior, hprior⟩ := stageValue_achieved (fun a => (next a).value)
      refine ⟨(prior, p), ?_⟩
      rintro ⟨a, rest⟩
      exact (sub_le_sub_right (hp a rest) (stageCharge prior a)).trans (hprior a)

/-- No strategy can guarantee a smaller pathwise regret. -/
theorem exists_worst_path (g : SequentialGame.{u}) (p : g.Strategy) :
    ∃ a : g.Path, g.value ≤ g.regret p a := by
  induction g with
  | terminal v => exact ⟨PUnit.unit, le_rfl⟩
  | @stage Y _ _ next ih =>
      obtain ⟨a, ha⟩ := stageValue_le_any_rule (fun a => (next a).value) p.1
      obtain ⟨rest, hrest⟩ := ih a (p.2 a)
      exact ⟨⟨a, rest⟩, ha.trans (sub_le_sub_right hrest (stageCharge p.1 a))⟩

/-- An adversary supplies a conditional label law at each history. -/
def Adversary : SequentialGame.{u} → Type u
  | .terminal _ => PUnit
  | @stage Y _ _ next => Law (Option Y) × ((a : Option Y) → Adversary (next a))

def simple : (g : SequentialGame.{u}) → g.Adversary → Prop
  | .terminal _, _ => True
  | @stage Y _ _ next, q =>
      (q.1 = Law.point none ∨ ∃ (S : Finset Y) (hS : S.Nonempty), q.1 = uniformSubsetPrior S hS) ∧
      ∀ a, simple (next a) (q.2 a)

/-- Expected terminal payoff minus expected maximum ordinary label masses along the path. -/
def dualValue : (g : SequentialGame.{u}) → g.Adversary → ℝ
  | .terminal v, _ => v
  | @stage Y _ _ next, q => stageDualScore (fun a : Option Y => dualValue (next a) (q.2 a)) q.1

/-- A child-by-child uniform-subset or neutral adversary realizes the backward value. -/
theorem exists_simple_adversary (g : SequentialGame.{u}) :
    ∃ q : g.Adversary, g.simple q ∧ g.dualValue q = g.value := by
  induction g with
  | terminal v => exact ⟨PUnit.unit, trivial, rfl⟩
  | @stage Y _ _ next ih =>
      choose q hqsimple hqval using ih
      obtain h | ⟨S, hS, h⟩ := stageDualScore_achieved (fun a => (next a).value)
      · refine ⟨(Law.point none, q), ⟨Or.inl rfl, hqsimple⟩, ?_⟩
        rw [dualValue, value, show (fun a => (next a).dualValue (q a)) = (fun a => (next a).value) from funext hqval]
        exact h
      · refine ⟨(uniformSubsetPrior S hS, q), ⟨Or.inr ⟨S, hS, rfl⟩, hqsimple⟩, ?_⟩
        rw [dualValue, value, show (fun a => (next a).dualValue (q a)) = (fun a => (next a).value) from funext hqval]
        exact h

end SequentialGame

end LeanPapers.DirectSums.Risk
