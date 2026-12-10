import LeanPapers.DirectSums.Risk.Insertion
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Transfer from weighted menus and forward-game regret to finite iid excess risk. -/

open scoped BigOperators
open Set

noncomputable section

namespace LeanPapers.DirectSums.Risk

variable {X Y M : Type*} [Fintype X] [Fintype Y] [Fintype M]

def comparatorHit (h : X → Y) (z : X × Y) : ℝ := 1 - error (h z.1) z.2

open scoped Classical in
/-- A correct comparator label omitted from the menu. -/
def omittedHit (w : X → Law Y) (h : X → Y) (z : X × Y) : ℝ :=
  if h z.1 = z.2 ∧ (w z.1).mass z.2 = 0 then 1 else 0

open scoped Classical in
/-- The inverse-weight penalty on a correct label retained by the menu. -/
def weightedHit (w : X → Law Y) (h : X → Y) (z : X × Y) : ℝ :=
  if h z.1 = z.2 ∧ 0 < (w z.1).mass z.2 then (w z.1).mass z.2 ^ (-(1 / 8 : ℝ)) else 0

open scoped Classical in
/-- Terminal comparator score used by the forward game before taking the best trace. -/
def penalizedHit (w : X → Law Y) (γ : ℝ) (h : X → Y) (z : X × Y) : ℝ :=
  if h z.1 = z.2 ∧ 0 < (w z.1).mass z.2 then
    max 0 (1 - γ * (w z.1).mass z.2 ^ (-(1 / 8 : ℝ))) else 0

omit [Fintype X] in
theorem comparatorHit_le_penalized_add (w : X → Law Y) (γ : ℝ) (h : X → Y) (z : X × Y) :
    comparatorHit h z ≤ penalizedHit w γ h z + omittedHit w h z + γ * weightedHit w h z := by
  classical
  by_cases hh : h z.1 = z.2
  · rcases (w z.1).mass_nonneg z.2 |>.eq_or_lt with h0 | hp
    · simp [comparatorHit, error, penalizedHit, omittedHit, weightedHit, hh, ← h0]
    · have h0 := hp.ne'
      simp only [comparatorHit, error, penalizedHit, omittedHit, weightedHit, hh, hp, h0, true_and,
        if_true, if_false, sub_zero, add_zero]
      have hmax := le_max_right (0 : ℝ) (1 - γ * ((w z.1).mass z.2 ^ (-(1 / 8 : ℝ))))
      linarith
  · simp [comparatorHit, error, penalizedHit, omittedHit, weightedHit, hh]

theorem expect_comparatorHit (p : Law (X × Y)) (h : X → Y) :
    p.expect (comparatorHit h) = 1 - populationLoss p h := by
  unfold comparatorHit
  rw [Law.expect_sub, Law.expect_const]
  rfl

variable {n : ℕ}

theorem randomizedAccuracy_ge_of_forwardRegret (p : Law (X × Y))
    (F : ForwardRule X Y (n + 1)) (placeholder : Y) (score : X × Y → ℝ) (ρ : ℝ)
    (hregret : ∀ s : LabeledSample X Y (n + 1),
      (∑ i, score (s i)) - (∑ i, (F.predict s i).mass (s i).2) ≤ ρ) :
    p.expect score - ρ / ((n : ℝ) + 1) ≤ randomizedAccuracy p (insertionLearner F placeholder) := by
  let Q := Law.pi (fun _ : Fin (n + 1) => p)
  let correct : LabeledSample X Y (n + 1) → ℝ := fun s => ∑ i, (F.predict s i).mass (s i).2
  have he := Q.expect_mono hregret
  rw [Law.expect_sub, Law.expect_sum, Law.expect_const] at he
  simp only [Q, Law.expect_iid_coord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at he
  change ((n : ℝ) + 1) * p.expect score - Q.expect correct ≤ ρ at he
  rw [randomizedAccuracy_insertion]
  change _ ≤ (1 / ((n : ℝ) + 1)) * Q.expect correct
  rw [show (1 / ((n : ℝ) + 1)) * Q.expect correct = Q.expect correct / ((n : ℝ) + 1) by ring]
  have hn : 0 < (n : ℝ) + 1 := by positivity
  apply (le_div_iff₀ hn).2
  rw [sub_mul, div_mul_cancel₀ _ hn.ne', mul_comm]
  linarith

/-- The randomized prediction from a menu state drawn independently of the prediction block. -/
def mixLearners (q : Law M) (A : M → RandomizedLearner X Y n) : RandomizedLearner X Y n :=
  fun s x => q.mix fun a => A a s x

theorem randomizedAccuracy_mixLearners (p : Law (X × Y)) (q : Law M)
    (A : M → RandomizedLearner X Y n) :
    randomizedAccuracy p (mixLearners q A) = q.expect (fun a => randomizedAccuracy p (A a)) := by
  unfold randomizedAccuracy mixLearners
  simp only [Law.mix]
  have he (s : LabeledSample X Y n) :
      p.expect (fun z => q.expect (fun a => (A a s z.1).mass z.2)) =
        q.expect (fun a => p.expect (fun z => (A a s z.1).mass z.2)) := Law.expect_comm p q _
  simp_rw [he]
  exact Law.expect_comm _ q _

/-- Appendix B's statistical transfer with the constructed weighted menu and forward
regret as explicit inputs. The conclusion is expected agnostic excess for actual iid
training and test data, with the independent menu law averaged into the prediction. -/
theorem randomizedExcess_menuInsertion_le {H : Set (X → Y)} (hH : H.Nonempty)
    (p : Law (X × Y)) (q : Law M) (menu : M → X → Law Y) (F : M → ForwardRule X Y (n + 1))
    (placeholder : Y) {γ ρ miss moment : ℝ} (hγ : 0 ≤ γ)
    (hregret : ∀ (a : M) (h : X → Y), h ∈ H → ∀ s : LabeledSample X Y (n + 1),
      (∑ i, penalizedHit (menu a) γ h (s i)) - (∑ i, ((F a).predict s i).mass (s i).2) ≤ ρ)
    (hmiss : ∀ h ∈ H, q.expect (fun a => p.expect (omittedHit (menu a) h)) ≤ miss)
    (hmoment : ∀ h ∈ H, q.expect (fun a => p.expect (weightedHit (menu a) h)) ≤ moment) :
    randomizedExcess H p (mixLearners q (fun a => insertionLearner (F a) placeholder)) ≤
      ρ / ((n : ℝ) + 1) + miss + γ * moment := by
  let A := mixLearners q (fun a => insertionLearner (F a) placeholder)
  let B := ρ / ((n : ℝ) + 1) + miss + γ * moment
  have hcomp (h : X → Y) (hh : h ∈ H) : 1 - randomizedAccuracy p A - B ≤ populationLoss p h := by
    have h₁ := q.expect_mono (fun a => randomizedAccuracy_ge_of_forwardRegret p (F a) placeholder
      (penalizedHit (menu a) γ h) ρ (hregret a h hh))
    rw [Law.expect_sub, Law.expect_const, ← randomizedAccuracy_mixLearners] at h₁
    have h₂ := q.expect_mono (fun a => p.expect_mono (comparatorHit_le_penalized_add (menu a) γ h))
    simp only [Law.expect_add, Law.expect_mul_left, Law.expect_const, expect_comparatorHit] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (hmoment h hh) hγ
    change 1 - randomizedAccuracy p A - (ρ / ((n : ℝ) + 1) + miss + γ * moment) ≤ populationLoss p h
    change _ ≤ randomizedAccuracy p A at h₁
    linarith [hmiss h hh]
  have hinf : 1 - randomizedAccuracy p A - B ≤ sInf (populationLoss p '' H) := by
    obtain ⟨h, hh⟩ := hH
    refine le_csInf ⟨_, ⟨h, hh, rfl⟩⟩ ?_
    rintro _ ⟨g, hg, rfl⟩
    exact hcomp g hg
  change 1 - randomizedAccuracy p A - sInf (populationLoss p '' H) ≤ B
  linarith

variable {k : ℕ}

/-- Iid menu learners may randomize before running the independent forward prediction block. -/
def learnedMenuLaw (p : Law (X × Y)) (learnMenu : LabeledSample X Y k → Law M) : Law M :=
  (Law.pi (fun _ : Fin k => p)).mix learnMenu

def menuBlockLearner (learnMenu : LabeledSample X Y k → Law M)
    (F : M → ForwardRule X Y (n + 1)) (placeholder : Y) : RandomizedLearner X Y (k + n) :=
  fun s => mixLearners (learnMenu (s ∘ Fin.castAdd n))
    (fun a => insertionLearner (F a) placeholder) (s ∘ Fin.natAdd k)

theorem randomizedAccuracy_menuBlockLearner (p : Law (X × Y))
    (learnMenu : LabeledSample X Y k → Law M) (F : M → ForwardRule X Y (n + 1)) (placeholder : Y) :
    randomizedAccuracy p (menuBlockLearner learnMenu F placeholder) =
    randomizedAccuracy p (mixLearners (learnedMenuLaw p learnMenu) (fun a => insertionLearner (F a) placeholder)) := by
  rw [randomizedAccuracy_mixLearners, learnedMenuLaw, Law.expect_mix]
  unfold randomizedAccuracy menuBlockLearner
  let score (s : LabeledSample X Y k) (t : LabeledSample X Y n) : ℝ :=
    p.expect fun z => (mixLearners (learnMenu s) (fun a => insertionLearner (F a) placeholder) t z.1).mass z.2
  change (Law.pi (fun _ : Fin (k + n) => p)).expect
    (fun s => score (s ∘ Fin.castAdd n) (s ∘ Fin.natAdd k)) = _
  rw [Law.expect_iid_blocks p score]
  apply congrArg _
  funext s
  exact randomizedAccuracy_mixLearners _ _ _

/-- The finite iid sample-splitting upper bound. The left block learns the menu, the right
block runs forward prediction, and all randomness has its explicit sampling law. -/
theorem randomizedExcess_menuBlockLearner_le {H : Set (X → Y)} (hH : H.Nonempty)
    (p : Law (X × Y)) (learnMenu : LabeledSample X Y k → Law M) (menu : M → X → Law Y)
    (F : M → ForwardRule X Y (n + 1)) (placeholder : Y) {γ ρ miss moment : ℝ} (hγ : 0 ≤ γ)
    (hregret : ∀ (a : M) (h : X → Y), h ∈ H → ∀ s : LabeledSample X Y (n + 1),
      (∑ i, penalizedHit (menu a) γ h (s i)) - (∑ i, ((F a).predict s i).mass (s i).2) ≤ ρ)
    (hmiss : ∀ h ∈ H, (learnedMenuLaw p learnMenu).expect (fun a => p.expect (omittedHit (menu a) h)) ≤ miss)
    (hmoment : ∀ h ∈ H, (learnedMenuLaw p learnMenu).expect (fun a => p.expect (weightedHit (menu a) h)) ≤ moment) :
    randomizedExcess H p (menuBlockLearner learnMenu F placeholder) ≤ ρ / ((n : ℝ) + 1) + miss + γ * moment := by
  rw [randomizedExcess, randomizedAccuracy_menuBlockLearner]
  exact randomizedExcess_menuInsertion_le hH p _ menu F placeholder hγ hregret hmiss hmoment

end LeanPapers.DirectSums.Risk
