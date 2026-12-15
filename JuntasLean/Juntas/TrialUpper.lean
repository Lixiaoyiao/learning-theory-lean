import Juntas.TrialRisk
import Juntas.TrialsRecover
import Juntas.AdaptiveLower
import Juntas.DeletionQueries

/-! Second upper bound of Theorem 26. One public algorithm for both
support identification with restricted queries and full decoding
with direct access. The trial sets are sampled independently of A. -/
noncomputable section
open Finset Module
open scoped Classical
namespace Juntas.Decoding
variable {K N L D : Type} [Field K] [Fintype K] [DecidableEq K]
    [Fintype N] [Nonempty N] [LinearOrder N] [Fintype L] [DecidableEq L]
    [Fintype D] [DecidableEq D] {m t w k g : ℕ}
    [Nonempty (Weight N m)]

def jointError (S : Weight N k) (H : Fin k → L → K) (U : Draws N m t) (A : N → D → K) :=
  let Z := place (ordered S) H
  let B := syndromeMatrix A Z
  collect (K := K) A U B ≠ S.val ∨ trialSolution A U B ≠ Z

def deletionRisk (q d n k m w t : ℕ) := coverFailure n k m w t + columnFailure q d k m t

theorem trial_error (S : Weight N k) (ht : 0 < t) (hw : w ≤ m)
    {H : Fin k → L → K} (hc : Covers H w) :
    ((Law.uniform (Weight N m)).iid t).mean (fun U =>
      (Law.uniform (N → D → K)).prob (jointError S H U)) ≤
      deletionRisk (Fintype.card K) (Fintype.card D) (Fintype.card N) k m w t := by
  let Z := place (ordered S) H
  have he : active Z = S.val := ordered_active S H hc.nonzero
  have hz : (active Z).card ≤ k := by rw [he,weight_card]
  refine le_trans (average_except _ (Reached Z) _ ?_
    ?_ (fun _ => Law.prob_le_one _ _))
    (add_le_add (missed_failure (ordered S) hc hw hz t) le_rfl)
  · unfold columnFailure; positivity
  intro U hU
  refine le_trans (Law.prob_mono _ ?_) (column_failure Z hz U)
  intro A h ha
  exact h.elim (fun hn => hn ((collected _ _ ha hU).trans he))
    (fun hn => hn (trials_exact ht ha hU))

theorem deletion_upper (μ : Law (Fin k → L → K)) (S : Weight N k)
    (ht : 0 < t) (hw : w ≤ m) (hg : m + g ≤ Fintype.card D) :
    (∀ (A : N → D → K) (U : Draws N m t),
      Queries K g (deletionBudget (Fintype.card K) (Fintype.card L) t m)
        (collect (K := K) (L := L) A U)) ∧
    μ.mean (fun H => ((Law.uniform (Weight N m)).iid t).mean (fun U =>
      (Law.uniform (N → D → K)).prob (jointError S H U))) ≤
      μ.prob (fun H => ¬Covers H w) +
        deletionRisk (Fintype.card K) (Fintype.card D) (Fintype.card N) k m w t := by
  refine ⟨fun A U => question_budget A U (by rw [finrank_pi]; exact hg),?_⟩
  exact average_except _ (fun H => Covers H w) _
    (by unfold deletionRisk coverFailure columnFailure; positivity)
    (fun _ h => trial_error S ht hw h)
    (fun _ => Law.mean_le _ fun _ => Law.prob_le_one _ _)

end Juntas.Decoding
