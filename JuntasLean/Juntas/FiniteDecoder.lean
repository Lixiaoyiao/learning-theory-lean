import Juntas.TrialLoss
import Juntas.AggregateLpn
import Juntas.Hardware

/-! Theorem 21 including bounded sampling. Both outputs of the
reduction are named functions of their public inputs, the given
learner and data depending only on the public parameters. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding
namespace Hardware
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Module F2 K]
    {u k m t : ℕ} [Nonempty (Fin k)] [NeZero m]
    [NeZero ((population u).choose k)] [Nonempty (Weight (Fin (population u)) k)]
    {c : Codec K} {X Ω : Type} [Fintype X] [Fintype Ω]
    (V : Hardware c u k) (ν : Law Ω) (eval : X → Cube (Fin (bitLength u)) → Ω → Bool)
    (A : Learner (Cube (Fin (bitLength u))) X m)

def algorithm (t : ℕ) : Search K u k := V.W.solve V.w ν eval A (population u) t

def inner (t : ℕ) := V.W.experiment V.w ν eval A V.small V.T (height_rank u k)
  V.room (population u) t

def ideal (hk : 32 ≤ k) (t : ℕ) : LpnDecision (dimension u) :=
  averageLpn (hidden (supportLaw (Fin (population u)) k) (values c hk) conditionedColors)
    (V.inner ν eval A t)

def decision (t : ℕ) : LpnDecision (dimension u) :=
  averageLpn (V.W.approximateChoices (n := population u) (population u))
    (V.inner ν eval A t)

omit [Nonempty (Weight (Fin (population u)) k)] in
theorem valid (t : ℕ) (R) : Test (V.decision ν eval A t R) :=
  average_valid _ (experiment_valid V.w ν eval A V.small V.W V.T (height_rank u k)
    V.room _ _) R

def score (u : ℕ) (D : LpnDecision (dimension u)) :=
  lpnGap (binaryNoise (rate u) (rate_positive u).le (rate_bound u) _) D

theorem perturb (hk : 32 ≤ k) (t : ℕ) :
    |score u (V.ideal ν eval A hk t) - score u (V.decision ν eval A t)| ≤
      outerPenalty (population u) k (population u) :=
  average_close (choices_close V.W hk (population u))
    (experiment_valid V.w ν eval A V.small V.W V.T (height_rank u k) V.room _ _) _

def price := absMass (fieldCorrection c (Remaining u k)
    (rate_positive u).le (rate_bound u) V.small).k

omit [Nonempty (Weight (Fin (population u)) k)] [NeZero ((population u).choose k)]
    [Module F2 K] in
theorem price_bound (hu : 512 ≤ u) : 0 ≤ V.price ∧ V.price ≤ 2 :=
  ⟨(Signed.mass_pos _).le,(field_mass c _ _ V.small).trans (signed_price_small hu (unused_le u k))⟩

omit [NeZero ((population u).choose k)] in
theorem lower (hk : 32 ≤ k)
    (hl : LearnsPrecise ν eval A (juntaSize k)) (ht : ProbeCap (bitLength u) (juntaSize k) t) :
    99/100*(66/100-2*rankRisk K (Fin (population u)) (Fin (height u k)) k
      - 1/2^dimension u - viewPenalty m (Fintype.card (Remaining u k)) (population u)*(m*V.price))
      - (values c hk).prob (fun H => ¬Separated c (systematic H))
      + score u (V.ideal ν eval A hk t)*(99/100*(m*V.price)) ≤
      averageRecovery c hk (decoder V.w ν eval A V.S t) := by
  have hr : relevantCount (Fin k) (Fin (k/2)) = juntaSize k := by simp [relevantCount,juntaSize]
  have h := aggregate_test V.w ν eval A V.small V.W V.T (height_rank u k) V.room
    (population u) (supportLaw (Fin (population u)) k) (values c hk)
    (fun _ h => Law.cond_pos (P := NonzeroRows) h) (t := t)
    (by rw [hr]; exact hl) (by rw [hr,Fintype.card_fin]; exact ht)
  unfold reducedFloor at h
  rw [show rankRisk K (Fin (population u)) (Fin (height u k)) (Fintype.card (Fin k)) =
    rankRisk K (Fin (population u)) (Fin (height u k)) k by rw [Fintype.card_fin]] at h
  exact h

set_option exponentiation.threshold 1024 in
theorem finite_21 (hu : 512 ≤ u) (hk : 32 ≤ k) (hk' : k ≤ 8*u)
    (hm : m ≤ challengeCap u)
    (hl : LearnsPrecise ν eval A (juntaSize k)) (ht : ProbeCap (bitLength u) (juntaSize k) t) :
    (∀ R, Test (V.decision ν eval A t R)) ∧
    (1/2 < averageRecovery c hk (V.algorithm ν eval A t) ∨
      1/(40*m) ≤ |score u (V.decision ν eval A t)|) := by
  have hh := finite_risk hu hk' hm (unused_le u k)
  obtain ⟨h₀,h₁⟩ := V.price_bound hu
  refine ⟨V.valid ν eval A t,?_⟩
  exact recovery_margin (by exact_mod_cast NeZero.pos m : (0:ℝ)<m) h₀ h₁
    (V.lower ν eval A hk hl ht) (V.perturb ν eval A hk t)
    (bounded_recovery V.w ν eval A V.W hk t)
    (column_risk c (by omega : 16 ≤ u) hk' (Fintype.card_fin _) (Fintype.card_fin _))
    (rank_small (dimension_big (by omega))) (values_separated c hk) hh.2 hh.1

end Hardware
end Juntas.Decoding
