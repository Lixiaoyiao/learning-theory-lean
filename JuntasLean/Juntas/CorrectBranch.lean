import Juntas.Decoder
import Juntas.MixGap

/-! Correct-branch guarantee for one aligned labeling. The rank and
uniqueness exceptions are quantified separately. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Juntas.Decoding

variable {K N L J D O α κ X Ω : Type} [Field K] [Module F2 K] [Fintype K] [DecidableEq K]
  [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
  [Fintype N] [DecidableEq N] [Fintype D] [DecidableEq D] [Fintype O] [DecidableEq O]
  [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
  [Fintype X] [Fintype Ω] {m t d : ℕ}
  {η : ℝ} {h₀ : 0 ≤ η} {h₁ : η ≤ 1}
  {c : Codec K} (w : Wire N L κ α) (ν : Law Ω)
  (eval : X → Cube α → Ω → Bool) (A : Learner (Cube α) X m)
  (S : TableBook h₀ h₁ c J L)


def rankRisk (K N D : Type) [Fintype K] [Fintype N] [Fintype D] [DecidableEq D] (k : ℕ) :=
  (relationCount (Fintype.card N) (Fintype.card K) (2*k):ℝ) /
    Fintype.card (D → K)

def lpnPrice (c : Codec K) (O : Type) [Fintype O] [DecidableEq O]
    (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (hη : η < 1/2) (m : ℕ) :=
  m * absMass (fieldCorrection c O h₀ h₁ hη).k

def supportedScore {c : Codec K} (J : Type) [Fintype J] (t : ℕ) (Z : N → L → K)
    (P : N → D → K) (z : Fin m → Example (Input K N L)) :=
  if NoRelation K P (2*Fintype.card J) then scoreBranch c w ν eval A J t Z P z else 0

omit [Module F2 K] [DecidableEq J] [Fintype D] [DecidableEq D] in
theorem supported_test (Z : N → L → K) (P : N → D → K) :
    Test (supportedScore (c := c) w ν eval A J t Z P) := by
  intro z
  unfold supportedScore
  split
  · exact score_valid c w ν eval A Z P z
  norm_num

variable (e : Arrangement J O N) (H : J → L → K)
    (hη : η < 1/2)

omit [Module F2 K] [Fintype O] [DecidableEq O] in
theorem ideal_average (hs : Separated c (systematic H)) (hz : NonzeroRows H)
    (hl : LearnsPrecise ν eval A (relevantCount J L))
    (ht : ProbeCap (Fintype.card α) (relevantCount J L) t) :
    66/100 - rankRisk K N D (Fintype.card J) ≤
      (Law.uniform (N → D → K)).mean (fun P =>
        ((labeled (detected c (place e H) (systematic H))).iid m).mean
          (supportedScore (c := c) w ν eval A J t (place e H) P)) := by
  let μ := Law.uniform (N → D → K)
  let Q (P : N → D → K) := NoRelation K P (2*Fintype.card J)
  have hp : 1-rankRisk K N D (Fintype.card J) ≤ μ.prob Q :=
    μ.prob_compl_le Q (random_independence _)
  have hn : 0 ≤ rankRisk K N D (Fintype.card J) := by unfold rankRisk; positivity
  refine le_trans (b := μ.prob Q * (66/100)) (by linarith) ?_
  apply Law.lower_of_good _ _
  · intro P
    exact (Law.test_mean _ (supported_test w ν eval A (place e H) P)).1
  intro P hP
  have he : supportedScore (c := c) w ν eval A J t (place e H) P =
      scoreBranch c w ν eval A J t (place e H) P :=
    funext fun _ => if_pos hP
  rw [he]
  exact clean_score c w ν eval A _ _ _ hs (active_size e H hz) hP hl ht

include hη in
theorem aligned_bound (χ : N → J) (hχ : Aligned e χ)
    (hs : Separated c (systematic H)) (hz : NonzeroRows H)
    (hd : Fintype.card D = d + 512*Fintype.card J)
    (hp : Fintype.card O * 512 ≤ d^2) (hm : 0 < m)
    (hl : LearnsPrecise ν eval A (relevantCount J L))
    (ht : ProbeCap (Fintype.card α) (relevantCount J L) t) :
    ∃ F : LpnDecision d, (∀ B, Test (F B)) ∧
      66/100 - rankRisk K N D (Fintype.card J) - 1/2^d +
        lpnGap (binaryNoise η h₀ h₁ _) F * lpnPrice c O h₀ h₁ hη m ≤
      goodRate w ν eval A S t (place e H) H D χ := by
  let g := supportedScore (c := c) w ν eval A J t (place e H) (D := D)
  have hg (P) : Test (g P) := supported_test w ν eval A _ P
  obtain ⟨F,hF,he⟩ := view_replacement hη (S H hs) e χ hχ hd hp hm hg
  refine ⟨F,hF,?_⟩
  have h₁ := ideal_average (D := D) w ν eval A e H hs hz hl ht
  have h₂ : viewGap (S H hs) e χ g = goodRate w ν eval A S t (place e H) H D χ -
      (Law.uniform (N → D → K)).mean (fun P =>
        ((labeled (detected c (place e H) (systematic H))).iid m).mean (g P)) := by
    rw [viewGap,avg_sub,goodRate,Law.mean_uniform,Law.mean_uniform]
    congr 1
    apply congrArg avg
    funext P
    by_cases hP : NoRelation K P (2*Fintype.card J)
    · simp only [if_pos hP,matchedValue,attempt_value _ _ _ _ _ _ _ _ _ _ hs]
      exact congrArg (Law.mean _) (funext fun _ => if_pos hP)
    have he' : g P = fun _ => 0 := funext fun _ => if_neg hP
    rw [if_neg hP,he',Law.mean_const]
  rw [h₂] at he
  unfold lpnPrice
  unfold g at he
  linarith only [h₁,(abs_le.mp he).1]

end Juntas.Decoding
