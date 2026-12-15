import Juntas.CorrectBranch

/-! The LPN challenger may compare to the simulated answer directly.
A universal independence check on the public matrix is unnecessary.
The probability of a relation is subtracted only in the analysis. -/
noncomputable section
open Finset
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


variable (e : Arrangement J O N) (H : J → L → K)

omit [Fintype O] [DecidableEq O] in
theorem unfiltered (χ : N → J)
    (hs : Separated c (systematic H)) (hz : NonzeroRows H)
    (hl : LearnsPrecise ν eval A (relevantCount J L))
    (ht : ProbeCap (Fintype.card α) (relevantCount J L) t) :
    66/100 - 2*rankRisk K N D (Fintype.card J) +
      viewGap (S H hs) e χ (scoreBranch c w ν eval A J t (place e H) (D := D)) ≤
      goodRate w ν eval A S t (place e H) H D χ := by
  let g := scoreBranch c w ν eval A J t (place e H) (D := D)
  let g₀ := supportedScore (c := c) w ν eval A J t (place e H) (D := D)
  let U := (labeled (detected c (place e H) (systematic H))).iid m
  let V (P : N → D → K) := ((S H hs).publicRows χ P (syndromeMatrix P (place e H))).iid m
  let h (P : N → D → K) := (V P).mean (g P) - U.mean (g P)
  let Q (P : N → D → K) := NoRelation K P (2*Fintype.card J)
  have hn : |avg h - avg (fun P => if Q P then h P else 0)| ≤ rankRisk K N D (Fintype.card J) :=
    (avg_drop_bad Q h (fun P => law_difference_le _ _ (score_valid c w ν eval A _ P))).trans
      (random_independence _)
  have he : avg (fun P => if Q P then h P else 0) =
      goodRate w ν eval A S t (place e H) H D χ -
        (Law.uniform _).mean (fun P => U.mean (g₀ P)) := by
    rw [goodRate,Law.mean_uniform,Law.mean_uniform,← avg_sub]
    apply congrArg avg
    funext P
    by_cases hp : Q P
    · have he' : g₀ P = g P := funext fun _ => if_pos hp
      rw [if_pos hp,if_pos hp,he',matchedValue,attempt_value _ _ _ _ _ _ _ _ _ _ hs]
    have he' : g₀ P = fun _ => 0 := funext fun _ => if_neg hp
    rw [if_neg hp,if_neg hp,he',Law.mean_const,sub_zero]
  have h₁ := ideal_average (D := D) w ν eval A e H hs hz hl ht
  rw [he] at hn
  change 66/100 - rankRisk K N D (Fintype.card J) ≤
    (Law.uniform _).mean (fun P => U.mean (g₀ P)) at h₁
  change 66/100 - 2*rankRisk K N D (Fintype.card J) + avg h ≤ _
  linarith only [h₁,(abs_le.mp hn).2]

end Juntas.Decoding
