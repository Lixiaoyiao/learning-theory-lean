import Juntas.CorrectBranch

/-! Theorem 21, explicit finite alternative: a public decoder succeeds
with probability above one half, or there is an ordinary binary LPN
test with gap at least 1/(40 M). -/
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


variable [Nonempty J] (hη : η < 1/2)

def branchFloor (K N D : Type) [Fintype K] [Fintype N] [Fintype D] [DecidableEq D] (k d : ℕ) :=
  66/100 - rankRisk K N D k - 1/2^d

include hη in
theorem with_coloring (e : Arrangement J O N) (H : J → L → K)
    (hs : Separated c (systematic H)) (hz : NonzeroRows H)
    (hd : Fintype.card D = d + 512*Fintype.card J)
    (hp : Fintype.card O * 512 ≤ d^2) (hm : 0 < m)
    (hl : LearnsPrecise ν eval A (relevantCount J L))
    (ht : ProbeCap (Fintype.card α) (relevantCount J L) t) :
    ∃ F : LpnDecision d, (∀ B, Test (F B)) ∧
      99/100 * branchFloor K N D (Fintype.card J) d +
        lpnGap (binaryNoise η h₀ h₁ _) F * (99/100 * lpnPrice c O h₀ h₁ hη m) ≤
      decoderRate w ν eval A S t (place e H) D := by
  let a := branchFloor K N D (Fintype.card J) d
  let f := fun χ => goodRate w ν eval A S t (place e H) (H ∘ (matching e χ).symm) D χ
  have hh (χ) (hχ : 0 < (conditionedColors e).w χ) :
      ∃ F : LpnDecision d, (∀ B, Test (F B)) ∧
        a + lpnGap (binaryNoise η h₀ h₁ _) F * lpnPrice c O h₀ h₁ hη m ≤ f χ := by
    have hu : colorsGood e χ :=
      Law.cond_pos (P := colorsGood e) (μ := Law.uniform _) (hp := color_exists e) hχ
    let s := matching e χ
    have ha : Aligned (reorder e s) χ := by
      unfold s matching
      rw [dif_pos hu]
      exact (good_reorder e hu).choose_spec
    have hn : NonzeroRows (H ∘ s.symm) := fun i => hz (s.symm i)
    have h₁ := aligned_bound w ν eval A S (reorder e s) (H ∘ s.symm) hη χ ha
      (separated_permute H c s hs) hn hd hp hm hl ht
    rw [place_reorder] at h₁
    exact h₁
  obtain ⟨F,hF,hx⟩ := mix_constant_gap (conditionedColors e) a f hh
  refine ⟨F,hF,?_⟩
  have hy := conditional_average (D := D) (t := t) w ν eval A S e H (place e H) (active_size e H hz)
  exact le_trans (by unfold a at hx; linarith only [hx] :
    _ ≤ 99/100*(conditionedColors e).mean f) hy

def decodeDistribution (e : Arrangement J O N) (D : Type) [Fintype D] [DecidableEq D]
    (t : ℕ) (H : J → L → K) := decoderRate w ν eval A S t (place e H) D

include hη in
theorem decoding_gap (ρ : Law (Arrangement J O N)) (μ : Law (J → L → K))
    (hn : ∀ H, 0 < μ.w H → NonzeroRows H)
    (hd : Fintype.card D = d + 512*Fintype.card J)
    (hp : Fintype.card O * 512 ≤ d^2) (hm : 0 < m)
    (hl : LearnsPrecise ν eval A (relevantCount J L))
    (ht : ProbeCap (Fintype.card α) (relevantCount J L) t) :
    ∃ F : LpnDecision d, (∀ B, Test (F B)) ∧
      99/100 * branchFloor K N D (Fintype.card J) d -
        μ.prob (fun H => ¬Separated c (systematic H)) +
        lpnGap (binaryNoise η h₀ h₁ _) F * (99/100 * lpnPrice c O h₀ h₁ hη m) ≤
      ρ.mean (fun e => μ.mean (decodeDistribution w ν eval A S e D t)) := by
  apply mix_constant_gap
  intro e _
  apply mix_failure
  · have hu : 0 ≤ rankRisk K N D (Fintype.card J) := by unfold rankRisk; positivity
    unfold branchFloor
    linarith [show (0:ℝ) ≤ 1/2^d by positivity]
  · intro H
    exact Law.mean_nonneg _ (fun _ => Law.nonneg _ _)
  intro H hH h
  exact with_coloring w ν eval A S hη e H h (hn _ hH) hd hp hm hl ht

include hη in
theorem decoding_alternative (ρ : Law (Arrangement J O N)) (μ : Law (J → L → K))
    (hn : ∀ H, 0 < μ.w H → NonzeroRows H)
    (hd : Fintype.card D = d + 512*Fintype.card J)
    (hp : Fintype.card O * 512 ≤ d^2) (hm : 0 < m)
    (hl : LearnsPrecise ν eval A (relevantCount J L))
    (ht : ProbeCap (Fintype.card α) (relevantCount J L) t)
    (hsep : μ.prob (fun H => ¬Separated c (systematic H)) ≤ 1/100)
    (hr : rankRisk K N D (Fintype.card J) ≤ 1/100)
    (hd' : (1:ℝ)/2^d ≤ 1/100)
    (hL : exp (Fintype.card O * excess 512 η) ≤ 2) :
    1/2 < ρ.mean (fun e => μ.mean (decodeDistribution w ν eval A S e D t)) ∨
    ∃ F : LpnDecision d, (∀ B, Test (F B)) ∧
      1/(40*m) ≤ |lpnGap (binaryNoise η h₀ h₁ _) F| := by
  obtain ⟨F,hF,hg⟩ := decoding_gap w ν eval A S hη ρ μ hn hd hp hm hl ht
  by_cases hh : 1/(40*m) ≤ |lpnGap (binaryNoise η h₀ h₁ _) F|
  · exact Or.inr ⟨F,hF,hh⟩
  left
  let x := lpnGap (binaryNoise η h₀ h₁ _) F
  let y := absMass (fieldCorrection c O h₀ h₁ hη).k
  have hy : y ≤ 2 := (field_mass c h₀ h₁ hη).trans hL
  have hy₀ : 0 ≤ y := (fieldCorrection c O h₀ h₁ hη).mass_pos.le
  have hx : - (1/(40*m:ℝ)) < x := (abs_lt.mp (lt_of_not_ge hh)).1
  have hx' : -(1/40) < x * m := by
    rw [← neg_div] at hx
    have hx'' := (div_lt_iff₀ (by positivity)).mp hx
    linarith
  have hb : -(1/20) ≤ x*(m*y) := by
    linarith only [mul_le_mul_of_nonneg_right hx'.le hy₀,hy]
  unfold branchFloor lpnPrice at hg
  unfold x y at hb
  linarith only [hg,hb,hsep,hr,hd']

end Juntas.Decoding
