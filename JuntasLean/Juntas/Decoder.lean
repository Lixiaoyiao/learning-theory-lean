import Juntas.TrialDecoder

/-! The actual decoder knows only the public pair (P,B). Its trial
distribution runs all ordered guesses and samples random colorings. -/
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


variable [Nonempty J]

def runColor (t : ℕ) (P : N → D → K) (B : L → D → K) (χ : N → J) :=
  many (attempt w ν eval A S t P B χ) (validated P B (Fintype.card J))

def decoder (t : ℕ) (P : N → D → K) (B : L → D → K) :=
  repeatPick ((Law.uniform _).bind (runColor w ν eval A S t P B))
    (colorTries (Fintype.card J)) (validated P B (Fintype.card J))

def matching (e : Arrangement J O N) (χ : N → J) :=
  if h : colorsGood e χ then (good_reorder e h).choose else Equiv.refl J

def matchedValue (t : ℕ) (P : N → D → K) (Z : N → L → K) (H : J → L → K) (χ : N → J) :=
  (attempt w ν eval A S t P (syndromeMatrix P Z) χ H).w (some Z)

omit [Nonempty J] in
theorem matched_test (Z : N → L → K) (H : (N → J) → J → L → K) (P : N → D → K) :
    Test (fun χ => matchedValue w ν eval A S t P Z (H χ) χ) :=
  fun _ => ⟨Law.nonneg _ _,Law.w_le_one _ _⟩

theorem color_exists (e : Arrangement J O N) :
    0 < (Law.uniform (N → J)).prob (colorsGood e) := by
  rw [good_color_probability]
  exact lt_of_lt_of_le (by positivity) (color_lower Fintype.card_pos)

def conditionedColors (e : Arrangement J O N) :=
  (Law.uniform _).condition (colorsGood e) (color_exists e)

theorem conditional_success (e : Arrangement J O N) (H : J → L → K)
    (P : N → D → K) (Z : N → L → K) (hz : (active Z).card = Fintype.card J)
    (hP : NoRelation K P (2*Fintype.card J)) :
    (99/100) * (conditionedColors e).mean (fun χ =>
      matchedValue w ν eval A S t P Z (H ∘ (matching e χ).symm) χ) ≤
      (decoder w ν eval A S t P (syndromeMatrix P Z)).w (some Z) := by
  let f := fun χ => H ∘ (matching e χ).symm
  let g := fun χ => matchedValue w ν eval A S t P Z (f χ) χ
  have hg : Test g := matched_test w ν eval A S Z f P
  have hc := no_color e
  rw [Law.prob_iid_all _ (fun χ => ¬colorsGood e χ),Law.prob_not] at hc
  have ht : 99/100 ≤ 1 - (1 - (Law.uniform _).prob (colorsGood e))^
      colorTries (Fintype.card J) := by linarith
  refine le_trans (mul_le_mul_of_nonneg_right ht ((conditionedColors e).test_mean hg).1) ?_
  apply guess_amplification _ _ (color_exists e) _ g hg _ _ _
  · exact validated_exact hP hz
  intro χ _
  exact many_win _ _ _ (validated_exact hP hz) (f χ)

def decoderRate (t : ℕ) (Z : N → L → K) (D : Type) [Fintype D] [DecidableEq D] :=
  (Law.uniform (N → D → K)).mean fun P =>
    (decoder w ν eval A S t P (syndromeMatrix P Z)).w (some Z)

def goodRate (t : ℕ) (Z : N → L → K) (H : J → L → K)
    (D : Type) [Fintype D] [DecidableEq D] (χ : N → J) :=
  (Law.uniform (N → D → K)).mean fun P =>
    if NoRelation K P (2*Fintype.card J) then matchedValue w ν eval A S t P Z H χ else 0

theorem conditional_average (e : Arrangement J O N) (H : J → L → K) (Z : N → L → K)
    (hz : (active Z).card = Fintype.card J) :
    (99/100) * (conditionedColors e).mean (fun χ =>
      goodRate w ν eval A S t Z (H ∘ (matching e χ).symm) D χ) ≤
      decoderRate w ν eval A S t Z D := by
  unfold goodRate decoderRate
  rw [Law.mean_comm,← Law.mean_smul]
  apply Law.mean_mono
  intro P
  by_cases hp : NoRelation K P (2*Fintype.card J)
  · simp only [if_pos hp]
    exact conditional_success w ν eval A S e H P Z hz hp
  simp only [if_neg hp,Law.mean_const,mul_zero]
  exact Law.nonneg _ _

end Juntas.Decoding
