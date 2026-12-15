import Juntas.Unfiltered
import Juntas.DrawView

/-! Only one matching guess is needed in the LPN distinguisher.
Its target, support and matching colors are simulated internally. -/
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
  {S : TableBook h₀ h₁ c J L}

    [Nonempty J] [NeZero m] {b : ℕ}
    (hη : η < 1/2) (W : Kit S b) (T : SignKit h₀ h₁ hη b)
    (hd : Fintype.card D = d + 512*Fintype.card J)
    (hp : Fintype.card O * 512 ≤ d^2)
    (e : Arrangement J O N) (H : J → L → K)

def Kit.corner (j t : ℕ) (χ : N → J) : LpnDecision d :=
  if hs : Separated c (systematic H) then
    W.viewTest hη (reorder e (matching e χ)) χ T (separated_permute H c (matching e χ) hs) hd hp
      (scoreBranch c w ν eval A J t (place e H) (D := D)) j
  else fun _ _ => 0

theorem corner_valid (j t : ℕ) (χ : N → J) (R : LpnMap d) :
    Test (W.corner w ν eval A hη T hd hp e H j t χ R) := by
  unfold Kit.corner
  split
  · exact view_valid _ _ _ _ _ _ _ _ _ (fun _ => score_valid c w ν eval A _ _) _ _
  exact fun _ => ⟨le_rfl,zero_le_one⟩

def reducedFloor (K N D : Type) [Fintype K] [Fintype N] [Fintype D] [DecidableEq D]
    (k d m n j : ℕ) (price : ℝ) :=
  66/100 - 2*rankRisk K N D k - 1/2^d - viewPenalty m n j * price

theorem matched_rate (j : ℕ) (hs : Separated c (systematic H)) (hz : NonzeroRows H)
    (hl : LearnsPrecise ν eval A (relevantCount J L))
    (ht : ProbeCap (Fintype.card α) (relevantCount J L) t)
    (χ : N → J) (hχ : colorsGood e χ) :
    reducedFloor K N D (Fintype.card J) d m (Fintype.card O) j (lpnPrice c O h₀ h₁ hη m) +
      lpnGap (binaryNoise η h₀ h₁ _) (W.corner w ν eval A hη T hd hp e H j t χ) *
      lpnPrice c O h₀ h₁ hη m ≤
    goodRate w ν eval A S t (place e H) (H ∘ (matching e χ).symm) D χ := by
  let s := matching e χ
  have ha : Aligned (reorder e s) χ := by
    unfold s matching
    rw [dif_pos hχ]
    exact (good_reorder e hχ).choose_spec
  have h₁ := unfiltered (D := D) w ν eval A S (reorder e s) (H ∘ s.symm) χ
    (separated_permute H c s hs) (fun i => hz (s.symm i)) hl ht
  rw [place_reorder] at h₁
  have h₂ := view_gap hη (reorder e s) χ W T (separated_permute H c s hs) hd hp
    (scoreBranch c w ν eval A J t (place e H) (D := D)) ha
    (fun _ => score_valid c w ν eval A _ _) j
  rw [Kit.corner,dif_pos hs]
  unfold reducedFloor
  unfold s at h₁ h₂
  linarith only [h₁,(abs_le.mp h₂).1]

end Juntas.Decoding
