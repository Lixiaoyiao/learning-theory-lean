import Juntas.Corner
import Juntas.LpnSampling

/-! A lower bound on the success of the decoder in terms of the
gap of one specific test, averaged over all simulated secrets. -/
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

def Kit.experiment (j t : ℕ) (x : Secrets K J O N L) :=
  W.corner w ν eval A hη T hd hp x.1 x.2.1 j t x.2.2

theorem experiment_valid (j t : ℕ) (x : Secrets K J O N L) (R : LpnMap d) :
    Test (W.experiment w ν eval A hη T hd hp j t x R) :=
  corner_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem aggregate_color (j : ℕ) (hs : Separated c (systematic H)) (hz : NonzeroRows H)
    (hl : LearnsPrecise ν eval A (relevantCount J L))
    (ht : ProbeCap (Fintype.card α) (relevantCount J L) t) :
    99/100 * reducedFloor K N D (Fintype.card J) d m (Fintype.card O) j (lpnPrice c O h₀ h₁ hη m)
      + (conditionedColors e).mean (fun χ => lpnGap (binaryNoise η h₀ h₁ _)
         (W.experiment w ν eval A hη T hd hp j t (e,H,χ))) *
          (99/100 * lpnPrice c O h₀ h₁ hη m) ≤ decoderRate w ν eval A S t (place e H) D := by
  let f := fun χ => goodRate w ν eval A S t (place e H) (H ∘ (matching e χ).symm) D χ
  let a := reducedFloor K N D (Fintype.card J) d m (Fintype.card O) j (lpnPrice c O h₀ h₁ hη m)
  let g := fun χ => lpnGap (binaryNoise η h₀ h₁ _)
    (W.experiment w ν eval A hη T hd hp j t (e,H,χ))
  have hh : (conditionedColors e).mean (fun χ => a+g χ * lpnPrice c O h₀ h₁ hη m) ≤
      (conditionedColors e).mean f := by
    apply Law.mean_mono_support
    intro χ hχ
    exact matched_rate w ν eval A hη W T hd hp e H j hs hz hl ht χ
      (Law.cond_pos (P := colorsGood e) (μ := Law.uniform _) (hp := color_exists e) hχ)
  rw [Law.mean_add,Law.mean_const,Law.mean_mul] at hh
  have hy := conditional_average (D := D) (t := t) w ν eval A S e H (place e H) (active_size e H hz)
  change 99/100*a + (conditionedColors e).mean g * _ ≤ _
  exact le_trans (by linarith only [hh] : _ ≤ 99/100*(conditionedColors e).mean f) hy

omit [DecidableEq K] [Module F2 K] [DecidableEq J] [Nonempty J] [NeZero m] [DecidableEq N] in
theorem floor_le (j : ℕ) :
    99/100 * reducedFloor K N D (Fintype.card J) d m (Fintype.card O) j
      (lpnPrice c O h₀ h₁ hη m) ≤ 1 := by
  have h₀' : 0 ≤ rankRisk K N D (Fintype.card J) := by unfold rankRisk; positivity
  have h₁' : 0 ≤ lpnPrice c O h₀ h₁ hη m :=
    mul_nonneg (Nat.cast_nonneg _) (Signed.mass_pos _).le
  have h₂' : 0 ≤ viewPenalty m (Fintype.card O) j := by
    unfold viewPenalty hybridPenalty; positivity
  unfold reducedFloor
  linarith only [h₀',mul_nonneg h₂' h₁',show (0:ℝ) ≤ 1/2^d by positivity]

theorem aggregate_test (j : ℕ) (ρ : Law (Arrangement J O N)) (μ : Law (J → L → K))
    (hn : ∀ H, 0 < μ.w H → NonzeroRows H)
    (hl : LearnsPrecise ν eval A (relevantCount J L))
    (ht : ProbeCap (Fintype.card α) (relevantCount J L) t) :
    99/100 * reducedFloor K N D (Fintype.card J) d m (Fintype.card O) j (lpnPrice c O h₀ h₁ hη m)
      - μ.prob (fun H => ¬Separated c (systematic H))
      + lpnGap (binaryNoise η h₀ h₁ _) (averageLpn (hidden ρ μ conditionedColors)
         (W.experiment w ν eval A hη T hd hp j t)) *
         (99/100 * lpnPrice c O h₀ h₁ hη m) ≤
      ρ.mean (fun e => μ.mean (decodeDistribution w ν eval A S e D t)) := by
  let a := 99/100 * reducedFloor K N D (Fintype.card J) d m (Fintype.card O) j
    (lpnPrice c O h₀ h₁ hη m)
  unfold averageLpn
  rw [gap_mix,hidden,Law.mean_bind,← Law.mean_mul]
  rw [← ρ.mean_const (a - μ.prob (fun H => ¬Separated c (systematic H))),← Law.mean_add]
  apply Law.mean_mono
  intro e
  dsimp only
  rw [Law.mean_bind,← Law.mean_mul]
  have hh : a - μ.prob (fun H => ¬Separated c (systematic H)) =
      μ.mean (fun H => a - @ite ℝ (¬Separated c (systematic H)) (Classical.propDecidable _) 1 0) := by
    rw [Law.mean_sub,Law.mean_const]; rfl
  rw [hh,← Law.mean_add]
  apply Law.mean_mono_support
  intro H hH
  rw [Law.mean_map]
  by_cases hs : Separated c (systematic H)
  · rw [if_neg (not_not.mpr hs),sub_zero]
    exact aggregate_color w ν eval A hη W T hd hp e H j hs (hn H hH) hl ht
  have he (χ : N → J) :
      lpnGap (binaryNoise η h₀ h₁ _) (W.experiment w ν eval A hη T hd hp j t (e,H,χ)) = 0 := by
    simp [Kit.experiment,Kit.corner,hs,lpnGap,avg_const]
  simp only [he,Law.mean_const,zero_mul,add_zero,hs,not_false_eq_true,if_true]
  refine le_trans (sub_nonpos.mpr ?_) (Law.mean_nonneg _ (fun _ => Law.nonneg _ _))
  exact floor_le _ _

end Juntas.Decoding
