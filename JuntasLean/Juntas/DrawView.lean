import Juntas.SamplerKit
import Juntas.SignSample
import Juntas.SupportDraw
import Juntas.CappedRank
import Juntas.CorrectBranch

/-! Explicit shortening of the standard length-d² LPN response.
All rational choices internal to the hybrid use bounded coin tapes. -/
noncomputable section
open Finset Module
open scoped Classical
namespace Juntas.Decoding

variable {K N L J O D : Type} [Field K] [Module F2 K] [Fintype K] [DecidableEq K]
    [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
    [Fintype O] [DecidableEq O] [Fintype N] [DecidableEq N]
    [Fintype D] [DecidableEq D] {d M : ℕ}
    {η : ℝ} {h₀ : 0 ≤ η} {h₁ : η ≤ 1} (hη : η < 1/2)
    {c : Codec K} {H : J → L → K} {S : TableBook h₀ h₁ c J L}
    (e : Arrangement J O N) (χ : N → J)

variable [Nonempty J] [NeZero M] {b : ℕ}
    (W : Kit S b) (T : SignKit h₀ h₁ hη b)
    (hs : Separated c (systematic H))
    (hd : Fintype.card D = d + 512*Fintype.card J)
    (hp : Fintype.card O * 512 ≤ d^2)
    (g : (N → D → K) → (Fin M → Example (Input K N L)) → ℝ)

def Kit.helper (W : Kit S b) (H : J → L → K)
    (hs : Separated c (systematic H)) (j : ℕ) :=
  ((W.prior H hs).output j).prodLaw (allNoise h₀ h₁ _ : Law (J ⊕ L → Word))

omit [Module F2 K] in
theorem helper_close (j : ℕ) :
    Close (1/(2:ℝ)^j) (S H hs).aux (W.helper H hs j) := by
  intro f hf
  rw [Scheme.aux,Kit.helper,Law.mean_prodLaw,Law.mean_prodLaw]
  exact (W.prior H hs).accurate j |>.symm _ (fun _ => Law.test_mean _ fun _ => hf _)

def Kit.viewTest (j : ℕ) : LpnDecision d :=
  let layout := Classical.choice (crop_exists O hp)
  let P := crop c layout
  fun A z => cappedRank (fieldCorrection c O h₀ h₁ hη)
    (W.helper H hs j) ((S H hs).changeRest χ e) ((S H hs).output e)
    (fun C B => g ((binSplit e D K).symm (C,B))) (code_rank c hd)
    (drawSign c hη T O j) (Sampling.draw M j) (P.comp A) (P z)

theorem view_valid (hg : ∀ A, Test (g A)) (j : ℕ) (A) :
    Test (W.viewTest hη e χ T hs hd hp g j A) :=
  fun _ => rank_valid _ _ _ _ _ _ (fun _ _ => hg _) _ _ _ _

def viewPenalty (M n j : ℕ) :=
  hybridPenalty M (1/(2:ℝ)^j) (n * (1/2^j)) (1/2^j)

theorem view_gap (hχ : Aligned e χ) (hg : ∀ A, Test (g A)) (j : ℕ) :
    |viewGap (S H hs) e χ g - lpnGap (binaryNoise η h₀ h₁ _)
      (W.viewTest hη e χ T hs hd hp g j) * lpnPrice c O h₀ h₁ hη M| ≤
      1/(2:ℝ)^d + viewPenalty M (Fintype.card O) j * lpnPrice c O h₀ h₁ hη M := by
  let P := crop c (Classical.choice (crop_exists O hp))
  have hh := capped_gap (fieldCorrection c O h₀ h₁ hη)
    ((S H hs).changeRest χ e) ((S H hs).output e)
    (fun C B => g ((binSplit e D K).symm (C,B))) (code_rank c hd)
    (helper_close W hs j) (draw_sign_close c hη T O j).symm
    (Sampling.draw_close M j) (fun _ _ => hg _) (NeZero.pos M)
  unfold Kit.viewTest
  dsimp only
  rw [project_lpn P (crop_surj c _),show (binaryNoise η h₀ h₁ _).map P =
    fieldNoise c h₀ h₁ O from crop_error c _ h₀ h₁,split_gap _ e χ hχ]
  simpa only [Bin,Module.finrank_pi,Fintype.card_fin,viewPenalty,lpnPrice] using hh

end Juntas.Decoding
