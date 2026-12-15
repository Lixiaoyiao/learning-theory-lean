import Juntas.Confidence
import Juntas.GuessTest

/-! Composing the transposed matrix test, fresh secret shifts, and all
guesses of the small-error norm. The resulting test observes d³ rows. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE
open Gaussian
variable {B C H q d t k m : ℕ} [NeZero q] {J : Type} [Fintype J] [DecidableEq J]
    [Nonempty (Weight J k)] {U : ℝ} (hu : 0 < U)
    (moduli : Moduli B C H q) (hd : 2 ≤ d) (hk : 0 < k)

def totalLoss (d q N m t : ℕ) (U : ℝ) : ℝ :=
  let M := t*(N+1)
  let δ := ampLoss t (1/(10*m))
  δ + M * plantLoss d q + (d:ℝ)^3 * cutLoss U d + (d^5+1:ℕ) * (δ + M * nullLoss d q)

def Distinguishes (d q : ℕ) [NeZero q] (ν : Law (ZMod q)) (γ : ℝ)
    (D : (SourceLength d → Row (Fin d) q) → ℝ) :=
  Test D ∧ ∀ s, γ ≤ (equations (SourceLength d) s ν).mean D - (Law.uniform _).mean D

include moduli hd hk in
theorem amplify_to_source {g : (Fin m → Response J q) → ℝ} (hg : Test g)
    (hU : 1 ≤ U) (hm : 0 < m) (ht : 0 < t)
    (hgap : 1/2 ≤ sparseAdv (sigma_pos hd) k g)
    (he : matrixGap d (Fintype.card J) q k m ((d:ℝ)^14) ≤ 1/10) :
    ∃ D, Distinguishes d q (wrap hu q) (1 - totalLoss d q (Fintype.card J) m t U) D := by
  have hl : 6 ≤ (d:ℝ)^14 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (show (2:ℝ) ≤ d by exact_mod_cast hd) 14
    norm_num at hh
    linarith
  obtain ⟨D,hD,hN,hP⟩ := high_width_test (sigma_pos hd) hk hg (Fin d) hl hm hgap
    (by simpa using he) ht
  refine ⟨anyGuess hd D,anyGuess_test hd hD,fun s => ?_⟩
  have hu' := no_guess moduli hd hD hN
  have hl' := some_guess hu moduli hd hD hU s (hP s)
  unfold totalLoss
  dsimp only [batchLength] at *
  linarith only [hu',hl']

include moduli hd hk in
theorem d_cubed_gap {g : (Fin m → Response J q) → ℝ} (hg : Test g)
    (hU : 1 ≤ U) (hm : 0 < m) (ht : 0 < t)
    (hgap : 1/2 ≤ sparseAdv (sigma_pos hd) k g)
    (he : matrixGap d (Fintype.card J) q k m ((d:ℝ)^14) ≤ 1/10)
    (hδ : totalLoss d q (Fintype.card J) m t U ≤ 2/3) :
    ∃ D, Distinguishes d q (wrap hu q) (1/3) D := by
  obtain ⟨D,hD,hp⟩ := amplify_to_source hu moduli hd hk hg hU hm ht hgap he
  exact ⟨D,hD,fun s => le_trans (by linarith) (hp s)⟩

end Juntas.LWE
