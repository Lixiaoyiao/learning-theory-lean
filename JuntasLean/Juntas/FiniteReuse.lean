import Juntas.FiniteNoise
import Juntas.PerturbHybrid

/-! No ideal auxiliary Gaussian occurs in finiteAny. The d³ entries
are the challenge, and a fresh bounded tape is used at each call. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE
open Gaussian
variable {d J q : ℕ} [NeZero q]

def finiteCompress (t : Guess d) (z : SourceLength d → Row (Fin d) q) :=
  ((iidColumns (SourceLength d) (auxiliary d q ((d:ℚ)^4))).prodLaw
    (auxiliary d q ((d:ℚ)^14-t.val*(d:ℚ)^4))).map
      fun x => applyRows z x.1 + (0,x.2)

def finiteReuseLoss (d J : ℕ) :=
  (d^5+1:ℕ) * (J*(((d:ℝ)^3+1)*auxLoss d))

def finiteOne (g : (Fin J → Row (Fin d) q) → ℝ) (t : Guess d)
    (z : SourceLength d → Row (Fin d) q) := ((finiteCompress t z).iid J).mean g

def finiteAny (g : (Fin J → Row (Fin d) q) → ℝ) := orTest (finiteOne g)

theorem finite_compression (hd : 2 ≤ d) (t : Guess d) (z : SourceLength d → Row (Fin d) q) :
    Close (((d:ℝ)^3+1)*auxLoss d) (reuseSampler hd t z) (finiteCompress t z) := by
  have h := Law.pi_close (J := SourceLength d)
    (μ := fun _ => wrap (tau_pos hd) q) (ν := fun _ => auxiliary d q ((d:ℚ)^4))
    (fun _ => short_close hd)
  rw [Fintype.card_fin,Nat.cast_pow] at h
  rw [add_mul,one_mul]
  exact (h.product (correction_close hd t)).map (fun x => applyRows z x.1 + (0,x.2))

variable {g : (Fin J → Row (Fin d) q) → ℝ} (hg : Test g)
include hg

theorem finiteOne_test (t : Guess d) : Test (finiteOne g t) :=
  fun _ => Law.test_mean _ hg

theorem finiteAny_test : Test (finiteAny g) := orTest_valid (finiteOne_test hg)

theorem finite_reuse_close (hd : 2 ≤ d) (z : SourceLength d → Row (Fin d) q) :
    |anyGuess hd g z - finiteAny g z| ≤ finiteReuseLoss d J := by
  have he (t : Guess d) (z) :
      |perGuess hd g t z - finiteOne g t z| ≤ J*(((d:ℝ)^3+1)*auxLoss d) :=
    ((finite_compression hd t z).iid J) _ hg
  simpa only [finiteReuseLoss,Fintype.card_fin,anyGuess,finiteAny] using
    or_near (Guess d) (perGuess_test hd hg) (finiteOne_test hg) he z

variable {B C H : ℕ} (M : Moduli B C H q) (hd : 2 ≤ d) {U : ℝ} (hu : 0 < U)
include M hd

theorem finite_guesses {δ : ℝ}
    (hU : 1 ≤ U)
    (hn : ((Law.uniform _).iid J).mean g ≤ δ)
    (hp : ∀ s, 1-δ ≤ ((ordinary s (wrap (sigma_pos hd) q)).iid J).mean g) :
    Distinguishes d q (wrap hu q)
      (1 - (δ + J*plantLoss d q + (d:ℝ)^3*cutLoss U d +
        (d^5+1:ℕ)*(δ+J*nullLoss d q)) - 2*finiteReuseLoss d J) (finiteAny g) := by
  refine ⟨finiteAny_test hg,fun s => ?_⟩
  have hi := some_guess hu M hd hg hU s (hp s)
  have hj := no_guess M hd hg hn
  have hl := (abs_le.mp ((equations (SourceLength d) s (wrap hu q)).mean_abs_diff
    (finite_reuse_close hg hd))).2
  have hr := (abs_le.mp ((Law.uniform _).mean_abs_diff (finite_reuse_close hg hd))).1
  linarith only [hi,hj,hl,hr]

end Juntas.LWE
