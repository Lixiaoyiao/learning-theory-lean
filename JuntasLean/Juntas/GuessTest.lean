import Juntas.Ordinary
import Juntas.UnionTest

/-! Combining d⁵+1 guesses on the original d³ samples. Conditional
independence is used only for the auxiliary randomness within a guess. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE
open Gaussian

variable {B C H q d J : ℕ} [NeZero q] {U : ℝ} (hu : 0 < U)
    (m : Moduli B C H q) (hd : 2 ≤ d)
    {g : (Fin J → Row (Fin d) q) → ℝ} (hg : Test g)

def perGuess (hd : 2 ≤ d) (g : (Fin J → Row (Fin d) q) → ℝ)
    (t : Guess d) (D : SourceLength d → Row (Fin d) q) :=
  ((reuseSampler hd t D).iid J).mean g

def anyGuess (hd : 2 ≤ d) (g : (Fin J → Row (Fin d) q) → ℝ) :=
  orTest (perGuess hd g)

include hg in
theorem perGuess_test (t : Guess d) : Test (perGuess hd g t) := fun _ => Law.test_mean _ hg

include hg in
theorem anyGuess_test : Test (anyGuess hd g) := orTest_valid (perGuess_test hd hg)

include hg m in
theorem no_guess {δ : ℝ} (hn : ((Law.uniform _).iid J).mean g ≤ δ) :
    (Law.uniform _).mean (anyGuess hd g) ≤
      ((d^5+1:ℕ):ℝ) * (δ+J*nullLoss d q) := by
  have ht (t : Guess d) : (Law.uniform _).mean (perGuess hd g t) ≤ δ+J*nullLoss d q := by
    have he := (reuse_null hd m t J) g hg
    rw [Law.mean_bind,abs_le] at he
    unfold perGuess
    linarith only [he.2,hn]
  simpa [Guess,anyGuess] using orTest_mean _ (perGuess_test hd hg) ht

include hg m in
theorem good_guess (s : Fin d → ZMod q) {δ : ℝ}
    (hp : 1-δ ≤ ((ordinary s (wrap (sigma_pos hd) q)).iid J).mean g)
    (e : SourceLength d → Small d) :
    1-δ-J*plantLoss d q ≤ (Law.uniform (SourceLength d → Fin d → ZMod q)).mean
      (fun A => anyGuess hd g (publicSource (fun j => (e j).val) s A)) := by
  let u := fun j => (e j).val
  have h : ∀ j, (u j).natAbs ≤ d := fun j => small_bound (e j)
  let t := correctGuess u h
  have he := (reuse_planted hd m u h s J) g hg
  rw [Law.mean_bind,abs_le] at he
  refine le_trans (b := (Law.uniform (SourceLength d → Fin d → ZMod q)).mean
    (fun A => perGuess hd g t (publicSource u s A))) ?_ ?_
  · unfold perGuess t
    linarith only [he.1,hp]
  exact Law.mean_mono _ fun _ => orTest_lower (perGuess_test hd hg) t _

include hg m in
theorem some_guess (hU : 1 ≤ U) (s : Fin d → ZMod q) {δ : ℝ}
    (hp : 1-δ ≤ ((ordinary s (wrap (sigma_pos hd) q)).iid J).mean g) :
    1-δ-J*plantLoss d q - (d:ℝ)^3 * cutLoss U d ≤
      (equations (SourceLength d) s (wrap hu q)).mean (anyGuess hd g) := by
  have he := (source_clip (M := SourceLength d) hu hU s d) _ (anyGuess_test hd hg)
  rw [abs_le,boundedSource,Law.mean_bind] at he
  have hl : 1-δ-J*plantLoss d q ≤ (boundedSource hu (SourceLength d) s d).mean (anyGuess hd g) := by
    rw [boundedSource,Law.mean_bind]
    refine le_trans (le_of_eq (Law.mean_const (iidColumns (SourceLength d) (clipped hu d)) _).symm)
      (Law.mean_mono _ ?_)
    intro e
    rw [Law.mean_map]
    exact good_guess m hd hg s hp e
  rw [boundedSource,Law.mean_bind] at hl
  simp only [SourceLength,Fintype.card_fin,Nat.cast_pow] at he
  linarith only [he.1,hl]

end Juntas.LWE
