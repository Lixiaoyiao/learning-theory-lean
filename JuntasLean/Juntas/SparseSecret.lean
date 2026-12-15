import Juntas.Bridge

/-! Lemma 18: one use of a transposed (N+1)-sample LWE challenge.
All losses are explicit including the price for the common secret. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE
open Gaussian
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {q : ℕ} [NeZero q] {k : ℕ} [Nonempty (Weight J k)] {U : ℝ} (hu : 0 < U)
    (hk : 0 < k) {m : ℕ}

def randomResponse (_ : Public I J q) := Law.uniform (Response J q)
def rowTest (I : Type) [Fintype I] [DecidableEq I] (g : (Fin m → Response J q) → ℝ) :=
  twoBranches (lweChallenge (I := I) (wrap hu q)) randomResponse
    (fun _ => branchA hu k g) (fun _ => branchB hu hk g)

theorem rowTest_test {g : (Fin m → Response J q) → ℝ} (hg : Test g) (hm : 0 < m)
    (A : Public I J q) : Test (rowTest hu hk I g A) := by
  refine twoBranches_test _ _ ?_ ?_ hm _
  · intro _ _
    exact Law.test_mean _ fun _ => post_test _ hg _
  intro _
  exact post_test _ hg

theorem nullA (g : (Fin m → Response J q) → ℝ) :
    ((Law.uniform _).iid m).mean (branchA hu k g) =
    (Law.uniform (Weight J k)).mean (fun S => ((sparse (wrap hu q) S.val).iid m).mean g) := by
  unfold branchA
  rw [Law.mean_comm]
  apply congrArg (Law.uniform (Weight J k)).mean
  funext S
  rw [post_mean,null_split]

omit [Nonempty (Weight J k)] in
theorem nullB (g : (Fin m → Response J q) → ℝ) :
    ((Law.uniform _).iid m).mean (branchB hu hk g) = ((Law.uniform _).iid m).mean g := by
  rw [branchB,post_mean,show (Law.uniform _).bind (extraNoise hu hk q J).addNoise =
    Law.uniform _ from Law.plus_uniform _]

theorem sparse_secret_reduction (hU : 6 ≤ U) (hm : 0 < m)
    {g : (Fin m → Response J q) → ℝ} (hg : Test g) :
    (sparseAdv hu k g - matrixGap (Fintype.card I) (Fintype.card J) q k m U) / (2*m)
      ≤ advantage (Law.uniform (Public I J q)) (lweChallenge (wrap hu q))
        randomResponse (rowTest hu hk I g) := by
  rw [rowTest,twoBranches_gap _ _ _ _ _ hm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh := (abs_le.mp (matrix_bridge (I := I) hu hk hU hg)).2
  unfold multiMean randomResponse sparseAdv
  simp only [Law.mean_const,nullA,nullB]
  unfold multiMean at hh
  linarith only [hh]

theorem sparse_constant (hU : 6 ≤ U) (hm : 0 < m)
    {g : (Fin m → Response J q) → ℝ} (hg : Test g)
    (hγ : 1/2 ≤ sparseAdv hu k g)
    (he : matrixGap (Fintype.card I) (Fintype.card J) q k m U ≤ 1/10) :
    1/(5*m) ≤ advantage (Law.uniform (Public I J q)) (lweChallenge (wrap hu q))
      randomResponse (rowTest hu hk I g) := by
  refine le_trans ?_ (sparse_secret_reduction hu hk hU hm hg)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [show 0 < (m:ℝ) by positivity]

end Juntas.LWE
