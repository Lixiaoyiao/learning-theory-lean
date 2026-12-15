import Juntas.PerturbHybrid

/-! The transposed challenge test parameterized by its four finite
sampling tables. The ideal challenge distribution is held fixed; the
internal tables may all be perturbed. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas

variable {X : Type} [Fintype X] {m : ℕ}

def spliceAt (ρ : Law (Fin m)) (P N : Law X) (g : (Fin m → X) → ℝ) (x : X) :=
  ρ.mean fun i => challengeAt P N g i x

theorem spliceAt_test (ρ : Law (Fin m)) (P N : Law X) {g : (Fin m → X) → ℝ} (hg : Test g) :
    Test (spliceAt ρ P N g) := fun _ =>
  Law.test_mean _ fun _ => Law.test_mean _ fun _ => hg _

theorem spliceAt_near [Nonempty (Fin m)] {P P' : Law X} {δ ε α : ℝ}
    (hd : 0 ≤ δ) (hP : Close δ P P') (N : Law X)
    {ρ : Law (Fin m)} (hρ : Close α (Law.uniform _) ρ)
    {g g' : (Fin m → X) → ℝ} (hg : Test g) (hg' : Test g')
    (he : ∀ z, |g z-g' z| ≤ ε) (x : X) :
    |oneRow P N g x - spliceAt ρ P' N g' x| ≤ m*δ+ε+α := by
  have hm : 0 < m := by simpa using Fintype.card_pos (α := Fin m)
  refine le_trans (abs_sub_le _ (oneRow P' N g' x) _) (add_le_add
    (oneRow_near hP hd N hg he hm x) ?_)
  rw [oneRow,← Law.mean_uniform]
  exact hρ _ fun _ => Law.test_mean _ fun _ => hg' _

namespace LWE
open Gaussian
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {q k : ℕ} [NeZero q]

structure Options (J : Type) [Fintype J] (q m k : ℕ) [NeZero q] where
  main : Law (ZMod q)
  extra : Law (ZMod q)
  weight : Law (Weight J k)
  index : Law (Fin m)

namespace Options
variable (R : Options J q m k) (g : (Fin m → Response J q) → ℝ)

def first (z : Fin m → Response J q) :=
  R.weight.mean fun S => postBatch (splitRow R.main S.val) g z

def second := postBatch ((iidColumns J R.main).prodLaw R.extra).addNoise g

def run (A : Public I J q) (x : Response J q) :=
  let splice := spliceAt R.index (lweChallenge R.main A) (Law.uniform _)
  (1 - splice (R.first g) x + splice (R.second g) x) / 2

variable {g} (hg : Test g)
include hg

theorem first_test : Test (R.first g) :=
  fun _ => Law.test_mean _ fun _ => post_test _ hg _

theorem run_test (A : Public I J q) : Test (R.run g A) := by
  intro x
  obtain ⟨ha,hb⟩ := spliceAt_test R.index (lweChallenge R.main A) (Law.uniform _) (R.first_test hg) x
  obtain ⟨hc,hd⟩ := spliceAt_test R.index (lweChallenge R.main A) (Law.uniform _)
    (show Test (R.second g) from post_test _ hg) x
  unfold run
  dsimp only
  constructor <;> linarith

variable [Nonempty (Weight J k)] [Nonempty (Fin m)]
    {δ α U : ℝ} (hu : 0 < U) (hk : 0 < k)
    (hd : 0 ≤ δ) (ha : 0 ≤ α)
    (h₁ : Close δ (wrap hu q) R.main)
    (h₂ : Close δ (wrap (extra_pos hu hk) q) R.extra)
    (hw : Close α (Law.uniform _) R.weight)
    (hi : Close α (Law.uniform _) R.index)
include hu hk hd ha h₁ h₂ hw hi

theorem close (A : Public I J q) (x : Response J q) :
    |rowTest hu hk I g A x - R.run g A x| ≤ 2*m*((Fintype.card J+1:ℝ)*δ)+2*α := by
  let e := (Fintype.card J+1:ℝ)*δ
  have he : 0 ≤ e := by unfold e; positivity
  have hc := (Law.pi_close (J := J) (μ := fun _ => wrap hu q) (ν := fun _ => R.main)
    (fun _ => h₁))
  have hσ : Close e (sourceNoise J (wrap hu q)) (sourceNoise J R.main) := by
    unfold e
    rw [add_mul,one_mul]
    exact hc.product h₁
  have hb : Close e (extraNoise hu hk q J) ((iidColumns J R.main).prodLaw R.extra) := by
    unfold e
    rw [add_mul,one_mul]
    exact hc.product h₂
  have ht : Test (branchA hu k g) := fun _ => Law.test_mean _ fun _ => post_test _ hg _
  have hx (z) : |branchA hu k g z - R.first g z| ≤ m*e+α := by
    let f (S : Weight J k) := postBatch (splitRow R.main S.val) g z
    refine le_trans (abs_sub_le _ ((Law.uniform _).mean f) _) (add_le_add ?_ ?_)
    · exact Law.mean_abs_diff _ (fun S => post_near
        (K := splitRow (wrap hu q) S.val) (K' := splitRow R.main S.val)
        (fun y => hσ.map (splitPoint S.val y.1)) hg z)
    exact hw f (fun _ => post_test _ hg _)
  have hy (z) : |branchB hu hk g z - R.second g z| ≤ m*e :=
    post_near (K := (extraNoise hu hk q J).addNoise)
      (K' := ((iidColumns J R.main).prodLaw R.extra).addNoise)
      (fun y => hb.map (fun a => y + a)) hg z
  have hA := secret_close A hσ
  have hL := abs_le.mp (spliceAt_near he hA (Law.uniform _) hi ht (R.first_test hg) hx x)
  have hR := abs_le.mp (spliceAt_near he hA (Law.uniform _) hi
    (show Test (branchB hu hk g) from post_test _ hg)
    (show Test (R.second g) from post_test _ hg) hy x)
  unfold rowTest twoBranches run randomResponse lweChallenge
  dsimp only
  rw [abs_le]
  unfold e at *
  simp only [Response] at *
  constructor <;> linarith only [hL.1,hL.2,hR.1,hR.2,ha]

end Options
end LWE
end Juntas
