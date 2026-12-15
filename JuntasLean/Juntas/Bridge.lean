import Juntas.Extra
import Juntas.Hybrids

/-! The matrix bridge in Lemma 18. A weight-k secret is drawn once
per experiment. The row replacement uses a single challenge row. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas

def postBatch {X Y : Type} [Fintype Y] {m : ℕ} (K : X → Law Y) (g : (Fin m → Y) → ℝ)
    (z : Fin m → X) := (Law.piLaw fun i => K (z i)).mean g

theorem post_test {X Y : Type} [Fintype Y] {m : ℕ} (K : X → Law Y)
    {g : (Fin m → Y) → ℝ} (hg : Test g) : Test (postBatch K g) :=
  fun _ => Law.test_mean _ hg

theorem post_mean {X Y : Type} [Fintype X] [Fintype Y] {m : ℕ} (p : Law X)
    (K : X → Law Y) (g : (Fin m → Y) → ℝ) :
    (p.iid m).mean (postBatch K g) = ((p.bind K).iid m).mean g := by
  rw [Law.iid_bind,Law.mean_bind]; rfl

namespace LWE
open Gaussian
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {q : ℕ} [NeZero q] {k : ℕ} [Nonempty (Weight J k)] {U : ℝ} (hu : 0 < U)
    (hk : 0 < k) {m : ℕ}

def entropyLoss (q d N k : ℕ) := Real.sqrt ((q:ℝ)^d / N.choose k) / 2

theorem weight_count (J : Type) [Fintype J] (k : ℕ) :
    Fintype.card (Weight J k) = (Fintype.card J).choose k := by
  unfold Weight
  rw [Fintype.card_coe,card_powersetCard,card_univ]

theorem hide_column (f : Rows (I → ZMod q) J → ℝ) (hf : Test f) (k : ℕ)
    [Nonempty (Weight J k)] :
    |(Law.uniform (Rows (I → ZMod q) J)).mean (fun A =>
        (Law.uniform (Weight J k)).mean fun S => f (completed A.1 S.val)) -
      (Law.uniform _).mean f| ≤ entropyLoss q (Fintype.card I) (Fintype.card J) k := by
  let F (A : J → I → ZMod q) (S : Weight J k) := ∑ j ∈ S.val, A j
  have hh := hash_uniform (Law.uniform _) F
    (fun s t hn => (subset_collision (G := I → ZMod q)
      (show s.val ≠ t.val from fun h => hn (Subtype.ext h))).le)
    (fun A y => f (A,y)) (fun _ _ => hf _)
  simp only [Law.mean_map,Fintype.card_fun,ZMod.card,Nat.cast_pow,weight_count] at hh
  rw [← Law.uniform_prod,Law.mean_prodLaw,Law.mean_prodLaw]
  simp only [Law.mean_const]
  exact hh

abbrev Public (I J : Type) (q : ℕ) := Rows (I → ZMod q) J
abbrev Response (J : Type) (q : ℕ) := Rows (ZMod q) J

def branchA (k : ℕ) [Nonempty (Weight J k)] (g : (Fin m → Response J q) → ℝ)
    (z : Fin m → Response J q) :=
  (Law.uniform (Weight J k)).mean (fun S => postBatch (splitRow (wrap hu q) S.val) g z)

def branchB (g : (Fin m → Response J q) → ℝ) :=
  postBatch (extraNoise hu hk q J).addNoise g

def matrixGap (d N q k m : ℕ) (U : ℝ) :=
  m*(N*cost U) + entropyLoss q d N k + m*(N*cost U + cost U)

def sparseAdv (k : ℕ) [Nonempty (Weight J k)] (g : (Fin m → Response J q) → ℝ) :=
  (Law.uniform (Weight J k)).mean (fun S =>
    ((sparse (wrap hu q) S.val).iid m).mean g) -
  ((Law.uniform _).iid m).mean g

omit [Nonempty (Weight J k)] in
theorem row_bridge (hU : 6 ≤ U) {g : (Fin m → Response J q) → ℝ} (hg : Test g)
    (A : Public I J q) (S : Weight J k) :
    |((lweChallenge (wrap hu q) A).iid m).mean (postBatch (splitRow (wrap hu q) S.val) g) -
      ((secretMatrix (completed A.1 S.val) (independent hu q J k)).iid m).mean g| ≤
      m*(Fintype.card J * cost U) := by
  rw [post_mean]
  have he := planted_split_close hu hU A S.val
  have hh : S.val.card = k := (mem_powersetCard.mp S.property).2
  rw [hh] at he
  exact he.iid m _ hg

theorem matrix_bridge (hU : 6 ≤ U) {g : (Fin m → Response J q) → ℝ} (hg : Test g) :
    |multiMean (Law.uniform (Public I J q)) (lweChallenge (wrap hu q)) (fun _ => branchA hu k g) -
    multiMean (Law.uniform (Public I J q)) (lweChallenge (wrap hu q)) (fun _ => branchB hu hk g)| ≤
    matrixGap (Fintype.card I) (Fintype.card J) q k m U := by
  let f (A : Public I J q) := ((secretMatrix A (independent hu q J k)).iid m).mean g
  have he := hide_column f (fun _ => Law.test_mean _ hg) k
  refine le_trans (abs_sub_le _ ((Law.uniform _).mean f) _) (add_le_add ?_ ?_)
  · refine le_trans (abs_sub_le _ _ _) (add_le_add ?_ he)
    apply Law.mean_abs_diff
    intro A
    unfold branchA
    rw [Law.mean_comm]
    apply Law.mean_abs_diff
    exact fun s => row_bridge hu hU hg A s
  apply Law.mean_abs_diff
  intro A
  rw [branchB,post_mean,abs_sub_comm]
  exact (planted_extra_close hu hk hU A).iid m _ hg

end LWE
end Juntas
