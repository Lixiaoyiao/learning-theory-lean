import Juntas.AffineRows
import Juntas.Stages
import Juntas.Extractor
import Juntas.UniversalSum
import Juntas.SparseWitness

/-! The two LWE row transformations. A transposed challenge consists
of a public list of N+1 columns and one response per column. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE
variable {I J R : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [CommRing R] [Fintype R]

def dot (s a : I → R) : R := ∑ i, s i * a i

omit [DecidableEq I] [Fintype R] [Fintype J] [DecidableEq J] in
theorem dot_sum (s : I → R) (A : J → I → R) (S : Finset J) :
    dot s (∑ j ∈ S, A j) = ∑ j ∈ S, dot s (A j) := by
  simp only [dot,sum_apply,mul_sum]
  rw [sum_comm]

def signal (A : Rows (I → R) J) (s : I → R) : Rows R J :=
  (fun j => dot s (A.1 j),dot s A.2)

def secretMatrix (A : Rows (I → R) J) (μ : Law (Rows R J)) : Law (Rows R J) :=
  (Law.uniform (I → R)).bind fun s => μ.map fun e => signal A s + e

def iidColumns (J : Type) [Fintype J] [DecidableEq J] (ν : Law R) :=
  Law.piLaw (fun _ : J => ν)

def sourceNoise (J : Type) [Fintype J] [DecidableEq J] (ν : Law R) :=
  (iidColumns J ν).prodLaw ν

def lweChallenge (ν : Law R) (A : Rows (I → R) J) :=
  secretMatrix A (sourceNoise J ν)

def completed (A : J → I → R) (S : Finset J) : Rows (I → R) J :=
  (A,∑ j ∈ S, A j)

def splitPoint (S : Finset J) (v : J → R) (z : Rows R J) : Rows R J :=
  (v + z.1, (∑ j ∈ S, (v j-z.1 j)) + z.2)

def splitRow (ν : Law R) (S : Finset J) (p : Rows R J) :=
  (sourceNoise J ν).map (splitPoint S p.1)

def errorFrom (S : Finset J) (z : Rows R J) := z.2 - 2 * ∑ j ∈ S, z.1 j

def sparseNoise (ν : Law R) (S : Finset J) :=
  (sourceNoise J ν).map (errorFrom S)

def sparse (ν : Law R) (S : Finset J) := noisyRows (sparseNoise ν S) id S

omit [Fintype J] [DecidableEq J] [Fintype R] in
theorem split_relation (S : Finset J) (v : J → R) (z : Rows R J) :
    splitPoint S v z = (v+z.1, (∑ j ∈ S, (v+z.1) j) + errorFrom S z) := by
  refine Prod.ext rfl ?_
  simp only [splitPoint,errorFrom,Pi.add_apply,sum_sub_distrib,sum_add_distrib]
  ring

theorem null_split (ν : Law R) (S : Finset J) :
    (Law.uniform (Rows R J)).bind (splitRow ν S) = sparse ν S := by
  apply Law.ext_mean
  intro g
  rw [Law.mean_bind]
  simp only [splitRow,Law.mean_map]
  rw [Law.mean_comm]
  simp only [sparse,noisyRows,sparseNoise,Law.mean_bind,Law.mean_map]
  apply congrArg (sourceNoise J ν).mean
  funext z
  rw [← Law.uniform_prod,Law.mean_prodLaw]
  simp only [Law.mean_const,Law.mean_uniform]
  apply avg_equiv (Equiv.addRight z.1)
  intro x
  rw [split_relation]
  rfl

theorem secret_close (A : Rows (I → R) J) {μ ν : Law (Rows R J)} {ε : ℝ}
    (he : Close ε μ ν) : Close ε (secretMatrix A μ) (secretMatrix A ν) :=
  Close.under _ fun _ => he.map _

variable {q : ℕ} [NeZero q] {U : ℝ} (hu : 0 < U)

open Gaussian
theorem planted_split (A : Rows (I → ZMod q) J) (S : Finset J) :
    (lweChallenge (wrap hu q) A).bind (splitRow (wrap hu q) S) =
      secretMatrix (completed A.1 S) (splitNoise hu q S) := by
  let P := iidColumns J (wrap hu q)
  apply Law.ext_mean
  intro g
  simp only [lweChallenge,secretMatrix,Law.mean_bind,Law.mean_map,sourceNoise,splitRow,
    splitNoise,Law.mean_prodLaw,Prod.fst_add,Law.mean_const]
  apply congrArg (Law.uniform (I → ZMod q)).mean
  funext s
  apply congrArg P.mean
  funext e
  apply congrArg P.mean
  funext u
  apply congrArg (wrap hu q).mean
  funext h
  apply congrArg g
  apply Prod.ext
  · funext j
    simp [signal,completed,splitPoint,add_assoc]
  simp only [signal,completed,splitPoint,Prod.snd_add,Pi.add_apply,
    sum_add_distrib,sum_sub_distrib,dot_sum]
  abel

theorem planted_split_close (hU : 6 ≤ U) (A : Rows (I → ZMod q) J) (S : Finset J) :
    Close (Fintype.card J * cost U)
      ((lweChallenge (wrap hu q) A).bind (splitRow (wrap hu q) S))
      (secretMatrix (completed A.1 S) (independent hu q J S.card)) := by
  rw [planted_split]
  exact secret_close _ (split_noise_distance hu hU _)

end Juntas.LWE
