import Juntas.MatrixRows

/-! Filling the enlarged public matrix with independent ordinary
noise and adding the extra response noise. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas

namespace Law
variable {X Y J : Type} [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y]
  [Fintype J] [DecidableEq J]

def addNoise (ν : Law X) (x : X) := ν.map (fun y => x+y)
def plus (μ ν : Law X) := μ.bind ν.addNoise

theorem plus_uniform (ν : Law X) : (uniform X).plus ν = uniform X := by
  apply ext_mean
  intro g
  rw [plus,mean_bind]
  simp only [addNoise,mean_map]
  rw [mean_comm]
  refine Eq.trans ?_ (ν.mean_const _)
  apply congrArg ν.mean
  funext x
  rw [mean_uniform,mean_uniform]
  exact avg_equiv (Equiv.addRight x) _ _ (fun _ => rfl)

theorem plus_prod (μ ν : Law X) (p q : Law Y) :
    (μ.prodLaw p).plus (ν.prodLaw q) = (μ.plus ν).prodLaw (p.plus q) := by
  unfold plus
  rw [prod_bind]
  apply congrArg (bind _)
  funext z
  apply ext_mean
  intro g
  simp only [addNoise,mean_map,mean_prodLaw]
  rfl

theorem plus_pi (μ ν : J → Law X) :
    (piLaw μ).plus (piLaw ν) = piLaw fun j => (μ j).plus (ν j) := by
  unfold plus
  rw [pi_bind]
  apply congrArg (bind _)
  funext x
  exact pi_map ν (fun i y => x i+y)

theorem plus_shift (μ ν : Law X) (x : X) :
    (μ.addNoise x).plus ν = (μ.plus ν).addNoise x := by
  apply ext_mean
  intro g
  simp only [plus,addNoise,mean_map,mean_bind,add_assoc]

end Law

namespace LWE
open Gaussian
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {q : ℕ} [NeZero q] {U : ℝ} (hu : 0 < U) {k : ℕ} (hk : 0 < k)

def extraWidth (U : ℝ) (k : ℕ) := (2:ℝ)*k*U

include hu hk in
theorem extra_ge : U ≤ extraWidth U k := by
  have ht : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  unfold extraWidth
  nlinarith

include hu hk in
theorem extra_pos : 0 < extraWidth U k := hu.trans_le (extra_ge hu hk)

def extraNoise (q : ℕ) [NeZero q] (J : Type) [Fintype J] [DecidableEq J] :=
  (iidColumns J (wrap hu q)).prodLaw (wrap (extra_pos hu hk) q)

include hk in
theorem extra_distance (hU : 6 ≤ U) :
    Close (Fintype.card J * cost U + cost U)
      ((sourceNoise J (wrap hu q)).plus (extraNoise hu hk q J))
      (independent hu q J k) := by
  unfold sourceNoise extraNoise independent iidColumns
  rw [Law.plus_prod,Law.plus_pi]
  apply Close.product
  · apply Law.pi_close
    intro j f hf
    simp only [Law.plus,Law.addNoise,Law.mean_bind,Law.mean_map]
    exact wrapped_unselected hu hU hf
  · intro f hf
    have he : wrap (wide_pos hu k) q = wrap (add_pos hu (extra_pos hu hk)) q := by
      congr 1; unfold wide extraWidth; ring
    rw [he]
    simp only [Law.plus,Law.addNoise,Law.mean_bind,Law.mean_map]
    exact wrapped_extra hu _ hU (extra_ge hu hk) hf

theorem planted_extra_close (hU : 6 ≤ U) (A : Rows (I → ZMod q) J) :
    Close (Fintype.card J * cost U + cost U)
      ((lweChallenge (wrap hu q) A).bind (extraNoise hu hk q J).addNoise)
      (secretMatrix A (independent hu q J k)) := by
  have he : (lweChallenge (wrap hu q) A).bind (extraNoise hu hk q J).addNoise =
      secretMatrix A ((sourceNoise J (wrap hu q)).plus (extraNoise hu hk q J)) := by
    rw [lweChallenge,secretMatrix,secretMatrix,Law.bind_assoc]
    exact congrArg (Law.bind _) (funext fun s => Law.plus_shift _ _ (signal A s))
  rw [he]
  exact secret_close _ (extra_distance hu hk hU)

end LWE
end Juntas
