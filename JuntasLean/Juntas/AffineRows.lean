import Juntas.Affine

/-! From a balanced affine transport to labeled uniform examples,
including the full public matrix and the null law. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas

structure ExactCode {E W : Type} [Fintype E] [Fintype W] [DecidableEq W]
    [AddCommGroup W] (μ : Law E) (v : E → W) (F : W → Bool) where
  pick : Bool → Law (W → W)
  good : ∀ b L, 0 < (pick b).w L → IsAffine L
  joint : ∀ g : W → Bool → ℝ,
    (Law.uniform Bool).mean (fun b => (pick b).mean (fun L =>
      μ.mean (fun e => g (L (v e)) b))) = avg fun x => g x (F x)

abbrev Rows (W J : Type) := (J → W) × W

variable {E W J : Type} [Fintype W] [DecidableEq W] [AddCommGroup W]
    [Fintype E] [Fintype J] [DecidableEq J]
    {μ : Law E} {v : E → W} {F : W → Bool}

def linRow (L : W → W) (p : Rows W J) := (IsAffine.lin L ∘ p.1,L p.2)
def colTarget (F : W → Bool) (S : Finset J) (p : Rows W J) :=
  F (p.2 - ∑ j ∈ S, p.1 j)
def noisyRows (μ : Law E) (v : E → W) (S : Finset J) : Law (Rows W J) :=
  μ.bind fun e => (Law.uniform (J → W)).map fun A => (A,(∑ j ∈ S, A j) + v e)

namespace ExactCode
variable (T : ExactCode μ v F)
def encode (p : Rows W J) :=
  (Law.uniform Bool).bind fun b => (T.pick b).map fun L => (linRow L p,b)

theorem null :
    (Law.uniform (Rows W J)).bind T.encode = Law.uniform _ := by
  apply Law.ext_mean
  intro g
  rw [Law.mean_bind,← Law.uniform_prod (α := Rows W J) (β := Bool),Law.mean_prod_comm]
  simp only [encode,Law.mean_bind,Law.mean_map]
  rw [Law.mean_comm]
  apply congrArg (Law.uniform Bool).mean
  funext b
  rw [Law.mean_comm]
  refine Eq.trans ?_ ((T.pick b).mean_const _)
  apply (T.pick b).mean_congr
  intro L hL
  have ha := T.good b L hL
  let e : Equiv.Perm (Rows W J) := Equiv.prodCongr
    (Equiv.piCongrRight fun _ => Equiv.ofBijective _ ha.lin_bij)
    (Equiv.ofBijective _ ha.bij)
  rw [Law.mean_uniform,Law.mean_uniform]
  exact avg_equiv e _ _ (fun _ => rfl)

theorem planted (S : Finset J) :
    (noisyRows μ v S).bind T.encode = labeled (colTarget F S) := by
  apply Law.ext_mean
  intro g
  let U := Law.uniform (J → W)
  let G (x : W) (b : Bool) := U.mean fun A => g ((A,(∑ j ∈ S, A j)+x),b)
  let B' := Law.uniform Bool
  let H (e : E) (A : J → W) (b : Bool) (L : W → W) :=
    g (linRow L (A,(∑ j ∈ S, A j)+v e),b)
  simp only [noisyRows,encode,labeled,Law.mean_bind,Law.mean_map]
  refine Eq.trans ?_ ((T.joint G).trans ?_)
  · change μ.mean (fun e => U.mean fun A => B'.mean fun b => (T.pick b).mean (H e A b)) = _
    have hc (e : E) : U.mean (fun A => B'.mean (fun b => (T.pick b).mean (H e A b))) =
        B'.mean (fun b => (T.pick b).mean (fun L => U.mean (fun A => H e A b L))) := by
      rw [Law.mean_comm]
      apply congrArg B'.mean
      funext b
      rw [Law.mean_comm]
    simp_rw [hc]
    rw [Law.mean_comm]
    apply congrArg B'.mean
    funext b
    rw [Law.mean_comm]
    apply (T.pick b).mean_congr
    intro L hL
    apply congrArg μ.mean
    funext e
    have ha := T.good b L hL
    let p : Equiv.Perm (J → W) := Equiv.piCongrRight fun _ => Equiv.ofBijective _ ha.lin_bij
    unfold H G U
    rw [Law.mean_uniform,Law.mean_uniform]
    apply avg_equiv p
    intro A
    simp only [linRow,ha.lin_sum]
    rfl
  · rw [Law.mean_uniform,avg_prod]
    unfold G U
    simp_rw [Law.mean_uniform]
    rw [avg_comm]
    apply congrArg avg
    funext A
    apply avg_equiv (Equiv.addLeft (∑ j ∈ S, A j))
    intro x
    change g ((A,(∑ j ∈ S, A j)+x),F x) =
      g ((A,(∑ j ∈ S, A j)+x),F ((∑ j ∈ S, A j)+x-(∑ j ∈ S, A j)))
    rw [add_sub_cancel_left]

end ExactCode
end Juntas
