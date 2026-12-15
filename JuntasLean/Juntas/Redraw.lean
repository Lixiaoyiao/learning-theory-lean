import Juntas.SparseReduction
import Juntas.Regroup

/-! Randomizing one input coordinate completely destroys a planted
parity row if and only if the coordinate belongs to the support
(at nondegenerate noise). These identities need no oracle. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.XOR
variable {N : Type} [DecidableEq N] [Fintype N]

def reroll (i : N) (b : Bool) (x : Cube N) :=
  if b then flipBit i x else x

def redraw (i : N) (p : Example (Cube N)) :=
  (Law.uniform Bool).map (fun b => (reroll i b p.1,p.2))

omit [Fintype N] in
theorem reroll_inv (i : N) (b : Bool) : Function.Involutive (reroll i b) := by
  intro x
  cases b <;> simp [reroll]

theorem label_scramble (i : N) {S : Finset N} (hi : i ∈ S) (b e : Bool) (x : Cube N) :
    (vote S (reroll i b x) ^^ e) = (vote S x ^^ e ^^ b) := by
  cases b <;> cases e <;> simp [reroll,vote_flip hi]

variable {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1)

theorem redraw_mean (S : Finset N) (i : N) (f : Example (Cube N) → ℝ) :
    ((sparseRow h₀ h₁ S).bind (redraw i)).mean f =
      (coin η h₀ h₁).mean (fun e => avg (fun x : Cube N => avg fun b =>
        f (x,vote S (reroll i b x) ^^ e))) := by
  rw [sparseRow,Law.mean_bind,Law.mean_map,Law.mean_prod_comm]
  apply congrArg (coin η h₀ h₁).mean
  funext e
  simp only [redraw,Law.mean_map,Law.mean_uniform]
  rw [avg_comm,avg_comm (fun x b => f (x,vote S (reroll i b x) ^^ e))]
  apply congrArg avg
  funext b
  apply avg_equiv (reroll_inv i b).toPerm
  intro x
  change f (reroll i b x,vote S x ^^ e) = f (_,vote S (reroll i b (reroll i b x)) ^^ e)
  rw [reroll_inv i b]
  rfl

theorem redraw_inside {S : Finset N} {i : N} (hi : i ∈ S) :
    (sparseRow h₀ h₁ S).bind (redraw i) = Law.uniform _ := by
  apply Law.ext_mean
  intro f
  rw [redraw_mean,Law.mean_uniform,avg_prod]
  have he (x : Cube N) (e : Bool) : avg (fun b => f (x,vote S (reroll i b x) ^^ e)) =
      avg (fun b => f (x,b)) := by
    have hh : Function.Involutive (fun b => vote S x ^^ e ^^ b) := by
      intro b
      dsimp only
      cases vote S x <;> cases e <;> cases b <;> rfl
    exact avg_equiv hh.toPerm _ _ (fun b => by rw [label_scramble i hi]; rfl)
  simp_rw [he]
  rw [Law.mean_const]

theorem redraw_outside {S : Finset N} {i : N} (hi : i ∉ S) :
    (sparseRow h₀ h₁ S).bind (redraw i) = sparseRow h₀ h₁ S := by
  apply Law.ext_mean
  intro f
  rw [redraw_mean,sparseRow,Law.mean_map,Law.mean_prod_comm]
  have he (x : Cube N) (b : Bool) : vote S (reroll i b x) = vote S x := by
    cases b <;> simp [reroll,vote_unchanged hi]
  simp only [he,avg_const,Law.mean_uniform]

end Juntas.XOR
