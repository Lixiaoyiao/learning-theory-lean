import Juntas.RatSize
import Juntas.Basic
import Mathlib.Data.Rat.Cast.Order

/-! Straight-line arithmetic syntax for constructing the transport.
Only the atom weights are input variables. The shape of an expression
is fixed for all input distributions on the specified support.

The cost counts arithmetic nodes and the literals in unary, which is
a conservative bound. Every intermediate rational admits numerator
and denominator bounds linear in this cost and the input bit bound. -/
namespace Juntas.Formula
open Numeric

inductive Expr (X : Type) where
  | input : X → Expr X
  | num : ℕ → Expr X
  | plus : Expr X → Expr X → Expr X
  | minus : Expr X → Expr X → Expr X
  | times : Expr X → Expr X → Expr X
  | over : Expr X → Expr X → Expr X

namespace Expr
variable {X : Type}

def cost : Expr X → ℕ
  | input _ => 1
  | num n => n+1
  | plus x y => x.cost + y.cost + 1
  | minus x y => x.cost + y.cost + 1
  | times x y => x.cost + y.cost + 1
  | over x y => x.cost + y.cost + 1

def eval {K : Type} [Field K] (a : X → K) : Expr X → K
  | input x => a x
  | num n => n
  | plus x y => eval a x + eval a y
  | minus x y => eval a x - eval a y
  | times x y => eval a x * eval a y
  | over x y => eval a x / eval a y

theorem cast_eval (a : X → ℚ) (e : Expr X) :
    (↑(eval a e : ℚ) : ℝ) = eval (fun x => (a x:ℝ)) e := by
  induction e <;> simp_all only [eval,Rat.cast_natCast,Rat.cast_add,Rat.cast_sub,
    Rat.cast_mul,Rat.cast_div]

theorem sized {b : ℕ} {a : X → ℚ} (h : ∀ i, Sized b (a i)) (e : Expr X) :
    Sized (e.cost*(b+1)) (e.eval a) := by
  induction e with
  | input i => simpa [eval,cost] using (h i).mono (Nat.le_succ _)
  | num n =>
    rw [eval,cost]
    exact (Sized.number n).mono ((Nat.le_succ n).trans (Nat.le_mul_of_pos_right _ (by omega)))
  | plus x y ihx ihy =>
    rw [eval,cost,Nat.add_mul,Nat.add_mul,one_mul]
    exact (ihx.add ihy).mono (by omega)
  | minus x y ihx ihy =>
    rw [eval,cost,Nat.add_mul,Nat.add_mul,one_mul]
    exact (ihx.sub ihy).mono (by omega)
  | times x y ihx ihy =>
    rw [eval,cost,Nat.add_mul,Nat.add_mul]
    exact (ihx.mul ihy).mono (by omega)
  | over x y ihx ihy =>
    rw [eval,cost,Nat.add_mul,Nat.add_mul]
    exact (ihx.div ihy).mono (by omega)

/-- Every node of the expanded evaluation is covered by this bound. -/
def Safe (a : X → ℚ) (b : ℕ) (e : Expr X) : Prop :=
  Sized b (eval a e) ∧ match e with
    | plus x y | minus x y | times x y | over x y => Safe a b x ∧ Safe a b y
    | input _ => True
    | num _ => True
termination_by structural e

theorem safe {b n : ℕ} {a : X → ℚ} (h : ∀ i, Sized b (a i)) (e : Expr X)
    (he : e.cost ≤ n) : Safe a (n*(b+1)) e := by
  induction e with
  | input i =>
    rw [Safe]; exact ⟨(sized h _).mono (Nat.mul_le_mul_right _ he),trivial⟩
  | num k =>
    rw [Safe]; exact ⟨(sized h _).mono (Nat.mul_le_mul_right _ he),trivial⟩
  | plus x y hx hy =>
    rw [Safe]
    refine ⟨(sized h _).mono (Nat.mul_le_mul_right _ he),hx ?_,hy ?_⟩ <;>
      simp only [cost] at he <;> omega
  | minus x y hx hy =>
    rw [Safe]
    refine ⟨(sized h _).mono (Nat.mul_le_mul_right _ he),hx ?_,hy ?_⟩ <;>
      simp only [cost] at he <;> omega
  | times x y hx hy =>
    rw [Safe]
    refine ⟨(sized h _).mono (Nat.mul_le_mul_right _ he),hx ?_,hy ?_⟩ <;>
      simp only [cost] at he <;> omega
  | over x y hx hy =>
    rw [Safe]
    refine ⟨(sized h _).mono (Nat.mul_le_mul_right _ he),hx ?_,hy ?_⟩ <;>
      simp only [cost] at he <;> omega

end Expr
end Juntas.Formula
