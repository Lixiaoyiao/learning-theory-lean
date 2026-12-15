import Juntas.Circuit
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! Enumeration for a circuit sum is public data. Arbitrary input
alphabets can supply any bijection, while products and initial segments
have their usual ordered enumeration. -/
namespace Juntas.Formula

class Listing (Y : Type) where
  n : ℕ
  keys : Fin n ≃ Y

instance (n : ℕ) : Listing (Fin n) := ⟨n,Equiv.refl _⟩

instance : Listing Bool where
  n := 2
  keys := ⟨fun i => decide (i.val = 1),fun b => if b then 1 else 0,
    by decide,by decide⟩

instance {X Y : Type} [x : Listing X] [y : Listing Y] : Listing (X × Y) where
  n := x.n * y.n
  keys := finProdFinEquiv.symm.trans (Equiv.prodCongr x.keys y.keys)

namespace Expr
variable {X I : Type} {n : ℕ}

def fold : (n : ℕ) → (Fin n → Expr X) → Expr X
  | 0,_ => .num 0
  | n+1,f => .plus (f 0) (fold n (fun i => f i.succ))

theorem fold_cost (f : Fin n → Expr X) {b : ℕ} (h : ∀ i, (f i).cost ≤ b) :
    (fold n f).cost ≤ 1+n*(b+1) := by
  induction n with
  | zero => simp [fold,cost]
  | succ n ih =>
    have hu := ih (fun i => f i.succ) (fun i => h i.succ)
    rw [fold,cost,Nat.succ_mul]
    have := h 0
    omega

theorem fold_eval (f : Fin n → Expr X) (a : X → ℝ) :
    eval a (fold n f) = ∑ i, eval a (f i) := by
  induction n with
  | zero => simp [eval,fold]
  | succ n ih => rw [fold,eval,Fin.sum_univ_succ,ih]

end Expr
end Juntas.Formula
