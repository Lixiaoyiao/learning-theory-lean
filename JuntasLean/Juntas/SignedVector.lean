import Juntas.BinaryPlace
import Juntas.Words
import Juntas.WordBits

/-! Reading the signed vector sum in a padded, permuted cube. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Arithmetic
variable {J D α κ : Type} {b : ℕ}
    [DecidableEq D] [Fintype D] [DecidableEq α] [DecidableEq J]
    (e : Layout (D × Fin b) J κ α)

def wire (u : Option J × D) (j : Fin b) := e (.inl (u.1,u.2,j))
def runs (V : Finset (Option J)) := V ×ˢ (univ : Finset D)
def bitsOf (V : Finset (Option J)) := groupSet (wire e) (runs (D := D) V)

omit [DecidableEq D] [Fintype D] [DecidableEq α] [DecidableEq J] in
theorem wire_unique {u v : Option J × D} {j k : Fin b} (h : wire e u j = wire e v k) :
    u = v ∧ j = k := by simpa [wire,Prod.ext_iff,and_assoc] using h

omit [DecidableEq D] [DecidableEq J] in
theorem bitsOf_eq (V : Finset (Option J)) :
    bitsOf e V = ((runs (D := D) V) ×ˢ (univ : Finset (Fin b))).image
      (fun t => wire e t.1 t.2) := by
  ext x
  simp [bitsOf]

def signedDigit (a : Option J) (x : Cyclic b) :=
  if a = none then x else -x

def signedAxis (b : ℕ) (u : Option J × D) : D → Cyclic b :=
  fun d => if d = u.2 then signedDigit u.1 1 else 0

def signedWeight (i : α) : D → Cyclic b := match e.symm i with
  | .inr _ => 0
  | .inl (a,d,j) => 2^j.val • signedAxis b (a,d)

omit [Fintype D] [DecidableEq α] [DecidableEq J] in
theorem signed_weight (u : Option J × D) (j : Fin b) :
    signedWeight e (wire e u j) = 2^j.val • signedAxis b u := by
  simp [signedWeight,wire]

def readGroup (x : Cube α) (a : Option J) (d : D) :=
  read fun j => x (wire e (a,d) j)

def signedGroup (x : Cube α) (a : Option J) : D → Cyclic b :=
  fun d => signedDigit a (readGroup e x a d)

omit [Fintype D] [DecidableEq α] [DecidableEq D] [DecidableEq J] in
theorem signed_word (x : Cube α) (a : Option J) (d : D) :
    ∑ j : Fin b, (if x (wire e (a,d) j) then (2^j.val) • signedDigit a (1 : Cyclic b)
      else 0) = signedGroup e x a d := by
  cases a <;> simp [signedGroup,signedDigit,readGroup,read,value,nsmul_eq_mul,
    apply_ite (Nat.cast : ℕ → Cyclic b),← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  split <;> simp

omit [DecidableEq J] in
theorem signed_representation (x : Cube α) (V : Finset (Option J)) :
    bitsum (signedWeight e) (bitsOf e V) x = ∑ a ∈ V, signedGroup e x a := by
  have hin : Function.Injective
      (fun t : (Option J × D) × Fin b => wire e t.1 t.2) :=
    fun _ _ h => Prod.ext (wire_unique e h).1 (wire_unique e h).2
  rw [bitsum,bitsOf_eq,sum_image hin.injOn,sum_product,runs,sum_product]
  apply sum_congr rfl
  intro a _
  funext d
  simp only [sum_apply,signed_weight,ite_apply,Pi.zero_apply,Pi.smul_apply,signedAxis]
  rw [sum_eq_single d]
  · simp only [if_true]
    exact signed_word e x a d
  · intro c _ hc
    simp [Ne.symm hc]
  simp

end Juntas.Arithmetic
