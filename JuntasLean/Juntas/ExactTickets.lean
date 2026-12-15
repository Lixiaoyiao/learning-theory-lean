import Juntas.FiberTable
import Juntas.ArithmeticTable
import Juntas.TransportLimits

/-! A fixed list of maps and rational circuits for their sampling
weights. No linear programming oracle or symbolic choice concerning
the input probabilities is needed to evaluate those weights. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE.Template
open Formula AffineTable
variable {B C H q : ℕ} [NeZero C] [NeZero q] {E : Type} [Fintype E]
    (σ : Noise E B) (m : Moduli B C H q)

set_option synthInstance.maxSize 1024

omit [NeZero C] in
theorem index_count (H : ℕ) :
    Fintype.card (Index H q) = (4*H^3*q^3 + 3*H^2*q^12)*q^6 := by
  simp only [Index,Panels,Arm,Atom,EdgeIndex,Pads,Nine,Tri,
    Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,ZMod.card]
  ring

include m in
omit [NeZero C] in
theorem index_bound : Fintype.card (Index H q) ≤ listLength q := by
  have hh : H ≤ q := by have := m.half; omega
  have ht : q^6 ≤ q^14 := Nat.pow_le_pow_right (NeZero.pos q) (by decide)
  rw [index_count]
  calc
    _ ≤ (4*q^3*q^3 + 3*q^2*q^12)*q^6 := by gcongr
    _ = (4*q^6 + 3*q^14)*q^6 := by ring
    _ ≤ (4*q^14 + 3*q^14)*q^6 := by gcongr
    _ = _ := by unfold listLength; ring

omit [NeZero q] in
theorem operation_bound (h : Fintype.card E ≤ q) :
    (width E q)^30 ≤ entryOps q := by unfold entryOps width; gcongr

def program (b : Bool) (x : Index H q) : Expr E :=
  Classical.choose (table_cost σ m b x)

theorem program_size (he : Fintype.card E ≤ q) (b : Bool) (x : Index H q) :
    (program σ m b x).cost ≤ entryOps q :=
  (Classical.choose_spec (table_cost σ m b x)).1.trans (operation_bound he)

theorem program_correct (b : Bool) (x : Index H q) (i : Domain σ C) :
    (program σ m b x).eval i.val.w = (indices σ m i b).w x :=
  (Classical.choose_spec (table_cost σ m b x)).2 i

variable (a : E → ℚ)
def rationals (b : Bool) (x : Index H q) := (program σ m b x).eval a

def totalTickets (b : Bool) := Numeric.denom (rationals σ m a b)

def tickets (b : Bool) :=
  Numeric.amount (rationals σ m a b) (totalTickets σ m a b)

variable {d : ℕ} (he : Fintype.card E ≤ q) (hs : ∀ z, Numeric.Sized d (a z))
    (i : Domain σ C) (ha : ∀ z, (a z:ℝ) = i.val.w z)

include he hs in
theorem budget (b : Bool) :
    totalTickets σ m a b ≤ 2^listBits q d := by
  refine le_trans (Numeric.denom_size (t := rationals σ m a b) (b := entryOps q * (d+1))
    (fun x => (Expr.sized hs _).mono (Nat.mul_le_mul_right _ (program_size σ m he b x)))) ?_
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (index_bound m))

include ha in
theorem rat_correct (b : Bool) (x : Index H q) : (rationals σ m a b x:ℝ) = (indices σ m i b).w x := by
  rw [rationals,Expr.cast_eval,show (fun z => (a z:ℝ)) = i.val.w from funext ha]
  exact program_correct σ m b x i

include ha in
theorem tickets_correct (b : Bool) (x : Index H q) :
    (indices σ m i b).w x = (tickets σ m a b x:ℝ) / totalTickets σ m a b :=
  Numeric.value_amount (rat_correct σ m a i ha b) x

include ha in
theorem tickets_le (b : Bool) (x : Index H q) :
    tickets σ m a b x ≤ totalTickets σ m a b :=
  Numeric.amount_bound (rat_correct σ m a i ha b) x

include he hs in
theorem temporary_size (b : Bool) (x : Index H q) :
    Expr.Safe a (entryOps q * (d+1)) (program σ m b x) :=
  Expr.safe hs _ (program_size σ m he b x)

end Juntas.LWE.Template
