import Juntas.PolyTables

/-! Uniform data bounds for either representation of the transport.
The compressed support theorem remains separate. A direct table
does not have to be compressed before sampling. -/
noncomputable section
open Filter
namespace Juntas.LWE

def listLength (q : ℕ) := 7*q^20
def entryOps (q : ℕ) := (128+q^9+q^3)^30
def listBits (q d : ℕ) := entryOps q * (d+1) * listLength q
def codeBits (q d : ℕ) := max (transportBits q d) (listBits q d)

theorem simple_length (q : ℕ) [NeZero q] : q^9 ≤ listLength q := by
  refine (Nat.pow_le_pow_right (NeZero.pos q) (by decide : 9 ≤ 20)).trans ?_
  exact Nat.le_mul_of_pos_left _ (by decide : 0 < 7)

variable {q d : ℕ → ℕ}

theorem length_poly (hq : Poly q) : Poly (fun n => listLength (q n)) :=
  (Poly.const 7).mul (hq.pow 20)

theorem ops_poly (hq : Poly q) : Poly (fun n => entryOps (q n)) :=
  (((Poly.const 128).add (hq.pow 9)).add (hq.pow 3)).pow 30

theorem bits_poly (hq : Poly q) (hd : Poly d) : Poly (fun n => codeBits (q n) (d n)) := by
  have hh := ((ops_poly hq).mul (hd.add (Poly.const 1))).mul (length_poly hq)
  exact ((hq.transport hd).add hh).mono (Eventually.of_forall fun _ =>
    max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))

end Juntas.LWE
