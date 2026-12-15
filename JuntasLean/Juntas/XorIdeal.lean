import Juntas.OddCoin
import Juntas.BinPlacement

/-! The ideal experiment is the exact sparse parity experiment.
Explicitly translating the selected coordinates establishes joint
uniformity and independence from their errors. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.XOR
open Decoding
variable {N J O : Type} [DecidableEq N] [Fintype N] [DecidableEq J] [Fintype J]
    [DecidableEq O] [Fintype O] (e : Arrangement J O N)

def observe (z : Cube J × Bool) (x : Bin J) (y : Bin O) : Example (Cube N) :=
  (reassemble e (x+(binBits J).symm z.1,y),vote univ (binBits J x) ^^ z.2)

omit [Fintype J] [DecidableEq J] in
theorem bits_add (x y : Bin J) :
    binBits J (x+y) = shift (binBits J x) (binBits J y) :=
  funext (fun i => digit_add (x i) (y i))

def enc (z : Cube J × Bool) :=
  (Equiv.prodCongr (Equiv.addRight ((binBits J).symm z.1))
    (Equiv.refl (Bin O))).trans (reassemble e)

omit [Fintype O] [DecidableEq O] in
theorem observe_eq (z : Cube J × Bool) (x : Bin J) (y : Bin O) :
    observe e z x y =
      (enc e z (x,y),vote (location e) (enc e z (x,y)) ^^ errorSum z) := by
  apply Prod.ext
  · rfl
  change (vote univ (binBits J x) ^^ z.2) =
    (vote (location e) (reassemble e (x+(binBits J).symm z.1,y)) ^^ errorSum z)
  rw [read_vote,bits_add,Equiv.apply_symm_apply,errorSum]
  unfold vote
  rw [parity_shift]
  cases parity (mask univ) (binBits J x) <;> cases parity (mask univ) z.1 <;>
    cases z.2 <;> rfl

variable {p η : ℝ} {k : ℕ} (h : Valid p η k)

theorem ideal_row (hk : Fintype.card J = k) :
    idealRows (bitsError J h) (observe e) =
      sparseRow h.target_pos h.target_le (location e) := by
  apply Law.ext_mean
  intro f
  rw [sparseRow,← error_law h hk,Law.mean_map,Law.mean_prod_comm,Law.mean_map]
  rw [idealRows,Law.mean_bind]
  apply congrArg (bitsError J h).mean
  funext z
  simp only [Law.mean_bind,Law.mean_map,Law.mean_uniform]
  let F (x : Cube N) := f (x,vote (location e) x ^^ errorSum z)
  have hh := avg_prod (fun a : Bin J × Bin O => f (observe e z a.1 a.2))
  refine Eq.trans hh.symm ?_
  exact avg_equiv (enc e z) _ F (fun a => congrArg f (observe_eq e z a.1 a.2))

end Juntas.XOR
