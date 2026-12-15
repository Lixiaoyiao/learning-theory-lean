import Juntas.OrderedSupport
import Juntas.Crop
import Juntas.SparseRows

/-! A designated XOR is the sum of the chosen binary columns. Both
the public syndrome and the simulated response are bit-exact. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.XOR
open Decoding
variable {N J O D : Type} [Fintype J] [Fintype N] [DecidableEq N]
    (e : Arrangement J O N)

def binBits (I : Type) : Bin I ≃ Cube I := Equiv.piCongrRight fun _ => digit2

def reassemble : Bin J × Bin O ≃ Cube N :=
  (Equiv.prodCongr (binBits J) (binBits O)).trans (ungroup e Bool).symm

def location := univ.image (fun j => e (.inl j))

omit [Fintype N] in
theorem location_card : (location e).card = Fintype.card J := by
  rw [location,card_image_of_injective _ (fun _ _ h => Sum.inl.inj (e.injective h)),card_univ]

variable [DecidableEq J]

theorem read_vote (x : Bin J) (z : Bin O) :
    vote (location e) (reassemble e (x,z)) = vote univ (binBits J x) := by
  apply signBit_injective
  rw [vote_sign,vote_sign,location,prod_image]
  · simp [reassemble,ungroup]
  exact fun _ _ _ _ h => Sum.inl.inj (e.injective h)

theorem binary_parity (x : Bin J) :
    digit2 (∑ j, x j) = vote univ (binBits J x) := by
  apply signBit_injective
  rw [vote_sign]
  change signBit (digit2 (∑ j, x j)) = ∏ j, signBit (digit2 (x j))
  generalize (univ : Finset J) = S
  induction S using Finset.induction_on with
  | empty => rw [sum_empty,prod_empty]; norm_num [signBit,digit2]
  | insert i S hi ih =>
    rw [sum_insert hi,prod_insert hi,digit_add,signBit_xor,ih]

variable [Fintype D] [DecidableEq D]

def plantedSum (A : N → Bin D) (S : Finset N) := ∑ i ∈ S, A i

omit [Fintype N] [DecidableEq D] in
theorem public_bit (A : N → Bin D) (s : Bin D) :
    digit2 (binRead s (plantedSum A (location e))) =
      vote univ (binBits J (binMatrix (selected e A) s)) := by
  rw [← binary_parity]
  apply congrArg digit2
  rw [plantedSum,location,sum_image]
  · simp only [binRead,binMatrix,LinearMap.coe_mk,AddHom.coe_mk,sum_apply,smul_sum]
    rw [sum_comm]
    rfl
  exact fun _ _ _ _ h => Sum.inl.inj (e.injective h)

end Juntas.XOR

namespace Juntas.XOR
open Decoding
variable {N : Type} [Fintype N] [LinearOrder N] {k : ℕ}

theorem ordered_location (S : Weight N k) : location (ordered S) = S.val := by
  apply eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact ordered_in _ _
  rw [location_card,Fintype.card_fin,(mem_powersetCard.mp S.property).2]

end Juntas.XOR
