import Juntas.Volume512
import Juntas.Binary

/-! Reading fixed-basis binary words as field symbols. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding
abbrev Bits := Fin 512
abbrev Word := Cube Bits

structure Codec (K : Type) [AddCommGroup K] where
  bits : K ≃ Word
  add : ∀ x y, bits (x+y) = shift (bits x) (bits y)

variable {K I : Type} [AddCommGroup K] (c : Codec K)
namespace Codec

theorem zero : c.bits 0 = zeros Bits := by
  simpa using c.add 0 0

theorem decode_zero : c.bits.symm (zeros Bits) = 0 :=
  c.bits.symm_apply_eq.mpr c.zero.symm

theorem decode_add (x y : Word) :
    c.bits.symm (shift x y) = c.bits.symm x + c.bits.symm y := by
  apply c.bits.injective
  rw [c.add]
  simp

include c in
theorem double (x : K) : x+x = 0 := by
  apply c.bits.injective
  rw [c.add,shift_cancel,c.zero]

include c in
theorem neg (x : K) : -x = x := neg_eq_of_add_eq_zero_right (c.double x)

include c in
theorem two_vec (x : I → K) : x+x = 0 := funext fun i => c.double (x i)

include c in
theorem cardinal [Fintype K] : Fintype.card K = 2^512 := by
  rw [Fintype.card_congr c.bits]
  simp only [Word,Bits,Cube,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]

def weight (x : K) := wt (c.bits x)

theorem subadd (x y : K) : c.weight (x + y) ≤ c.weight x + c.weight y := by
  unfold weight
  rw [c.add]
  exact wt_shift _ _

@[simp] theorem weight_zero : c.weight 0 = 0 := by simp [weight,c.zero]

def words (r : ℕ) : Finset K := (ball Bits r).map c.bits.symm.toEmbedding

@[simp] theorem mem_words {x : K} {r : ℕ} : x ∈ c.words r ↔ c.weight x ≤ r := by
  simp [words,weight,ball]

theorem words_size (r : ℕ) : (c.words r).card = dimPoly 512 r := by
  rw [words,card_map,ball_size,Fintype.card_fin]

variable [Fintype I] [DecidableEq I]

def box (I : Type) [Fintype I] [DecidableEq I] (r : ℕ) : Finset (I → K) :=
  Fintype.piFinset fun _ => c.words r

@[simp] theorem box_mem {x : I → K} {r : ℕ} :
    x ∈ c.box I r ↔ ∀ i, c.weight (x i) ≤ r := by simp [box,Fintype.mem_piFinset]

theorem box_size (r : ℕ) : (c.box I r).card = dimPoly 512 r ^ Fintype.card I := by
  simp [box,Fintype.card_piFinset,c.words_size]

theorem box_bound : (c.box I 26).card ≤ 2^(150*Fintype.card I) := by
  rw [c.box_size,pow_mul]
  exact Nat.pow_le_pow_left size26_bound _

theorem box_odd : Odd (c.box I 11).card := by
  rw [c.box_size]
  exact size11_odd.pow

end Codec
end Juntas.Decoding
