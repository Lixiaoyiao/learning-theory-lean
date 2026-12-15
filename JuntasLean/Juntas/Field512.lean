import Juntas.Codec
import Mathlib.FieldTheory.Finite.GaloisField

/-! An actual realization over GF(2^512); all later coding lemmas may
also be used with any isomorphic field and any chosen binary basis. -/
noncomputable section
open Module
namespace Juntas.Decoding

def digit2 : ZMod 2 ≃ Bool where
  toFun x := decide (x = 1)
  invFun b := if b then 1 else 0
  left_inv := by decide
  right_inv := by decide

theorem digit_add : ∀ a b : ZMod 2, digit2 (a+b) = (digit2 a ^^ digit2 b) := by decide

def basis_codec {K : Type} [AddCommGroup K] [Module (ZMod 2) K] (b : Basis Bits (ZMod 2) K) :
    Codec K where
  bits := b.equivFun.toEquiv.trans (Equiv.piCongrRight fun _ => digit2)
  add x y := by
    funext i
    change digit2 (b.equivFun (x+y) i) = (digit2 (b.equivFun x i) ^^ digit2 (b.equivFun y i))
    rw [map_add,Pi.add_apply,digit_add]

abbrev GF := GaloisField 2 512

def canonicalCodec : Codec GF :=
  basis_codec (Module.finBasisOfFinrankEq (ZMod 2) GF
    (GaloisField.finrank 2 (by decide : 512 ≠ 0)))

theorem GF_card : Nat.card GF = 2^512 :=
  GaloisField.card 2 512 (by decide)

end Juntas.Decoding
