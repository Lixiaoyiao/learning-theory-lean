import Juntas.Field512
import Juntas.Correction
import Juntas.SignedMore
import Juntas.Replacement

/-! Passage between a raw tape of bit errors and an additive field
symbol error. All basis changes here are binary linear, with no
assumption of linearity over the extension field. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding

variable {K J : Type} [AddCommGroup K] [Module F2 K] (c : Codec K)

theorem f2_cases : ∀ a : F2, a = 0 ∨ a = 1 := by decide

def linearSymbol (M : Equiv.Perm Word) (hm : BinaryLinear M) : K ≃ₗ[F2] K where
  toEquiv := c.bits.trans (M.trans c.bits.symm)
  map_add' x y := by
    change c.bits.symm (M (c.bits (x+y))) = _
    rw [c.add,hm,c.decode_add]
    rfl
  map_smul' a x := by
    change c.bits.symm (M (c.bits (a • x))) = a • c.bits.symm (M (c.bits x))
    rcases f2_cases a with rfl|rfl
    · rw [zero_smul,zero_smul,c.zero,hm.zero,c.decode_zero]
    rw [one_smul,one_smul]

def wordIsom (c : Codec K) (J : Type) : (J → Word) ≃ (J → K) :=
  Equiv.piCongrRight fun _ => c.bits.symm

def linearWords (M : J → Equiv.Perm Word) (hm : ∀ i, BinaryLinear (M i)) :
    (J → K) ≃ₗ[F2] (J → K) :=
  LinearEquiv.piCongrRight (fun i => linearSymbol c (M i) (hm i))

theorem linearWords_apply (M : J → Equiv.Perm Word) (hm : ∀ i, BinaryLinear (M i))
    (z : J → Word) :
    linearWords c M hm (wordIsom c J z) = transform c M z := by
  funext i
  change c.bits.symm (M i (c.bits (c.bits.symm (z i)))) = _
  rw [Equiv.apply_symm_apply]
  rfl

omit [Module F2 K] in
theorem wordIsom_shift (x y : J → Word) :
    wordIsom c J (rowAdd x y) = wordIsom c J x + wordIsom c J y :=
  funext fun i => c.decode_add (x i) (y i)

variable [Fintype J] [DecidableEq J] [Fintype K] {η : ℝ}
  (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (hη : η < 1/2)

def fieldNoise (J : Type) [Fintype J] [DecidableEq J] :=
  (allRaw h₀ h₁ J).map (wordIsom c J)

def clippedField (J : Type) [Fintype J] [DecidableEq J] :=
  (allNoise h₀ h₁ J).map (wordIsom c J)

def fieldCorrection (J : Type) [Fintype J] [DecidableEq J]
    (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (hη : η < 1/2) :
    Signed (· + ·) (fieldNoise c h₀ h₁ J) (clippedField c h₀ h₁ J) :=
  (signedRow J h₀ h₁ hη).transport (wordIsom c J) (· + ·) (wordIsom_shift c)

omit [Module F2 K] in
theorem field_mass :
    absMass (fieldCorrection c J h₀ h₁ hη).k ≤
      Real.exp (Fintype.card J * excess 512 η) := by
  rw [fieldCorrection,Signed.transport_mass]
  exact row_mass _ _ _ J

end Juntas.Decoding
