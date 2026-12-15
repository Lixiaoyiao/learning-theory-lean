import Juntas.Syndrome
import Juntas.BinaryRows
import Juntas.Directional

/-! A binary coordinate system for symbol vectors, and the nonconstant
derivative that remains available after exhausting some symbols. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding
variable {K I L : Type} [AddCommGroup K] (c : Codec K)

def vecBits (I : Type) : (I → K) ≃ Cube (I × Bits) where
  toFun x p := c.bits (x p.1) p.2
  invFun a i := c.bits.symm (fun t => a (i,t))
  left_inv z := by funext i; simp
  right_inv x := by funext p; simp

theorem vec_add (x y : I → K) :
    vecBits c I (x+y) = shift (vecBits c I x) (vecBits c I y) := by
  funext p
  simp [vecBits,c.add,shift]

@[simp] theorem vec_zero : vecBits c I 0 = zeros _ := by
  funext p; simp [vecBits,c.zero,zeros]

theorem symbol_shift (x y : Cube (I × Bits)) :
    (vecBits c I).symm (shift x y) = (vecBits c I).symm x + (vecBits c I).symm y := by
  apply (vecBits c I).injective
  rw [vec_add]
  simp

@[simp] theorem zero_symbol : (vecBits c I).symm (zeros _) = 0 :=
  (vecBits c I).symm_apply_eq.mpr (vec_zero c).symm

variable [DecidableEq I]
def truncateAt (B : Finset I) (x : I → K) := fun i => if i ∈ B then 0 else x i
def direction (p : I × Bits) := (vecBits c I).symm (unitBit p)

theorem trunc_add (B : Finset I) (x y : I → K) :
    truncateAt B (x+y) = truncateAt B x + truncateAt B y := by
  funext i
  by_cases hi : i ∈ B <;> simp [truncateAt,hi]

theorem direction_at (p : I × Bits) :
    direction c p p.1 = c.bits.symm (unitBit p.2) := by
  rcases p with ⟨i,t⟩
  simp [direction,vecBits,unitBit]
  rfl

theorem direction_out {p : I × Bits} {i : I} (h : i ≠ p.1) : direction c p i = 0 := by
  rcases p with ⟨j,t⟩
  change i ≠ j at h
  exact (show direction c (j,t) i = c.bits.symm (zeros _) by
    simp [direction,vecBits,unitBit,h]; rfl).trans c.decode_zero

theorem direction_weight (p : I × Bits) : c.weight (direction c p p.1) = 1 := by
  rw [Codec.weight,direction_at,Equiv.apply_symm_apply,weight_unit]

theorem truncated_dir (p : I × Bits) (B : Finset I) :
    truncateAt B (direction c p) = if p.1 ∈ B then 0 else direction c p := by
  funext i
  by_cases h : i = p.1
  · subst i; by_cases hh : p.1 ∈ B <;> simp [truncateAt,hh]
  by_cases hh : p.1 ∈ B <;> simp [truncateAt,hh,direction_out c h]

variable [Fintype I] (G : (I → K) →+ (L → K))

def Robust := ∀ B : Finset I, 4*B.card ≤ Fintype.card I →
  Function.Surjective (fun x : I → K => G (truncateAt B x))

def imageDirection (p : I × Bits) := vecBits c L (G (direction c p))

theorem usable (hG : Robust G) (B : Finset I) (hB : 4*B.card ≤ Fintype.card I)
    (f : BoolFn (L × Bits)) (h₀ : f (zeros _) = false) (hf : ∃ x, f x = true) :
    ∃ p : I × Bits, p.1 ∉ B ∧ ∃ x, derivative (imageDirection c G p) f x = true := by
  let R := fun z : Cube (I × Bits) =>
    vecBits c L (G (truncateAt B ((vecBits c I).symm z)))
  let g := f ∘ R
  have he : g (zeros _) = false := by
    have hz : truncateAt B (0:I → K) = 0 := by funext i; simp [truncateAt]
    simp [g,R,hz,h₀]
  obtain ⟨x,hx⟩ := hf
  obtain ⟨y,hy⟩ := hG B hB ((vecBits c L).symm x)
  have hh : g (vecBits c I y) = true := by
    change G (truncateAt B y) = _ at hy
    simp [g,R,hy,hx]
  have hm : ¬∀ p z, g (flipBit p z) = g z := by
    intro h
    have := constant_of_flips h (vecBits c I y) (zeros _)
    rw [he,hh] at this
    contradiction
  push Not at hm
  obtain ⟨p,z,hz⟩ := hm
  change f (R (flipBit p z)) ≠ f (R z) at hz
  have hu : R (flipBit p z) = shift (R z) (vecBits c L (G (truncateAt B (direction c p)))) := by
    unfold R flipBit direction
    rw [symbol_shift,trunc_add,map_add,vec_add]
  rw [hu,truncated_dir] at hz
  split at hz
  · simp at hz
  rename_i hp
  exact ⟨p,hp,R z,by simpa [derivative,imageDirection,ne_comm] using hz⟩

end Juntas.Decoding
