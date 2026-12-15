import Juntas.Half

/-! The high-bit partition and summation over the two half intervals. -/
noncomputable section
open Finset
namespace Juntas.LWE
variable {B C H q : ℕ} (m : Moduli B C H q) [NeZero q]

def high (q : ℕ) (a : Fin H) : ZMod q := low q a + H
def liftBit (q : ℕ) (b : Bool) (a : Fin H) := if b then high q a else low q a
def highBit (H : ℕ) (z : ZMod q) := decide (H ≤ z.val)

include m in
omit [NeZero q] in
theorem low_val (a : Fin H) : (low q a).val = a.val :=
  ZMod.val_natCast_of_lt (by have := m.half; omega)

include m in
omit [NeZero q] in
theorem high_val (a : Fin H) : (high q a).val = a.val + H := by
  rw [high,low,← Nat.cast_add,ZMod.val_natCast_of_lt (by have := m.half; omega)]

include m in
omit [NeZero q] in
theorem test_low (a : Fin H) : highBit H (low q a) = false := by
  rw [highBit,low_val m]; simp

include m in
omit [NeZero q] in
theorem test_high (a : Fin H) : highBit H (high q a) = true := by
  rw [highBit,high_val m]; simp

include m in
omit [NeZero q] in
theorem twice_H : (H:ZMod q)+H = 0 := by
  rw [← Nat.cast_add,← two_mul,← m.half,ZMod.natCast_self]

include m in
omit [NeZero q] in
theorem high_add (a : Fin H) : high q a + H = low q a := by
  rw [high,add_assoc,twice_H m,add_zero]

def halves (m : Moduli B C H q) : Bool × Fin H ≃ ZMod q where
  toFun x := liftBit q x.1 x.2
  invFun z := if h : z.val < H then (false,⟨z.val,h⟩)
    else (true,⟨z.val-H,by have := m.half; have := z.val_lt; omega⟩)
  left_inv x := by
    rcases x with ⟨_|_,a⟩
    · simp [liftBit,low_val m]
    · simp [liftBit,high_val m]
  right_inv z := by
    dsimp only
    split
    · simp [liftBit,low]
    rename_i h
    apply ZMod.val_injective
    simp [liftBit,high_val m]
    omega

include m in
theorem sum_halves (f : ZMod q → ℝ) :
    ∑ z, f z = ∑ a : Fin H, (f (low q a) + f (high q a)) := by
  rw [← (halves m).sum_comp,Fintype.sum_prod_type,Fintype.sum_bool,sum_add_distrib,add_comm]
  rfl

include m in
theorem highBit_shift (x : ZMod q) : highBit H (x+(H:ZMod q)) = !(highBit H x) := by
  obtain ⟨⟨_|_,a⟩,rfl⟩ := (halves m).surjective x
  · change highBit H (high q a) = !(highBit H (low q a))
    rw [test_high m,test_low m]; rfl
  change highBit H (high q a + (H:ZMod q)) = !(highBit H (high q a))
  rw [high_add m,test_low m,test_high m]; rfl

omit [NeZero q] in
theorem residue_lift {a : Fin H} (z : ZMod C) [NeZero C] (h : residue C a = z) :
    ∃ r : ZMod q, low q a = (z.val:ZMod q) + C*r := by
  have he : (((z.val:ℕ):ℤ) : ZMod C) = (((a.val:ℕ):ℤ) : ZMod C) := by
    rw [Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val,← h]
    rfl
  obtain ⟨r,hr⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ C).mp he
  have hh := congrArg (fun u : ℤ => (u:ZMod q)) hr
  dsimp only at hh
  push_cast at hh
  exact ⟨r,(sub_eq_iff_eq_add'.mp hh)⟩

end Juntas.LWE
