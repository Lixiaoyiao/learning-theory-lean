import LeanPapers.DirectSums.Risk.CayleyMark
import Mathlib.Algebra.Group.Opposite

/-! The permutation-group coordinate and the two homomorphisms read from it. -/

namespace LeanPapers.DirectSums.Risk.CayleyMark

open MulOpposite

section

variable {A B C : Type*} [DecidableEq A] [Group B] [Group C]

/-- Opposite multiplication reads letters in the written order. -/
def coordinateGen (s : A) (base : A → B) (mark : B → C) (a : A) :
    (Equiv.Perm (B × C))ᵐᵒᵖ := op (stepPerm s base mark a)

theorem coordinateGen_involutive (s : A) (base : A → B) (mark : B → C)
    (hs : ∀ a, base a * base a = 1) (hm : ∀ b, mark b * mark b = 1) (a : A) :
    coordinateGen s base mark a * coordinateGen s base mark a = 1 := by
  apply MulOpposite.unop_injective
  apply Equiv.ext
  intro x
  obtain ⟨b,c⟩ := x
  change stepPerm s base mark a (stepPerm s base mark a (b,c)) = (b,c)
  by_cases h : a = s <;> simp [stepPerm,h,mul_assoc,hs,hm]

theorem coordinateGen_wordValue (s : A) (base : A → B) (mark : B → C)
    (w : List A) (x : B × C) :
    (wordValue (coordinateGen s base mark) w).unop x = wordRead s base mark w x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    change (wordValue (coordinateGen s base mark) w).unop (stepPerm s base mark a x) = _
    exact ih _

/-- Every word updates the base by multiplication with the deletion of
its distinguished letter. -/
theorem wordRead_base (s : A) (base : A → B) (mark : B → C) (hs : base s = 1)
    (w : List A) (x : B × C) :
    (wordRead s base mark w x).1 = x.1 * wordValue base w := by
  induction w generalizing x with
  | nil => simp [wordRead,wordValue]
  | cons a w ih =>
    change (wordRead s base mark w (stepPerm s base mark a x)).1 =
      x.1 * (base a * wordValue base w)
    rw [ih]
    obtain ⟨b,c⟩ := x
    by_cases h : a = s
    · subst a
      simp [stepPerm,hs]
    · simp [stepPerm,h,mul_assoc]

/-- The mark register is translated on the right by the same element
regardless of its initial value. -/
theorem wordRead_markLeft (s : A) (base : A → B) (mark : B → C)
    (w : List A) (b : B) (c h : C) :
    wordRead s base mark w (b,c*h) =
      ((wordRead s base mark w (b,h)).1,c*(wordRead s base mark w (b,h)).2) := by
  induction w generalizing b c h with
  | nil => rfl
  | cons a w ih =>
    by_cases ha : a = s
    · subst a
      change wordRead s base mark w (stepPerm s base mark s (b,c*h)) =
        ((wordRead s base mark w (stepPerm s base mark s (b,h))).1,
          c*(wordRead s base mark w (stepPerm s base mark s (b,h))).2)
      simpa [stepPerm,mul_assoc] using ih b c (h * mark b)
    · change wordRead s base mark w (stepPerm s base mark a (b,c*h)) =
        ((wordRead s base mark w (stepPerm s base mark a (b,h))).1,
          c*(wordRead s base mark w (stepPerm s base mark a (b,h))).2)
      simpa [stepPerm,ha] using ih (b * base a) c h

end

section

variable {H B C : Type*} [Group H] [Group B] [Group C]

/-- Translation in the first register defines the ordinary deletion map. -/
def baseHom (action : H →* (Equiv.Perm (B × C))ᵐᵒᵖ)
    (hbase : ∀ g : H, ∀ x : B × C, ((action g).unop x).1 =
      x.1 * ((action g).unop (1,1)).1) :
    H →* B where
  toFun g := ((action g).unop (1,1)).1
  map_one' := by rw [map_one]; rfl
  map_mul' g k := by
    rw [map_mul]
    change ((action k).unop ((action g).unop (1,1))).1 = _
    exact hbase k _

/-- On a subgroup fixing the initial base, the mark register induces a
group homomorphism. -/
def markHom (action : H →* (Equiv.Perm (B × C))ᵐᵒᵖ) (b : B)
    (hfix : ∀ g : H, ((action g).unop (b,1)).1 = b)
    (hmark : ∀ g : H, ∀ m : C, ((action g).unop (b,m)).2 =
      m * ((action g).unop (b,1)).2) : H →* C where
  toFun g := ((action g).unop (b,1)).2
  map_one' := by rw [map_one]; rfl
  map_mul' g k := by
    rw [map_mul]
    change ((action k).unop ((action g).unop (b,1))).2 = _
    have he : (action g).unop (b,1) = (b,((action g).unop (b,1)).2) :=
      Prod.ext (hfix g) rfl
    conv_lhs => rw [he]
    exact hmark k _

end

end LeanPapers.DirectSums.Risk.CayleyMark
