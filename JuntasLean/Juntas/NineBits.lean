import Juntas.TwentyNine
import Juntas.Merge

/-! Little-endian bit coordinates for the actual nine-equation
transport. The auxiliary and public words use the same convention. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Arithmetic
open LWE

abbrev Axis := Fin 3 × Fin 3

def bundle (R : Type) [AddCommGroup R] : (Axis → R) ≃+ Nine R where
  toEquiv := ((Equiv.curry (Fin 3) (Fin 3) R).trans
    (Equiv.piCongrRight fun _ => three R)).trans (three (Tri R))
  map_add' _ _ := rfl

def word (b : ℕ) : Nine (Cyclic b) ≃ Cube (Axis × Fin b) :=
  (bundle (Cyclic b)).symm.toEquiv.trans (binaryVec b Axis).symm

variable {J α κ : Type} {b : ℕ}
    (e : Layout (Axis × Fin b) J κ α) (F : Nine (Cyclic b) → Bool) (S : Finset J)

theorem row_as_binary :
    rowFn e (word b) F S =
      rowFn e (binaryVec b Axis).symm (F ∘ bundle (Cyclic b)) S := by
  funext x
  unfold rowFn colTarget
  rw [Function.comp_apply,map_sub,map_sum]
  rfl

theorem nine_junta [DecidableEq α] :
    IsJunta (rowFn e (word b) F S) (9*b*(S.card+1)) :=
  row_junta _ _ _ _ (by simp [Axis])

theorem nine_witness [DecidableEq J] [DecidableEq α] [Fintype α] (h : 1 ≤ S.card)
    (i : α) (hi : Relevant (rowFn e (word b) F S) i) :
    ∃ s, s i = true ∧ hat (signBit ∘ rowFn e (word b) F S) s ≠ 0 ∧
      wt s ≤ 9*b + 9*S.card + 1 := by
  rw [row_as_binary] at hi ⊢
  simpa only [Axis,Fintype.card_prod,Fintype.card_fin,show 3*3=9 by decide] using
    arithmetic_29 e (F ∘ bundle (Cyclic b)) S h i hi

end Juntas.Arithmetic
