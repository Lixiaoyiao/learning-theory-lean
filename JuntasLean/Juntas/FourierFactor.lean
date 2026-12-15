import Juntas.DualWords

/-! A nonzero Walsh coefficient is trivial on every period of the
function. With a linear right inverse this factors the character
through the syndrome. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding

variable {α : Type} [Fintype α] [DecidableEq α]

theorem period_character {g : Cube α → ℝ} {s : Cube α} (hs : hat g s ≠ 0)
    {z : Cube α} (hz : ∀ x, g (shift x z) = g x) : parity s z = false := by
  have he : hat g s = hat g s * chi s z := by
    rw [hat,← avg_mul_right]
    refine Eq.trans (avg_equiv (shift_involutive z).toPerm _
      (fun x => g x * chi s x * chi s z) ?_) rfl
    intro x
    change g x * chi s x = g (shift x z) * chi s (shift x z) * chi s z
    rw [hz,chi_shift,mul_assoc,mul_assoc (chi s x),← sq,chi_sq,mul_one]
  have hh : chi s z = 1 := mul_left_cancel₀ hs (he.symm.trans (mul_one _).symm)
  apply signBit_injective
  rw [parity_sign,hh]
  rfl

variable {Y : Type} [AddCommGroup Y] [Module F2 Y]
def sectionFunctional (s : Cube α) (E : Y → Cube α) (he : ∀ x y, E (x+y) = shift (E x) (E y)) :
    Dual2 Y where
  toFun x := digit2.symm (parity s (E x))
  map_add' x y := by rw [he,parity_shift,digit_xor]
  map_smul' a x := by
    have hz : E 0 = zeros _ := by simpa using he 0 0
    have hp : parity s (zeros _) = false := by rw [parity_symm,parity_zero]
    rcases f2_cases a with rfl|rfl <;> simp [hz,hp,digit_symm_zero]

theorem factor_character (F : Cube α → Y) (E : Y → Cube α)
    (ha : ∀ x y, F (shift x y) = F x + F y)
    (he : ∀ x y, E (x+y) = shift (E x) (E y))
    (hi : ∀ y, F (E y) = y) (h₂ : ∀ y : Y, y+y = 0)
    (g : Y → ℝ) {s : Cube α} (hs : s ≠ zeros _) (hh : hat (g ∘ F) s ≠ 0) :
    ∃ l : Dual2 Y, l ≠ 0 ∧ ∀ i, digit2 (l (F (unitBit i))) = s i := by
  let l := sectionFunctional s E he
  have h (x : Cube α) : digit2 (l (F x)) = parity s x := by
    have hz : ∀ y, (g ∘ F) (shift y (shift x (E (F x)))) = (g ∘ F) y := by
      intro y
      rw [Function.comp_apply,Function.comp_apply,ha,ha,hi,h₂,add_zero]
    have hp := period_character hh hz
    rw [parity_shift] at hp
    change digit2 (digit2.symm _) = _
    rw [Equiv.apply_symm_apply]
    symm
    simpa using hp
  have h' (i) : digit2 (l (F (unitBit i))) = s i := by
    rw [h]
    apply signBit_injective
    rw [parity_sign,chi_unitBit]
  refine ⟨l,?_,h'⟩
  intro hl
  apply hs
  funext i
  rw [← h' i,hl]
  exact digit_zero

end Juntas.Decoding
