import Juntas.TwoColumns

/-! Lemma 23: the local 512-bit change of basis. The sharper upper
bound 15 is needed for excluding collisions with the radius-11 box. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding
variable {ι : Type} [Fintype ι]

theorem shear_drop (c : Cube ι) (A : Ones c → Cube (Zeros c))
    (hA : ∀ v, wt v ≤ 2 → wt (mat A v) ≤ 2*wt v)
    (e : Cube ι) (he : wt e ≤ 2) :
    wt c ≤ wt (shift c (shear c A e)) + 2 := by
  have hh := halves_wt c e
  rw [wt_shift_shear]
  have hl := wt_shift (halves c e).1 (mat A (halves c e).2)
  have hu := hA (halves c e).2 (by omega)
  omega

theorem word_basis (hb : Fintype.card ι = 512) (c : Cube ι) :
    ∃ M : Equiv.Perm (Cube ι), BinaryLinear M ∧
      ∀ e, wt e ≤ 2 →
        (wt (shift c (M e)) ≤ 11 ↔ wt c ≤ 11) ∧
        (wt c ≤ 13 → wt (shift c (M e)) ≤ 15) := by
  by_cases h : wt c ≤ 9 ∨ 14 ≤ wt c
  · refine ⟨Equiv.refl _,fun _ _ => rfl,fun e he => ?_⟩
    have hl := wt_shift c e
    have h' := wt_shift (shift c e) e
    rw [shift_assoc,shift_cancel,shift_zeros] at h'
    simp only [Equiv.refl_apply]
    omega
  have hn := wt_zeros_card c
  have ha := wt_ones c
  by_cases hw : wt c ≤ 11
  · obtain ⟨A,hA⟩ := even_columns (α := Zeros c) (β := Ones c) (by omega) (by omega)
    refine ⟨(shear_involutive c A).toPerm,shear_linear c A,fun e he => ?_⟩
    have ht := shear_short c A hA he
    change (wt (shift c (shear c A e)) ≤ 11 ↔ wt c ≤ 11) ∧
      (wt c ≤ 13 → wt (shift c (shear c A e)) ≤ 15)
    omega
  have hx := wt_zeros_card (negWord c)
  have hy := wt_ones (negWord c)
  rw [wt_negWord] at hy
  obtain ⟨A,h₁,h₂⟩ := pair_columns (α := Zeros (negWord c)) (β := Ones (negWord c))
    (by omega) (by omega)
  refine ⟨(shear_involutive (negWord c) A).toPerm,shear_linear _ _,fun e he => ?_⟩
  let z := shear (negWord c) A e
  have ht : wt (shift (negWord c) z) ≤ wt (negWord c) := shear_short _ A h₁ he
  have hl : wt (negWord c) ≤ wt (shift (negWord c) z) + 2 := shear_drop _ A h₂ e he
  have hv : shift (negWord c) z = negWord (shift c z) := by funext i; simp [shift,negWord]
  rw [hv,wt_negWord,wt_negWord] at ht hl
  have hh := wt_le (shift c z)
  change (wt (shift c z) ≤ 11 ↔ wt c ≤ 11) ∧ (wt c ≤ 13 → wt (shift c z) ≤ 15)
  omega

end Juntas.Decoding
