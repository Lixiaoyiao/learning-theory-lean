import Juntas.Universal
import Juntas.Volume

/-! Majority-preserving bases (Lemma 6). We prove the separation of
the short column sums using the exact binary-volume bound. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas

def maj {ι : Type} [Fintype ι] (x : Cube ι) : Bool :=
  decide (Fintype.card ι < 2 * wt x)

def oddSize (ι : Type) [Fintype ι] := Fintype.card ι % 2 = 1

theorem maj_negWord {ι : Type} [Fintype ι] (ho : oddSize ι) (x : Cube ι) :
    maj (negWord x) = !(maj x) := by
  have h := wt_le x
  unfold oddSize at ho
  unfold maj
  rw [wt_negWord]
  apply Bool.eq_iff_iff.mpr
  simp
  omega

theorem maj_balance {ι : Type} [Fintype ι] [DecidableEq ι] (ho : oddSize ι) :
    mass (fun x : Cube ι => maj x = true) = 1/2 := by
  let P := fun x : Cube ι => maj x = true
  let e : Equiv.Perm (Cube ι) := Function.Involutive.toPerm negWord negWord_neg
  have h : mass P = mass (fun x => ¬P x) := by
    apply avg_equiv e
    intro x
    have he : (¬P (e x)) ↔ P x := by
      change (¬maj (negWord x) = true) ↔ maj x = true
      rw [maj_negWord ho]
      simp
    by_cases hx : P x <;> simp [he,hx]
  rw [mass_not] at h
  change mass P = _
  linarith

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Ones (c : Cube ι) := {i : ι // c i = true}
abbrev Zeros (c : Cube ι) := {i : ι // ¬ c i = true}

def halves (c : Cube ι) : Cube ι ≃ Cube (Ones c) × Cube (Zeros c) :=
  Equiv.piEquivPiSubtypeProd (fun i => c i = true) (fun _ => Bool)

omit [DecidableEq ι] in
theorem halves_wt (c e : Cube ι) :
    wt (halves c e).1 + wt (halves c e).2 = wt e := by
  simp only [wt_sum]
  exact Fintype.sum_subtype_add_sum_subtype (fun i => c i = true)
    (fun i => if e i then (1:ℕ) else 0)

omit [DecidableEq ι] in
theorem wt_ones (c : Cube ι) : Fintype.card (Ones c) = wt c :=
  Fintype.card_subtype _

omit [DecidableEq ι] in
theorem wt_zeros_card (c : Cube ι) :
    Fintype.card (Zeros c) + Fintype.card (Ones c) = Fintype.card ι := by
  rw [Fintype.card_subtype_compl,wt_ones]
  exact Nat.sub_add_cancel (wt_le c)

def shear (c : Cube ι) (A : Ones c → Cube (Zeros c)) (e : Cube ι) : Cube ι :=
  (halves c).symm (shift (halves c e).1 (mat A (halves c e).2), (halves c e).2)

omit [DecidableEq ι] in
theorem shear_involutive (c : Cube ι) (A : Ones c → Cube (Zeros c)) :
    Function.Involutive (shear c A) := by
  intro e
  apply (halves c).injective
  simp only [shear,Equiv.apply_symm_apply]
  rw [shift_assoc,shift_cancel,shift_zeros]

omit [DecidableEq ι] in
theorem shear_linear (c : Cube ι) (A : Ones c → Cube (Zeros c)) :
    BinaryLinear (shear c A) := by
  have he (x y : Cube ι) : halves c (shift x y) =
      (shift (halves c x).1 (halves c y).1,shift (halves c x).2 (halves c y).2) := rfl
  intro x y
  apply (halves c).injective
  simp only [shear,he,Equiv.apply_symm_apply,mat_linear A _ _]
  rw [shift_assoc,shift_assoc,← shift_assoc (halves c y).1,
    shift_comm (halves c y).1,shift_assoc]

omit [DecidableEq ι] in
theorem wt_shift_shear (c : Cube ι) (A : Ones c → Cube (Zeros c)) (e : Cube ι) :
    wt (shift c (shear c A e)) =
    wt c - wt (shift (halves c e).1 (mat A (halves c e).2)) + wt (halves c e).2 := by
  have ho (x : Cube ι) : (halves c (shift c x)).1 = negWord (halves c x).1 := by
    funext j
    change (c j ^^ x j) = !(x j)
    simp [j.property]
  have hz (x : Cube ι) : (halves c (shift c x)).2 = (halves c x).2 := by
    funext j
    change (c j ^^ x j) = x j
    simp [j.property]
  rw [← halves_wt c,ho,hz,wt_negWord,wt_ones]
  simp only [shear,Equiv.apply_symm_apply]

omit [DecidableEq ι] in
theorem shear_short (c : Cube ι) {t : ℕ} (A : Ones c → Cube (Zeros c))
    (hA : ∀ v, wt v ≤ t → v ≠ zeros _ → t ≤ wt (mat A v))
    {e : Cube ι} (he : wt e ≤ t) :
    wt (shift c (shear c A e)) ≤ wt c := by
  rw [wt_shift_shear]
  have h := halves_wt c e
  have hle := wt_le (shift (halves c e).1 (mat A (halves c e).2))
  rw [wt_ones] at hle
  by_cases h0 : (halves c e).2 = zeros _
  · have := (wt_eq_zero _).mpr h0
    omega
  have ha := hA (halves c e).2 (by omega) h0
  have hb := wt_shift (halves c e).1 (shift (halves c e).1 (mat A (halves c e).2))
  rw [← shift_assoc,shift_cancel,zeros_shift] at hb
  omega

omit [DecidableEq ι] in
theorem majority_basis_zero (c : Cube ι) (hc : maj c = false)
    {t : ℕ} (ht : 64*t ≤ Fintype.card ι) :
    ∃ L : Equiv.Perm (Cube ι), BinaryLinear L ∧
      ∀ e, wt e ≤ t → maj (shift c (L e)) = false := by
  have hw : 2*wt c ≤ Fintype.card ι := by simpa [maj] using hc
  by_cases hsmall : 2*(wt c + t) ≤ Fintype.card ι
  · refine ⟨Equiv.refl _,fun _ _ => rfl,?_⟩
    intro e he
    have hh := wt_shift c e
    simp only [Equiv.refl_apply,maj,decide_eq_false_iff_not]
    omega
  have hcard := wt_zeros_card c
  have hon := wt_ones c
  have hroom := volume_room (Zeros c) (Ones c) t (by omega) (by omega) (by omega)
  obtain ⟨A,hA⟩ := avoids_matrix _ _ hroom
  refine ⟨Function.Involutive.toPerm _ (shear_involutive c A), shear_linear c A, ?_⟩
  intro e he
  have hf : ∀ v, wt v ≤ t → v ≠ zeros _ → t ≤ wt (mat A v) := by
    intro v hv hn
    have hh := hA v (mem_filter.mpr ⟨mem_univ _,hv⟩) hn
    exact (lt_of_not_ge fun h => hh (mem_filter.mpr ⟨mem_univ _,h⟩)).le
  have hl := shear_short c A hf he
  change maj (shift c (shear c A e)) = false
  simp only [maj,decide_eq_false_iff_not]
  omega

omit [DecidableEq ι] in
theorem majority_basis (ho : oddSize ι) (c : Cube ι) :
    ∃ L : Equiv.Perm (Cube ι), BinaryLinear L ∧
      ∀ e, wt e ≤ Fintype.card ι / 64 → maj (shift c (L e)) = maj c := by
  have ht : 64*(Fintype.card ι / 64) ≤ Fintype.card ι := by omega
  cases h : maj c with
  | false => exact majority_basis_zero c h ht
  | true =>
    obtain ⟨L,hl,hp⟩ := majority_basis_zero (negWord c) (by rw [maj_negWord ho,h];rfl) ht
    refine ⟨L,hl,fun e he => ?_⟩
    have eq : shift (negWord c) (L e) = negWord (shift c (L e)) := by
      funext i
      simp [shift,negWord]
    have hh := hp e he
    rw [eq,maj_negWord ho] at hh
    simpa using hh

end Juntas
