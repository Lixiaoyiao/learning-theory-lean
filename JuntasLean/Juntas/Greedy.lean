import Juntas.MajorityBasis

/-! Constructing the shear columns one at a time. The forbidden set at a
stage is a finite image of a subset of the product of the two cubes.
The candidate pool and this product both have cardinality ≤ 2^b. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

def forbidden (A : β → Cube α) (t : ℕ) : Finset (Cube β) :=
  ((ball α t) ×ˢ (ball β t)).image fun p => shift (mat A p.1) p.2

/-- A step that updates a single column. -/
def setColumn (A : β → Cube α) (i : α) (w : Cube β) : β → Cube α :=
  fun j k => if k = i then w j else A j k

def Clean (A : β → Cube α) (S : Finset α) (t : ℕ) : Prop :=
  (∀ i ∉ S, ∀ j, A j i = false) ∧
  ∀ x, supp x ⊆ S → wt x ≤ t → x ≠ zeros _ → t < wt (mat A x)

inductive Greedy (t : ℕ) : Finset α → (β → Cube α) → Prop where
  | start : Greedy t ∅ (fun _ => zeros α)
  | extend {S A i w} : Greedy t S A → i ∉ S → w ∉ forbidden A t →
      Greedy t (insert i S) (setColumn A i w)

theorem forbidden_size (A : β → Cube α) (t : ℕ) :
    (forbidden A t).card ≤ (ball α t).card * (ball β t).card := by
  unfold forbidden
  apply card_image_le.trans
  rw [card_product]

omit [Fintype β] [DecidableEq β] in
theorem mat_setColumn (A : β → Cube α) (i : α) (w : Cube β) (x : Cube α)
    (hz : ∀ j, A j i = false) :
    mat (setColumn A i w) x = if x i then shift (mat A x) w else mat A x := by
  funext j
  have hh : setColumn A i w j = if w j then flipBit i (A j) else A j := by
    funext k
    by_cases hk : k = i
    · subst k
      cases he : w j <;> simp [setColumn,he,hz]
    cases he : w j <;> simp [setColumn,hk,flipBit_other hk]
  cases hx : x i
  · simp only [mat,hh,Bool.false_eq_true,if_false]
    split
    · rw [parity_symm,flipBit,parity_shift]
      have h0 : parity x (unitBit i) = false := by
        apply signBit_injective
        rw [parity_sign,chi_unitBit,hx]
      rw [h0, Bool.xor_false, parity_symm]
    exact rfl
  · simp only [mat,hh,if_true,shift]
    cases hw : w j <;> simp [parity_symm _ x,parity_flip hx]

theorem clean_extend {A : β → Cube α} {S : Finset α} {t : ℕ} (h : Clean A S t)
    {i : α} {w : Cube β} (hi : i ∉ S) (hw : w ∉ forbidden A t) :
    Clean (setColumn A i w) (insert i S) t := by
  constructor
  · intro k hk j
    obtain ⟨hki,hkS⟩ := not_or.mp (mt mem_insert.mpr hk)
    simp [setColumn,hki,h.1 k hkS]
  intro x hsub hwt hx
  rw [mat_setColumn _ _ _ _ (h.1 i hi)]
  split
  · by_contra! hle
    apply hw
    apply mem_image.mpr
    exact ⟨(x,shift (mat A x) w),
      mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hwt⟩,mem_filter.mpr ⟨mem_univ _,hle⟩⟩,
      by dsimp; rw [← shift_assoc,shift_cancel,zeros_shift]⟩
  · rename_i hxi
    exact h.2 x (fun j hj => (mem_insert.mp (hsub hj)).resolve_left (by
      rintro rfl; exact hxi (mem_supp.mp hj))) hwt hx

theorem Greedy.clean {t : ℕ} {S : Finset α} {A : β → Cube α} (hg : Greedy t S A) :
    Clean A S t := by
  induction hg with
  | start =>
    refine ⟨fun _ _ _ => rfl, ?_⟩
    intro x hx _ hn
    have h := subset_empty.mp hx
    exact (hn ((wt_eq_zero x).mp (card_eq_zero.mpr h))).elim
  | extend _ hi hw ih => exact clean_extend ih hi hw

theorem greedy_exists {t : ℕ} (h : (ball α t).card * (ball β t).card < 2 ^ Fintype.card β)
    (S : Finset α) : ∃ A : β → Cube α, Greedy t S A := by
  induction S using Finset.induction_on with
  | empty => exact ⟨_, Greedy.start⟩
  | @insert i S hi ih =>
    obtain ⟨A,hA⟩ := ih
    have hex : ∃ w, w ∉ forbidden A t := by
      by_contra! hn
      have he := eq_univ_of_forall hn
      have he' := lt_of_le_of_lt (forbidden_size A t) h
      rw [he,card_univ] at he'
      simp [Cube] at he'
    obtain ⟨w,hw⟩ := hex
    exact ⟨_,Greedy.extend hA hi hw⟩

theorem greedy_basis {ι : Type} [Fintype ι] (c : Cube ι)
    (h : 31*Fintype.card ι ≤ 64*wt c) (hc : 0 < wt c) :
    let t := Fintype.card ι / 64
    ∃ A : Ones c → Cube (Zeros c), Greedy t univ A ∧
      BinaryLinear (shear c A) ∧ Function.Involutive (shear c A) ∧
      ∀ e, wt e ≤ t → wt (shift c (shear c A e)) ≤ wt c := by
  have ht := wt_zeros_card c
  have hw := wt_ones c
  have hv := volume_room (Zeros c) (Ones c) (Fintype.card ι / 64)
    (by omega) (by omega) (by omega)
  obtain ⟨A,hA⟩ := greedy_exists hv univ
  exact ⟨A,hA,shear_linear c A,shear_involutive c A,fun _ he => shear_short _ _
    (fun x hx hn => (hA.clean.2 x (subset_univ _) hx hn).le) he⟩

end Juntas
