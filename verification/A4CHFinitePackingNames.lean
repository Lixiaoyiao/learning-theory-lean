import A4CHDiffuseFallbackTestFirst

/-! A Boolean finite-packing bound yields a checked finite covering list
of actual names, without assuming the elements were ground sets. -/

open Lattice A4Borel
open scoped Flypitch bSet

noncomputable section

namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def namedPackingSizeBound (A : bSet B) (m : ℕ) : B :=
  ⨅ F : Fin (m+1) → bSet B, ((⨅ i : Fin (m+1), F i ∈ᴮ A) ⊓
    ⨅ i : Fin (m+1), ⨅ j : Fin (m+1), ⨅ _ : i ≠ j, (F i =ᴮ F j)ᶜ) ⟹ (⊥ : B)

private def namedRemove (A x : bSet B) : bSet B :=
  bSet.subset.mk (u := A) (fun i => (A.func i =ᴮ x)ᶜ)

private theorem namedRemove_mem (A x y : bSet B) :
    (y ∈ᴮ namedRemove A x) = (y ∈ᴮ A) ⊓ (y =ᴮ x)ᶜ :=
  comprehension_mem_value A _ (bSet.B_ext_neg (h := bSet.B_ext_bv_eq_left)) y

private theorem namedPackingSizeBound_remove {Γ : B} {A x : bSet B} (m : ℕ)
    (hCap : Γ ≤ namedPackingSizeBound A (m+1)) (hx : Γ ≤ x ∈ᴮ A) :
    Γ ≤ namedPackingSizeBound (namedRemove A x) m := by
  apply le_iInf
  intro F
  rw [← deduction]
  let F' : Fin ((m+1)+1) → bSet B := Fin.cons x F
  let M := ⨅ i : Fin (m+1), F i ∈ᴮ namedRemove A x
  let P := ⨅ i : Fin (m+1), ⨅ j : Fin (m+1), ⨅ _ : i ≠ j, (F i =ᴮ F j)ᶜ
  let Δ := Γ ⊓ (M ⊓ P)
  have hMember (i : Fin (m+1)) : Δ ≤ (F i ∈ᴮ A) ⊓ (F i =ᴮ x)ᶜ :=
    (inf_le_right.trans (inf_le_left.trans (iInf_le _ i))).trans_eq (namedRemove_mem A x (F i))
  have hM : Δ ≤ ⨅ i : Fin ((m+1)+1), F' i ∈ᴮ A := by
    apply le_iInf
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact inf_le_left.trans hx
    · simpa only [F',Fin.cons_succ] using (hMember j).trans inf_le_left
  have hP : Δ ≤ ⨅ i : Fin ((m+1)+1), ⨅ j : Fin ((m+1)+1), ⨅ _ : i ≠ j, (F' i =ᴮ F' j)ᶜ := by
    apply le_iInf
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · apply le_iInf
      intro j
      refine Fin.cases ?_ (fun l => ?_) j
      · exact le_iInf fun hn => (hn rfl).elim
      · apply le_iInf
        intro _
        simpa only [F',Fin.cons_zero,Fin.cons_succ,bSet.bv_eq_symm] using
          (hMember l).trans inf_le_right
    · apply le_iInf
      intro j
      refine Fin.cases ?_ (fun l => ?_) j
      · exact le_iInf fun _ => by
          simpa only [F',Fin.cons_zero,Fin.cons_succ] using (hMember k).trans inf_le_right
      · apply le_iInf
        intro hn
        have hkl : k ≠ l := fun he => hn (congrArg Fin.succ he)
        have hK : Δ ≤ (F k =ᴮ F l)ᶜ :=
          inf_le_right.trans (inf_le_right.trans (((iInf_le (fun i => ⨅ j, ⨅ _ : i ≠ j,
            (F i =ᴮ F j)ᶜ) k).trans (iInf_le _ l)).trans (iInf_le _ hkl)))
        simpa only [F',Fin.cons_succ] using hK
  exact (le_inf (inf_le_left.trans (hCap.trans (iInf_le _ F'))) (le_inf hM hP)).trans bv_imp_elim

/-- A family with a finite Boolean packing bound is covered by that many
chosen names on the same condition. The names may mix different points. -/
theorem exists_namedPackingCover {Γ : B} {A : bSet B} (m : ℕ)
    (hCap : Γ ≤ namedPackingSizeBound A m) :
    ∃ F : Fin m → bSet B, Γ ≤ ⨅ x : bSet B, (x ∈ᴮ A) ⟹ ⨆ i : Fin m, (x =ᴮ F i) := by
  induction m generalizing Γ A with
  | zero =>
    refine ⟨Fin.elim0,le_iInf fun x => ?_⟩
    rw [← deduction]
    have h := hCap.trans (iInf_le _ (fun _ : Fin 1 => x))
    refine ((le_inf (inf_le_left.trans h) (le_inf (le_iInf fun _ => inf_le_right) ?_)).trans bv_imp_elim).trans bot_le
    apply le_iInf
    intro i
    apply le_iInf
    intro j
    apply le_iInf
    intro hij
    exact (hij (Fin.ext (by omega))).elim
  | succ m ih =>
    let Δ := Γ ⊓ bSet.exists_mem A
    obtain ⟨y,hy⟩ := bSet.exists_convert (show Δ ≤ ⨆ y : bSet B, y ∈ᴮ A from inf_le_right) bSet.B_ext_mem_left
    obtain ⟨F,hF⟩ := ih (namedPackingSizeBound_remove m (inf_le_left.trans hCap) hy)
    refine ⟨Fin.cons y F,le_iInf fun x => ?_⟩
    rw [← deduction]
    let Ω := Γ ⊓ (x ∈ᴮ A)
    let e := x =ᴮ y
    have hΩ : Ω ≤ Δ := le_inf inf_le_left (inf_le_right.trans (le_iSup (fun x : bSet B => x ∈ᴮ A) x))
    have hpart : Ω = (Ω ⊓ e) ⊔ (Ω ⊓ eᶜ) := by rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
    change Ω ≤ _
    rw [hpart]
    apply sup_le
    · exact le_iSup_of_le 0 (by simpa only [Fin.cons_zero] using (inf_le_right : Ω ⊓ e ≤ e))
    · have hx : Ω ⊓ eᶜ ≤ x ∈ᴮ namedRemove A y := by
        rw [namedRemove_mem]
        exact le_inf (inf_le_left.trans inf_le_right) inf_le_right
      refine ((le_inf (inf_le_left.trans (hΩ.trans (hF.trans (iInf_le _ x)))) hx).trans bv_imp_elim).trans ?_
      apply iSup_le
      intro j
      exact le_iSup_of_le j.succ (by simp only [Fin.cons_succ,le_rfl])

#print axioms exists_namedPackingCover

end A4CH


