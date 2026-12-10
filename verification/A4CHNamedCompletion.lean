import A4CHAtomicFiberAdmissible

/-! Actual completion of a named sigma algebra and countably supported
sets used in the atomic part of the training probability. -/

open Lattice A4Borel A4CodedNull
open scoped Flypitch bSet

noncomputable section

namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def namedAgreesOff (P Q E : bSet B) : B :=
  ⨅ x : bSet B, ((x ∈ᴮ E)ᶜ) ⟹ biimp (x ∈ᴮ P) (x ∈ᴮ Q)

private theorem namedAgreesOff_ext (Q E : bSet B) :
    bSet.B_ext (fun P => namedAgreesOff P Q E) :=
  bSet.B_ext_iInf (h := fun _ => bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ :=
    bSet.B_ext_inf (bSet.B_ext_imp (h₁ := bSet.B_ext_mem_right) (h₂ := bSet.B_ext_const))
      (bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := bSet.B_ext_mem_right))))

private theorem namedAgreesOff_second_ext (P E : bSet B) :
    bSet.B_ext (fun Q => namedAgreesOff P Q E) :=
  bSet.B_ext_iInf (h := fun _ => bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ :=
    bSet.B_ext_inf (bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := bSet.B_ext_mem_right))
      (bSet.B_ext_imp (h₁ := bSet.B_ext_mem_right) (h₂ := bSet.B_ext_const))))

private theorem namedAgreesOff_exception_ext (P Q : bSet B) :
    bSet.B_ext (namedAgreesOff P Q) :=
  bSet.B_ext_iInf (h := fun _ => bSet.B_ext_imp
    (h₁ := bSet.B_ext_neg (h := bSet.B_ext_mem_right)) (h₂ := bSet.B_ext_const))

def namedCompletedFamily (X S N : bSet B) : bSet B :=
  let U := bSet.bv_powerset X
  bSet.subset.mk (u := U) (fun k =>
    ⨆ Q : bSet B, (Q ∈ᴮ S) ⊓ ⨆ E : bSet B, (E ∈ᴮ N) ⊓ namedAgreesOff (U.func k) Q E)

theorem namedCompletedFamily_mem (X S N P : bSet B) :
    (P ∈ᴮ namedCompletedFamily X S N) = (P ∈ᴮ bSet.bv_powerset X) ⊓
      ⨆ Q : bSet B, (Q ∈ᴮ S) ⊓ ⨆ E : bSet B, (E ∈ᴮ N) ⊓ namedAgreesOff P Q E :=
  comprehension_mem_value _ _ (bSet.B_ext_iSup (h := fun Q => bSet.B_ext_inf bSet.B_ext_const
    (bSet.B_ext_iSup (h := fun E => bSet.B_ext_inf bSet.B_ext_const (namedAgreesOff_ext Q E))))) P

theorem namedUnion₂_null {Γ : B} {N P Q : bSet B}
    (hN : Γ ≤ sigmaIdealClosureValue N) (hP : Γ ≤ P ∈ᴮ N) (hQ : Γ ≤ Q ∈ᴮ N) :
    Γ ≤ namedUnion₂ P Q ∈ᴮ N := by
  let F (n : ℕ) := if n = 0 then P else Q
  have h (n : ℕ) : Γ ≤ F n ∈ᴮ N := by by_cases hn : n = 0 <;> simp [F,hn,hP,hQ]
  have hMem (x : bSet B) : (x ∈ᴮ namedIndexedUnion F) = (x ∈ᴮ namedUnion₂ P Q) := by
    rw [namedIndexedUnion_mem,namedUnion₂_mem]
    apply le_antisymm
    · exact iSup_le fun n => by by_cases hn : n = 0 <;> simp [F,hn]
    · exact sup_le (le_iSup_of_le 0 (by simp [F])) (le_iSup_of_le 1 (by simp [F]))
  have he : Γ ≤ namedIndexedUnion F =ᴮ namedUnion₂ P Q := by
    apply bSet.subset_ext
    · rw [bSet.subset_unfold']
      exact le_iInf fun z => by rw [hMem,ba_imp_self]; exact le_top
    · rw [bSet.subset_unfold']
      exact le_iInf fun z => by rw [hMem,ba_imp_self]; exact le_top
  exact bSet.mem_congr he bSet.bv_refl (namedIndexedUnion_null F hN h)

theorem namedAgreesOff_trans {Γ : B} {P Q R E F : bSet B}
    (hPQ : Γ ≤ namedAgreesOff P Q E) (hQR : Γ ≤ namedAgreesOff Q R F) :
    Γ ≤ namedAgreesOff P R (namedUnion₂ E F) := by
  apply le_iInf
  intro x
  rw [← deduction,namedUnion₂_mem,compl_sup]
  let Δ := Γ ⊓ ((x ∈ᴮ E)ᶜ ⊓ (x ∈ᴮ F)ᶜ)
  have ha : Δ ≤ biimp (x ∈ᴮ P) (x ∈ᴮ Q) := (le_inf
    (inf_le_left.trans (hPQ.trans (iInf_le _ x))) (inf_le_right.trans inf_le_left)).trans bv_imp_elim
  have hb : Δ ≤ biimp (x ∈ᴮ Q) (x ∈ᴮ R) := (le_inf
    (inf_le_left.trans (hQR.trans (iInf_le _ x))) (inf_le_right.trans inf_le_right)).trans bv_imp_elim
  apply le_inf
  · rw [← deduction]
    have hc : Δ ⊓ (x ∈ᴮ P) ≤ x ∈ᴮ Q :=
      (le_inf (inf_le_left.trans (ha.trans biimp_mp)) inf_le_right).trans bv_imp_elim
    exact (le_inf (inf_le_left.trans (hb.trans biimp_mp)) hc).trans bv_imp_elim
  · rw [← deduction]
    have hc : Δ ⊓ (x ∈ᴮ R) ≤ x ∈ᴮ Q :=
      (le_inf (inf_le_left.trans (hb.trans biimp_mpr)) inf_le_right).trans bv_imp_elim
    exact (le_inf (inf_le_left.trans (ha.trans biimp_mpr)) hc).trans bv_imp_elim

theorem namedCompletedFamily_contains {Γ : B} {X S N P : bSet B}
    (hS : Γ ≤ sigmaFamilyValue X S) (hP : Γ ≤ P ∈ᴮ S) (hE : Γ ≤ (∅ : bSet B) ∈ᴮ N) :
    Γ ≤ P ∈ᴮ namedCompletedFamily X S N := by
  rw [namedCompletedFamily_mem]
  refine le_inf (bSet.mem_of_mem_subset (hS.trans (inf_le_left.trans (inf_le_left.trans inf_le_left))) hP)
    (le_iSup_of_le P (le_inf hP (le_iSup_of_le ∅ (le_inf hE ?_))))
  apply le_iInf
  intro x
  exact deduction.mp (le_top.trans (by simp [biimp]))

theorem namedCompletedFamily_modify {Γ : B} {X S N P Q E : bSet B}
    (hN : Γ ≤ sigmaIdealClosureValue N) (hQ : Γ ≤ Q ∈ᴮ namedCompletedFamily X S N)
    (hP : Γ ≤ P ⊆ᴮ X) (hE : Γ ≤ E ∈ᴮ N) (hEq : Γ ≤ namedAgreesOff P Q E) :
    Γ ≤ P ∈ᴮ namedCompletedFamily X S N := by
  rw [namedCompletedFamily_mem] at hQ ⊢
  let T (R : bSet B) := (R ∈ᴮ S) ⊓ ⨆ F : bSet B, (F ∈ᴮ N) ⊓ namedAgreesOff Q R F
  have hExt : bSet.B_ext T :=
    bSet.B_ext_inf bSet.B_ext_mem_left (bSet.B_ext_iSup (h := fun F => bSet.B_ext_inf
      bSet.B_ext_const (namedAgreesOff_second_ext Q F)))
  obtain ⟨R,hR⟩ := bSet.exists_convert (hQ.trans inf_le_right) hExt
  obtain ⟨F,hF⟩ := bSet.exists_convert (hR.trans inf_le_right)
    (bSet.B_ext_inf bSet.B_ext_mem_left (namedAgreesOff_exception_ext Q R))
  exact le_inf (bSet.bv_powerset_spec.mp hP)
    (le_iSup_of_le R (le_inf (hR.trans inf_le_left) (le_iSup_of_le (namedUnion₂ E F)
      (le_inf (namedUnion₂_null hN hE (hF.trans inf_le_left)) (namedAgreesOff_trans hEq (hF.trans inf_le_right))))))

private def namedSingletonRelations (X U : bSet B) : bSet B :=
  namedPairRelation U X (fun i x => x =ᴮ i)

private theorem namedSingletonRelations_pair (X U i x : bSet B) :
    (bSet.pair i x ∈ᴮ namedSingletonRelations X U) = ((i ∈ᴮ U) ⊓ (x ∈ᴮ X)) ⊓ (x =ᴮ i) :=
  namedPairRelation_mem U X _ (fun _ => bSet.B_ext_bv_eq_right) (fun _ => bSet.B_ext_bv_eq_left) i x

/-- Every internally countable subset of a carrier with measurable
singletons belongs to its named sigma algebra. -/
theorem countableNamedSubset_sigma {Γ : B} {X S U : bSet B}
    (hS : Γ ≤ sigmaFamilyValue X S) (hSub : Γ ≤ U ⊆ᴮ X)
    (hCount : Γ ≤ bSet.injects_into U bSet.omega)
    (hSingleton : Γ ≤ ⨅ i : bSet B, (i ∈ᴮ X) ⟹ (({i} : bSet B) ∈ᴮ S)) :
    Γ ≤ U ∈ᴮ S := by
  let R := namedSingletonRelations X U
  have hSec : Γ ≤ ⨅ i : bSet B, (i ∈ᴮ U) ⟹ (namedRelationSection X R i ∈ᴮ S) := by
    apply le_iInf
    intro i
    rw [← deduction]
    let Δ := Γ ⊓ (i ∈ᴮ U)
    have hX : Δ ≤ i ∈ᴮ X := bSet.mem_of_mem_subset (inf_le_left.trans hSub) inf_le_right
    have hm : Δ ≤ ({i} : bSet B) ∈ᴮ S :=
      (le_inf (inf_le_left.trans (hSingleton.trans (iInf_le _ i))) hX).trans bv_imp_elim
    have he : Δ ≤ ({i} : bSet B) =ᴮ namedRelationSection X R i := by
      apply bSet.subset_ext
      · rw [bSet.subset_unfold']
        apply le_iInf
        intro x
        rw [← deduction,namedRelationSection_mem,namedSingletonRelations_pair]
        have heX : Δ ⊓ (x ∈ᴮ ({i} : bSet B)) ≤ x =ᴮ i := bSet.eq_mem_singleton inf_le_right
        have hx := bSet.mem_congr (bSet.bv_symm heX) bSet.bv_refl (inf_le_left.trans hX)
        exact le_inf hx (le_inf (le_inf (inf_le_left.trans inf_le_right) hx) heX)
      · rw [bSet.subset_unfold']
        apply le_iInf
        intro x
        rw [← deduction,namedRelationSection_mem,namedSingletonRelations_pair]
        exact bSet.mem_singleton_of_eq (bSet.bv_symm (inf_le_right.trans (inf_le_right.trans inf_le_right)))
    exact bSet.mem_congr he bSet.bv_refl hm
  have he : Γ ≤ namedBadUnion X U R =ᴮ U := by
    apply bSet.subset_ext
    · rw [bSet.subset_unfold']
      apply le_iInf
      intro x
      rw [← deduction,namedBadUnion_mem,inf_iSup_eq',inf_iSup_eq']
      apply iSup_le
      intro i
      rw [namedSingletonRelations_pair]
      exact bSet.mem_congr (bSet.bv_symm (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_right))))
        bSet.bv_refl (inf_le_right.trans (inf_le_right.trans inf_le_left))
    · rw [bSet.subset_unfold']
      apply le_iInf
      intro x
      rw [← deduction,namedBadUnion_mem]
      have hx : Γ ⊓ (x ∈ᴮ U) ≤ x ∈ᴮ X := bSet.mem_of_mem_subset (inf_le_left.trans hSub) inf_le_right
      refine le_inf hx (le_iSup_of_le x (le_inf inf_le_right ?_))
      rw [namedSingletonRelations_pair]
      exact le_inf (le_inf inf_le_right hx) bSet.bv_refl
  exact bSet.mem_congr he bSet.bv_refl (namedSectionUnion_sigma hS hCount hSec)

#print axioms namedCompletedFamily_modify
#print axioms countableNamedSubset_sigma

end A4CH


