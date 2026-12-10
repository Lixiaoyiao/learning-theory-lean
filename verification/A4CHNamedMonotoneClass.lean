import A4CHNamedMonotoneHull

/-! The monotone class theorem in an arbitrary Boolean-valued set
model. Fixed complements and intersections act on actual named sets.
The last step uses the model's countable sequence names. -/

open Lattice A4Borel A4CodedNull
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedMonotoneHull_complement {G : B} {X A : bSet B}
    (hSub : G ≤ A ⊆ᴮ bSet.bv_powerset X) (hComp : G ≤ namedMonotoneComplementValue X A) :
    G ≤ namedMonotoneComplementValue X (namedMonotoneHull X A) := by
  let M := namedMonotoneHull X A
  let F := namedRelativeComplement X
  let R := namedMonotoneStablePart M F
  have hAM := namedMonotoneHull_contains hSub
  have hR (U : bSet B) : (U ∈ᴮ R) = (U ∈ᴮ M) ⊓ (F U ∈ᴮ M) :=
    namedMonotoneStablePart_mem M F U (fun h => namedComplement_congr h)
  have hAR : G ≤ A ⊆ᴮ R := by
    apply namedEvent_subset_of_mem
    intro U
    rw [hR]
    exact le_inf (bSet.mem_of_mem_subset (inf_le_left.trans hAM) inf_le_right)
      (bSet.mem_of_mem_subset (inf_le_left.trans hAM)
        (namedMonotoneComplement_apply (inf_le_left.trans hComp) inf_le_right))
  have hMR := namedMonotoneHull_minimal hAR (namedStablePart_complement_monotone
    (le_top.trans (namedMonotoneHull_monotone X A)) : G ≤ namedMonotoneClassValue X R)
  apply le_iInf
  intro U
  rw [← deduction]
  exact ((bSet.mem_of_mem_subset (inf_le_left.trans hMR) inf_le_right).trans_eq (hR U)).trans inf_le_right

theorem namedMonotoneHull_intersection {G : B} {X A : bSet B}
    (hSub : G ≤ A ⊆ᴮ bSet.bv_powerset X) (hInt : G ≤ namedMonotoneIntersectionValue A) :
    G ≤ namedMonotoneIntersectionValue (namedMonotoneHull X A) := by
  let M := namedMonotoneHull X A
  have hAM := namedMonotoneHull_contains hSub
  let R (U : bSet B) := namedMonotoneStablePart M (namedEventIntersection U)
  have hR (U V : bSet B) : (V ∈ᴮ R U) = (V ∈ᴮ M) ⊓ (namedEventIntersection U V ∈ᴮ M) :=
    namedMonotoneStablePart_mem M _ V (fun h => namedIntersection_congr h)
  have hFirst {D : B} (U : bSet B) (hDG : D ≤ G) (hU : D ≤ U ∈ᴮ A) : D ≤ M ⊆ᴮ R U := by
    apply namedMonotoneHull_minimal ?_ (namedStablePart_intersection_monotone U
      (le_top.trans (namedMonotoneHull_monotone X A)))
    apply namedEvent_subset_of_mem
    intro V
    rw [hR]
    have hDst : D ⊓ (V ∈ᴮ A) ≤ G := inf_le_left.trans hDG
    exact le_inf (bSet.mem_of_mem_subset (hDst.trans hAM) inf_le_right)
      (bSet.mem_of_mem_subset (hDst.trans hAM)
        (namedMonotoneIntersection_apply (hDst.trans hInt) (inf_le_left.trans hU) inf_le_right))
  have hRest {D : B} (U : bSet B) (hDG : D ≤ G) (hU : D ≤ U ∈ᴮ M) : D ≤ M ⊆ᴮ R U := by
    apply namedMonotoneHull_minimal ?_ (namedStablePart_intersection_monotone U
      (le_top.trans (namedMonotoneHull_monotone X A)))
    apply namedEvent_subset_of_mem
    intro V
    rw [hR]
    have hDst : D ⊓ (V ∈ᴮ A) ≤ G := inf_le_left.trans hDG
    have hEq : D ⊓ (V ∈ᴮ A) ≤ namedEventIntersection V U =ᴮ namedEventIntersection U V :=
      le_top.trans (namedIntersection_comm V U)
    have hInside := (bSet.mem_of_mem_subset (hFirst V hDst inf_le_right)
      (inf_le_left.trans hU)).trans_eq (hR V U)
    exact le_inf (bSet.mem_of_mem_subset (hDst.trans hAM) inf_le_right)
      (bSet.mem_congr hEq bSet.bv_refl (hInside.trans inf_le_right))
  apply le_iInf
  intro U
  apply le_iInf
  intro V
  rw [← deduction]
  let D := G ⊓ ((U ∈ᴮ M) ⊓ (V ∈ᴮ M))
  have hRmem := bSet.mem_of_mem_subset
    (hRest U (show D ≤ G from inf_le_left) (inf_le_right.trans inf_le_left))
    (inf_le_right.trans inf_le_right)
  exact (hRmem.trans_eq (hR U V)).trans inf_le_right

private theorem namedRelativeComplement_of_value {G : B} {X U V : bSet B}
    (hV : G ≤ relativeComplementValue X U V) :
    G ≤ V =ᴮ namedRelativeComplement X U := by
  apply bSet.subset_ext
  · apply namedEvent_subset_of_mem
    intro z
    rw [namedRelativeComplement_mem]
    let D := G ⊓ (z ∈ᴮ V)
    have hX : D ≤ z ∈ᴮ X :=
      bSet.mem_of_mem_subset (inf_le_left.trans (hV.trans inf_le_left)) inf_le_right
    have h := (le_inf (inf_le_left.trans (hV.trans (inf_le_right.trans (iInf_le _ z)))) hX).trans bv_imp_elim
    exact le_inf hX ((le_inf (h.trans biimp_mp) inf_le_right).trans bv_imp_elim)
  · apply namedEvent_subset_of_mem
    intro z
    rw [namedRelativeComplement_mem]
    let D := G ⊓ ((z ∈ᴮ X) ⊓ (z ∈ᴮ U)ᶜ)
    have hX : D ≤ z ∈ᴮ X := inf_le_right.trans inf_le_left
    have h := (le_inf (inf_le_left.trans (hV.trans (inf_le_right.trans (iInf_le _ z)))) hX).trans bv_imp_elim
    exact (le_inf (h.trans biimp_mpr) (inf_le_right.trans inf_le_right)).trans bv_imp_elim

private theorem namedComplement_inter_complements {G : B} {X U V : bSet B}
    (hU : G ≤ U ⊆ᴮ X) (hV : G ≤ V ⊆ᴮ X) :
    G ≤ namedRelativeComplement X (namedEventIntersection (namedRelativeComplement X U)
      (namedRelativeComplement X V)) =ᴮ namedUnion₂ U V := by
  apply namedEvent_eq_of_mem
  intro z
  simp only [namedRelativeComplement_mem,namedEventIntersection_mem,namedUnion₂_mem,compl_inf,compl_compl]
  let x := z ∈ᴮ X
  let u := z ∈ᴮ U
  let v := z ∈ᴮ V
  change G ⊓ (x ⊓ ((xᶜ ⊔ u) ⊔ (xᶜ ⊔ v))) = G ⊓ (u ⊔ v)
  have he : (xᶜ ⊔ u) ⊔ (xᶜ ⊔ v) = xᶜ ⊔ (u ⊔ v) := by ac_rfl
  rw [he,inf_sup_left,inf_compl_eq_bot,bot_sup_eq]
  have hX : G ⊓ (u ⊔ v) ≤ x := by
    rw [inf_sup_left]
    exact sup_le (bSet.mem_of_mem_subset (inf_le_left.trans hU) inf_le_right)
      (bSet.mem_of_mem_subset (inf_le_left.trans hV) inf_le_right)
  calc
    _ = (G ⊓ (u ⊔ v)) ⊓ x := by ac_rfl
    _ = _ := inf_eq_left.mpr hX

private theorem namedMonotoneClass_binaryUnion {G : B} {X M U V : bSet B}
    (hM : G ≤ namedMonotoneClassValue X M)
    (hComp : G ≤ namedMonotoneComplementValue X M)
    (hInt : G ≤ namedMonotoneIntersectionValue M) (hU : G ≤ U ∈ᴮ M) (hV : G ≤ V ∈ᴮ M) :
    G ≤ namedUnion₂ U V ∈ᴮ M := by
  have hS := hM.trans (inf_le_left.trans inf_le_left)
  have hUc := namedMonotoneComplement_apply hComp hU
  have hVc := namedMonotoneComplement_apply hComp hV
  have hE := namedMonotoneComplement_apply hComp (namedMonotoneIntersection_apply hInt hUc hVc)
  have he := namedComplement_inter_complements (bSet.bv_powerset_spec.mpr (bSet.mem_of_mem_subset hS hU))
    (bSet.bv_powerset_spec.mpr (bSet.mem_of_mem_subset hS hV))
  exact bSet.mem_congr he bSet.bv_refl hE

private theorem namedMonotoneClass_countableUnion {G : B} {X M : bSet B} (E : ℕ → bSet B)
    (hM : G ≤ namedMonotoneClassValue X M)
    (hComp : G ≤ namedMonotoneComplementValue X M)
    (hInt : G ≤ namedMonotoneIntersectionValue M)
    (hEmpty : G ≤ (∅ : bSet B) ∈ᴮ M) (hE : ∀ n, G ≤ E n ∈ᴮ M) :
    G ≤ namedIndexedUnion E ∈ᴮ M := by
  have hP (n : ℕ) : G ≤ namedChargePrefix E n ∈ᴮ M := by
    induction n with
    | zero =>
      exact bSet.mem_congr (bSet.bv_symm (le_top.trans (namedChargePrefix_zero E))) bSet.bv_refl hEmpty
    | succ n ih =>
      exact bSet.mem_congr (le_top.trans (namedChargePrefix_succ E n)) bSet.bv_refl
        (namedMonotoneClass_binaryUnion hM hComp hInt ih (hE n))
  have hInc : G ≤ namedIncreasingValue (namedChargePrefix E) := by
    apply le_iInf
    intro n
    apply namedEvent_subset_of_mem
    intro z
    rw [namedChargePrefix_mem,namedChargePrefix_mem]
    exact inf_le_right.trans (iSup_le fun i => le_iSup (fun j : Fin (n+1) => z ∈ᴮ E j.val) i.castSucc)
  have hUp := namedIncreasingClosure_apply (namedChargePrefix E)
    (hM.trans (inf_le_left.trans inf_le_right)) hP hInc
  have he : G ≤ namedIndexedUnion (namedChargePrefix E) =ᴮ namedIndexedUnion E := by
    apply namedEvent_eq_of_mem
    intro z
    simp only [namedIndexedUnion_mem,namedChargePrefix_mem]
    apply congrArg (G ⊓ ·)
    apply le_antisymm
    · exact iSup_le fun n => iSup_le fun i => le_iSup (fun n => z ∈ᴮ E n) i.val
    · exact iSup_le fun n => le_iSup_of_le (n+1)
        (le_iSup (fun j : Fin (n+1) => z ∈ᴮ E j.val) (Fin.last n))
  exact bSet.mem_congr he bSet.bv_refl hUp

/-- A named monotone class closed under complements and finite
intersections is a true model sigma family. -/
theorem namedMonotoneClass_sigma {G : B} {X M : bSet B}
    (hM : G ≤ namedMonotoneClassValue X M)
    (hComp : G ≤ namedMonotoneComplementValue X M)
    (hInt : G ≤ namedMonotoneIntersectionValue M)
    (hEmpty : G ≤ (∅ : bSet B) ∈ᴮ M) :
    G ≤ sigmaFamilyValue X M := by
  refine le_inf (le_inf (le_inf (hM.trans (inf_le_left.trans inf_le_left)) hEmpty) ?_) ?_
  · apply le_iInf
    intro U
    apply le_iInf
    intro V
    rw [← deduction]
    let D := G ⊓ ((U ∈ᴮ M) ⊓ relativeComplementValue X U V)
    exact bSet.mem_congr
      (bSet.bv_symm (namedRelativeComplement_of_value (show D ≤ relativeComplementValue X U V from inf_le_right.trans inf_le_right)))
      bSet.bv_refl (namedMonotoneComplement_apply (inf_le_left.trans hComp) (inf_le_right.trans inf_le_left))
  · apply le_iInf
    intro f
    apply le_iInf
    intro U
    rw [← deduction]
    let D := G ⊓ (bSet.is_func' bSet.omega M f ⊓ seqUnionValue M f U)
    have hDG : D ≤ G := inf_le_left
    have hF : D ≤ bSet.is_func' bSet.omega M f := inf_le_right.trans inf_le_left
    have hS : D ≤ seqUnionValue M f U := inf_le_right.trans inf_le_right
    have hAt (n : ℕ) : ∃ E : bSet B, D ≤ (E ∈ᴮ M) ⊓ (bSet.pair (bSet.of_nat n) E ∈ᴮ f) :=
      bSet.exists_convert ((le_inf ((hF.trans inf_le_right).trans (iInf_le _ (bSet.of_nat n)))
        bSet.of_nat_mem_omega).trans bv_imp_elim) (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_right)
    choose E hE using hAt
    have he := namedSeqUnion_lookup E hE hF hS
    exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl (namedMonotoneClass_countableUnion E
      (hDG.trans hM) (hDG.trans hComp) (hDG.trans hInt) (hDG.trans hEmpty) (fun n => (hE n).trans inf_le_left))

/-- Named monotone-class theorem. A model Boolean algebra of subsets
generates a sigma algebra contained in every named complement-closed
class stable under increasing countable unions and containing the
starting algebra. -/
theorem namedGeneratedBorel_subset_of_monotone_class {G : B} {X A M : bSet B}
    (hA : G ≤ A ⊆ᴮ bSet.bv_powerset X)
    (hAEmpty : G ≤ (∅ : bSet B) ∈ᴮ A)
    (hAComp : G ≤ namedMonotoneComplementValue X A)
    (hAInt : G ≤ namedMonotoneIntersectionValue A)
    (hAM : G ≤ A ⊆ᴮ M) (hM : G ≤ M ⊆ᴮ bSet.bv_powerset X)
    (hMComp : G ≤ namedMonotoneComplementValue X M)
    (hMInc : G ≤ namedIncreasingClosureValue M) :
    G ≤ generatedBorelName X A ⊆ᴮ M := by
  let R := namedMonotoneHull X A
  have hAR : G ≤ A ⊆ᴮ R := namedMonotoneHull_contains hA
  have hR : G ≤ namedMonotoneClassValue X R := le_top.trans (namedMonotoneHull_monotone X A)
  have hRsig := namedMonotoneClass_sigma hR (namedMonotoneHull_complement hA hAComp)
    (namedMonotoneHull_intersection hA hAInt) (bSet.mem_of_mem_subset hAR hAEmpty)
  exact (le_inf (generatedBorelName_minimal hAR hRsig)
    (namedMonotoneHull_minimal hAM (namedMonotoneClass_of_complement_increasing hM hMComp hMInc))).trans bSet.subset_trans

#print axioms namedMonotoneClass_sigma
#print axioms namedGeneratedBorel_subset_of_monotone_class
end A4CH

