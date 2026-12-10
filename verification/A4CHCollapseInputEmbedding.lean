import A4CHLeastOccurrence
import A4CHPrefixMajorityGraph
import A4CHNamedHahnPartitions

/-! Convert actual omega-one enumerations into injections by taking the
unique least occurrence of each model element. -/

open A4Borel Lattice collapse_algebra
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem firstTargetOccurrence_target_ext (U f i : bSet B) :
    bSet.B_ext (fun t => firstTargetOccurrence U f t i) :=
  bSet.B_ext_inf (bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_right)
    (bSet.B_ext_iInf (h := fun _ => bSet.B_ext_imp (h₁ := bSet.B_ext_const)
      (h₂ := bSet.B_ext_imp (h₁ := bSet.B_ext_pair_mem_right) (h₂ := bSet.B_ext_const))))

private theorem firstTargetOccurrence_index_ext (U f t : bSet B) :
    bSet.B_ext (firstTargetOccurrence U f t) :=
  bSet.B_ext_inf (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_left)
    (bSet.B_ext_iInf (h := fun _ => bSet.B_ext_imp (h₁ := bSet.B_ext_const)
      (h₂ := bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := bSet.B_ext_neg (h := bSet.B_ext_mem_right)))))

set_option maxHeartbeats 1200000 in
theorem namedOrdinal_injection_of_enumeration {G : B} {U X f : bSet B}
    (ho : G ≤ bSet.Ord U) (hf : G ≤ bSet.is_surj_onto U X f) :
    G ≤ bSet.injects_into X U := by
  let R := namedPairRelation X U (firstTargetOccurrence U f)
  have hR (x i : bSet B) :
      (bSet.pair x i ∈ᴮ R) = ((x ∈ᴮ X) ⊓ (i ∈ᴮ U)) ⊓ firstTargetOccurrence U f x i :=
    namedPairRelation_mem X U _ (firstTargetOccurrence_target_ext U f) (firstTargetOccurrence_index_ext U f) _ _
  have hOrd := ho.trans inf_le_left
  have hSheet : G ≤ bSet.is_func R := by
    apply le_iInf
    intro x
    apply le_iInf
    intro y
    apply le_iInf
    intro i
    apply le_iInf
    intro j
    rw [← deduction,← deduction,hR,hR]
    let D := (G ⊓ ((((x ∈ᴮ X) ⊓ (i ∈ᴮ U)) ⊓ firstTargetOccurrence U f x i) ⊓
      (((y ∈ᴮ X) ⊓ (j ∈ᴮ U)) ⊓ firstTargetOccurrence U f y j))) ⊓ (x =ᴮ y)
    have hDi : D ≤ firstTargetOccurrence U f x i := inf_le_left.trans (inf_le_right.trans (inf_le_left.trans inf_le_right))
    have hDj : D ≤ firstTargetOccurrence U f x j :=
      (le_inf (bSet.bv_symm inf_le_right) (inf_le_left.trans (inf_le_right.trans (inf_le_right.trans inf_le_right)))).trans
        (firstTargetOccurrence_target_ext U f j y x)
    exact firstTargetOccurrence_unique (inf_le_left.trans (inf_le_left.trans hOrd)) hDi hDj
  have hTotal : G ≤ ⨅ x : bSet B, (x ∈ᴮ X) ⟹ ⨆ i : bSet B, (i ∈ᴮ U) ⊓ (bSet.pair x i ∈ᴮ R) := by
    apply le_iInf
    intro x
    rw [← deduction]
    have hEx := exists_firstTargetOccurrence (inf_le_left.trans (hOrd.trans inf_le_right))
      (inf_le_left.trans hf) (inf_le_right : G ⊓ (x ∈ᴮ X) ≤ x ∈ᴮ X)
    refine (le_inf le_rfl hEx).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro i
    apply le_iSup_of_le i
    rw [hR]
    have hi := inf_le_right.trans (inf_le_left.trans inf_le_left)
      (a := (G ⊓ (x ∈ᴮ X)) ⊓ firstTargetOccurrence U f x i)
    exact le_inf hi (le_inf (le_inf (inf_le_left.trans inf_le_right) hi) inf_le_right)
  refine le_iSup_of_le R (le_inf (le_inf hSheet hTotal) ?_)
  apply le_iInf
  intro x
  apply le_iInf
  intro y
  apply le_iInf
  intro i
  apply le_iInf
  intro j
  rw [← deduction,hR,hR]
  exact bSet.eq_of_is_func_of_eq
    (inf_le_left.trans (hf.trans (inf_le_left.trans inf_le_left))) (inf_le_right.trans inf_le_right)
    (inf_le_right.trans (inf_le_left.trans (inf_le_left.trans (inf_le_right.trans (inf_le_left.trans inf_le_right)))))
    (inf_le_right.trans (inf_le_left.trans (inf_le_right.trans (inf_le_right.trans (inf_le_left.trans inf_le_right)))))

/-- In the actual CH collapse every actual real-coded set injects into
the checked first uncountable ordinal, also on empty-set bands. -/
theorem collapse_real_coded_injects_omegaOne {G : 𝔹_collapse} {X : bSet 𝔹_collapse}
    (hCode : G ≤ bSet.injects_into X binaryReals) : G ≤ bSet.injects_into X omegaOne := by
  let e := bSet.exists_mem X
  have he : G = (G ⊓ e) ⊔ (G ⊓ eᶜ) := by rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
  rw [he]
  apply sup_le
  · let D := G ⊓ e
    have hEnum := collapse_enumerates_real_coded_family (inf_le_left.trans hCode)
      (show D ≤ bSet.exists_mem X from inf_le_right)
    have hExt : bSet.B_ext (fun f => bSet.is_function omegaOne X f ⊓ bSet.is_surj omegaOne X f) :=
      bSet.B_ext_inf bSet.B_ext_is_function_right (bSet.B_ext_iInf (h := fun _ =>
        bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := bSet.B_ext_iSup (h := fun _ =>
          bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_mem_right))))
    obtain ⟨f,hf⟩ := bSet.exists_convert (bSet.exists_surjection_of_surjects_onto hEnum) hExt
    exact namedOrdinal_injection_of_enumeration (bSet.check_Ord PSet.aleph_one_Ord)
      (le_inf (hf.trans (inf_le_left.trans inf_le_left)) (hf.trans inf_le_right))
  · apply bSet.injects_into_of_subset
    apply namedEvent_subset_of_mem
    intro x
    have hEx : (G ⊓ eᶜ) ⊓ (x ∈ᴮ X) ≤ e :=
      inf_le_right.trans (le_iSup (fun t : bSet 𝔹_collapse => t ∈ᴮ X) x)
    exact ((le_inf hEx (inf_le_left.trans inf_le_right)).trans inf_compl_eq_bot.le).trans bot_le

#print axioms namedOrdinal_injection_of_enumeration
#print axioms collapse_real_coded_injects_omegaOne

end A4CH
