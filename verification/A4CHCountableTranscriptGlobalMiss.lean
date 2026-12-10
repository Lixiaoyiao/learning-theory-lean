import A4CHCountableTranscriptTableChoice

/-! The countable transcript table loses high-score predictions only
on a named null event of the full joint law. -/

open Lattice A4Borel A4CodedNull A4SectionRisk
open scoped Flypitch bSet

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedTranscriptTable_globalMissNull {Γ : B} (d : ModelRiskCutNames B)
    (t H : OmegaScoreIndex B → bSet B) (σ N T : bSet B)
    (hS : Γ ≤ sigmaFamilyValue (transcriptJoint d) σ) (hCount : Γ ≤ bSet.injects_into d.obsCarrier bSet.omega)
    (hN : Γ ≤ sigmaIdealClosureValue N) (hEmpty : Γ ≤ (∅ : bSet B) ∈ᴮ N)
    (hObs : Γ ≤ bSet.is_func' (bSet.prod d.targets (transcriptJoint d)) d.obsCarrier d.obsGraph)
    (hTarget : ∀ i, Γ ≤ t i ∈ᴮ d.targets) (hHigh : ∀ i, Γ ≤ H i ∈ᴮ σ)
    (hTable : Γ ≤ bSet.is_function d.obsCarrier (bSet.functions (transcriptJoint d) d.labelCarrier) T)
    (hRead : ∀ a f, Γ ⊓ (bSet.pair a f ∈ᴮ T) ≤ namedTranscriptRuleGuarantee d t H σ N a f)
    (i : OmegaScoreIndex B) :
    Γ ≤ namedRelativeComplement (H i) (namedJointModelSuccess d (namedTranscriptTableLift d T) (t i)) ∈ᴮ N := by
  let X := transcriptJoint d
  let Z := d.obsCarrier
  let rule := namedTranscriptTableLift d T
  let U := namedJointModelSuccess d rule (t i)
  let M := namedRelativeComplement (H i) U
  let R := namedPairRelation Z X (fun a z => transcriptFibreObs d (t i) z a ⊓ (z ∈ᴮ M))
  let W := namedBadUnion X Z R
  have hR (a z : bSet B) : (bSet.pair a z ∈ᴮ R) =
      ((a ∈ᴮ Z) ⊓ (z ∈ᴮ X)) ⊓ (transcriptFibreObs d (t i) z a ⊓ (z ∈ᴮ M)) := by
    apply namedPairRelation_mem
    · exact fun _ => bSet.B_ext_inf bSet.B_ext_pair_mem_right bSet.B_ext_const
    · intro b
      exact bSet.B_ext_inf (bSet.B_ext_term (fun k => bSet.pair k b ∈ᴮ d.obsGraph) (bSet.pair (t i))
        bSet.B_ext_pair_mem_left (fun h => bSet.pair_congr bSet.bv_refl h)) bSet.B_ext_mem_left
  have hW : Γ ≤ W ∈ᴮ N := by
    apply namedBadUnion_null hN hEmpty hCount
    apply le_iInf
    intro a
    rw [← deduction]
    let D := Γ ⊓ (a ∈ᴮ Z)
    have hD : D ≤ Γ := inf_le_left
    have ha : D ≤ a ∈ᴮ Z := inf_le_right
    obtain ⟨f,_,hf⟩ := namedTranscriptTable_lookup d (hD.trans (hTable.trans inf_le_left)) ha
    let F := namedRelativeComplement (namedTranscriptObservedRow d (t i) a (H i)) (namedTranscriptRuleSuccess d (t i) f)
    have hF : D ≤ F ∈ᴮ N := ((le_inf hD hf).trans ((hRead a f).trans (iInf_le _ i))).trans inf_le_right
    have hPiece := namedTranscriptTable_successPiece_eq d T (t i) a f
      (hD.trans (hTable.trans (inf_le_left.trans inf_le_left))) ha hf
    apply le_iSup_of_le F
    apply le_inf hF
    apply le_iInf
    intro z
    rw [← deduction,hR,show (z ∈ᴮ F) = _ from namedRelativeComplement_mem ..,namedTranscriptObservedRow_mem]
    let K := D ⊓ ((z ∈ᴮ X) ⊓ (((a ∈ᴮ Z) ⊓ (z ∈ᴮ X)) ⊓ (transcriptFibreObs d (t i) z a ⊓ (z ∈ᴮ M))))
    have hX : K ≤ z ∈ᴮ X := inf_le_right.trans inf_le_left
    have hO : K ≤ transcriptFibreObs d (t i) z a := inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_left))
    have hM : K ≤ (z ∈ᴮ H i) ⊓ (z ∈ᴮ U)ᶜ :=
      (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_right))).trans_eq (namedRelativeComplement_mem ..)
    have hMiss : K ≤ (z ∈ᴮ namedTranscriptRuleSuccess d (t i) f)ᶜ := by
      apply le_compl_iff_disjoint_right.mpr
      apply disjoint_iff_inf_le.mpr
      let D' := K ⊓ (z ∈ᴮ namedTranscriptRuleSuccess d (t i) f)
      have hRow : D' ≤ z ∈ᴮ namedTranscriptObservedRow d (t i) a X := by
        rw [namedTranscriptObservedRow_mem]
        exact le_inf (inf_le_left.trans hX) (le_inf (inf_le_left.trans hX) (inf_le_left.trans hO))
      have hIsect : D' ≤ z ∈ᴮ namedEventIntersection (namedTranscriptObservedRow d (t i) a X)
          (namedTranscriptRuleSuccess d (t i) f) := by
        rw [namedEventIntersection_mem]
        exact le_inf hRow inf_le_right
      have hPiece' := bSet.mem_congr bSet.bv_refl
        (bSet.bv_symm (inf_le_left.trans (inf_le_left.trans hPiece))) hIsect
      rw [namedRelationSection_mem] at hPiece'
      have hUnion : D' ≤ z ∈ᴮ namedBadUnion X Z (namedJointSuccessByTranscript d rule (t i)) := by
        rw [namedBadUnion_mem]
        exact le_inf (inf_le_left.trans hX) (le_iSup_of_le a
          (le_inf (inf_le_left.trans (inf_le_left.trans ha)) (hPiece'.trans inf_le_right)))
      have hU : D' ≤ z ∈ᴮ U := bSet.mem_congr bSet.bv_refl (bSet.bv_symm
        (namedJointSuccess_eq_transcript_union d rule (t i))) hUnion
      exact (le_inf hU (inf_le_left.trans (hM.trans inf_le_right))).trans_eq inf_compl_eq_bot
    exact le_inf (le_inf hX (le_inf (hM.trans inf_le_left) hO)) hMiss
  have hSub : Γ ≤ M ⊆ᴮ W := by
    apply namedEvent_subset_of_mem
    intro z
    rw [namedRelativeComplement_mem,namedBadUnion_mem]
    let D := Γ ⊓ ((z ∈ᴮ H i) ⊓ (z ∈ᴮ U)ᶜ)
    have hD : D ≤ Γ := inf_le_left
    have hz : D ≤ z ∈ᴮ X := bSet.mem_of_mem_subset (hD.trans (sigmaEvent_subset hS (hHigh i)))
      (inf_le_right.trans inf_le_left)
    have hKey := bSet.prod_mem (hD.trans (hTarget i)) hz
    have hO := (le_inf (hD.trans ((hObs.trans inf_le_right).trans (iInf_le _ (bSet.pair (t i) z)))) hKey).trans
      bv_imp_elim
    apply le_inf hz
    refine (le_inf le_rfl hO).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro a
    apply le_iSup_of_le a
    rw [hR]
    exact le_inf (inf_le_right.trans inf_le_left) (le_inf (le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans hz))
      (le_inf (inf_le_right.trans inf_le_right) (inf_le_left.trans (by rw [namedRelativeComplement_mem]; exact inf_le_right))))
  exact (le_inf (((hN.trans inf_le_left).trans (iInf_le _ W)).trans (iInf_le _ M)) (le_inf hW hSub)).trans bv_imp_elim

#print axioms namedTranscriptTable_globalMissNull
end A4CH
