import A4NamedCircleBorelLaw
import A4CHNamedCompletedReferenceLaw
import A4NamedFunctionPreimageBorel

/-! The canonical completion agrees with the original decoder-based
marked-circle law on every canonically completed event. -/

open LeanPapers.DirectSums.Risk A4Probability A4RationalCovers A4BooleanReal A4CodedNull A4CH A4Borel
open Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

theorem binaryDecoderPreimage_subset_mono {I : Type} {Γ : B I} (decoder : Name I) {U V : Name I}
    (h : Γ ≤ U ⊆ᴮ V) :
    Γ ≤ binaryDecoderPreimage decoder U ⊆ᴮ binaryDecoderPreimage decoder V := by
  apply namedEvent_subset_of_mem
  intro z
  rw [binaryDecoderPreimage_mem,binaryDecoderPreimage_mem]
  refine le_inf (inf_le_right.trans inf_le_left) ?_
  simp only [inf_iSup_eq']
  apply iSup_le
  intro y
  exact le_iSup_of_le y (le_inf
    (bSet.mem_of_mem_subset (inf_le_left.trans h) (inf_le_right.trans (inf_le_right.trans inf_le_left)))
    (inf_le_right.trans (inf_le_right.trans inf_le_right)))

set_option maxHeartbeats 1500000 in
theorem binaryDecoderPreimage_agreesOff {I : Type} {Γ : B I} {X decoder U V N : Name I}
    (hf : Γ ≤ bSet.is_function (binaryCarrier I) X decoder)
    (h : Γ ≤ namedAgreesOff U V N) :
    Γ ≤ ⨅ z : Name I, (z ∈ᴮ binaryCarrier I) ⟹
      ((z ∈ᴮ binaryDecoderPreimage decoder N)ᶜ ⟹
        bihimp (z ∈ᴮ binaryDecoderPreimage decoder U) (z ∈ᴮ binaryDecoderPreimage decoder V)) := by
  apply le_iInf
  intro z
  rw [← _root_.deduction,← _root_.deduction]
  let P := binaryDecoderPreimage decoder
  let D := (Γ ⊓ (z ∈ᴮ binaryCarrier I)) ⊓ (z ∈ᴮ P N)ᶜ
  have hΓ : D ≤ Γ := inf_le_left.trans inf_le_left
  have hz : D ≤ z ∈ᴮ binaryCarrier I := inf_le_left.trans inf_le_right
  obtain ⟨x,_,hx⟩ := namedFunction_value_exists (hΓ.trans hf) hz
  have hF : D ≤ bSet.is_func decoder := hΓ.trans (hf.trans (inf_le_left.trans inf_le_left))
  have eval (W : Name I) : D ⊓ (z ∈ᴮ P W) = D ⊓ (x ∈ᴮ W) :=
    namedPreimage_value_on hF hz hx
  have hxN : D ≤ (x ∈ᴮ N)ᶜ := by
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    rw [← eval N]
    exact (le_inf (inf_le_left.trans (inf_le_right : D ≤ (z ∈ᴮ P N)ᶜ)) inf_le_right).trans compl_inf_eq_bot.le
  have hEq : D ≤ biimp (x ∈ᴮ U) (x ∈ᴮ V) := namedAgreesOff_at (hΓ.trans h) hxN
  apply le_bihimp_iff.mpr
  constructor
  · have hu : D ⊓ (z ∈ᴮ P U) ≤ x ∈ᴮ U := (eval U).le.trans inf_le_right
    have hV : D ⊓ (z ∈ᴮ P U) ≤ x ∈ᴮ V := (le_inf (inf_le_left.trans (hEq.trans biimp_mp)) hu).trans bv_imp_elim
    exact ((le_inf inf_le_left hV).trans_eq (eval V).symm).trans inf_le_right
  · have hv : D ⊓ (z ∈ᴮ P V) ≤ x ∈ᴮ V := (eval V).le.trans inf_le_right
    have hU : D ⊓ (z ∈ᴮ P V) ≤ x ∈ᴮ U := (le_inf (inf_le_left.trans (hEq.trans biimp_mpr)) hv).trans bv_imp_elim
    exact ((le_inf inf_le_left hU).trans_eq (eval U).symm).trans inf_le_right

set_option maxHeartbeats 1500000 in
/-- The decoder law gives the original Borel section's exact mass
when a completed event agrees with it outside an actual coded-null preimage. -/
theorem binaryPushforwardCompletedProbabilityGraph_of_null_patch {I : Type} {Γ : B I}
    (X decoder U V N : Name I) (E : SectionData I)
    (hf : Γ ≤ bSet.is_function (binaryCarrier I) X decoder) (hU : Γ ≤ U ⊆ᴮ X)
    (hE : Γ ≤ binaryDecoderPreimage decoder V =ᴮ namedBinarySection E.val E.property)
    (hN : Γ ≤ N ∈ᴮ binaryPushforwardNullFamily X decoder)
    (hOff : Γ ≤ namedAgreesOff U V N) :
    Γ ≤ bSet.pair U (namedSectionDataProbability (I := I) E) ∈ᴮ binaryPushforwardCompletedProbabilityGraph X decoder := by
  let P := binaryDecoderPreimage decoder
  let Z := binaryCarrier I
  let g := completedBinaryProbabilityGraph I
  let S := namedBinarySection E.val E.property
  let p := namedSectionDataProbability E
  have hN' : Γ ≤ P N ∈ᴮ binaryCodedNullFamily I :=
    (le_inf bSet.preimage_subset (hN.trans ((binaryPushforwardNullFamily_mem X decoder N).le.trans inf_le_right))).trans_eq
      (binaryCodedNullFamily_mem (P N)).symm
  have hEq := binaryDecoderPreimage_agreesOff hf hOff
  have hRep : Γ ≤ ⨅ z : Name I, (z ∈ᴮ Z) ⟹ ((z ∈ᴮ P N)ᶜ ⟹ bihimp (z ∈ᴮ P U) (z ∈ᴮ S)) := by
    apply le_iInf
    intro z
    rw [← _root_.deduction,← _root_.deduction]
    let D := (Γ ⊓ (z ∈ᴮ Z)) ⊓ (z ∈ᴮ P N)ᶜ
    have hA : D ≤ bihimp (z ∈ᴮ P U) (z ∈ᴮ P V) := by
      have h0 : Γ ⊓ (z ∈ᴮ Z) ≤ (z ∈ᴮ P N)ᶜ ⟹ bihimp (z ∈ᴮ P U) (z ∈ᴮ P V) :=
        (le_inf (inf_le_left.trans (hEq.trans (iInf_le _ z))) inf_le_right).trans bv_imp_elim
      exact (le_inf (inf_le_left.trans h0) inf_le_right).trans bv_imp_elim
    have hB : D ≤ (z ∈ᴮ P V) ⟹ (z ∈ᴮ S) :=
      _root_.deduction.mp (bSet.mem_congr bSet.bv_refl (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans hE))) inf_le_right)
    have hC : D ≤ (z ∈ᴮ S) ⟹ (z ∈ᴮ P V) :=
      _root_.deduction.mp (bSet.mem_congr bSet.bv_refl (bSet.bv_symm
        (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans hE)))) inf_le_right)
    obtain ⟨hUV,hVU⟩ := le_bihimp_iff.mp hA
    apply le_bihimp_iff.mpr
    exact ⟨(le_inf (inf_le_left.trans hB) hUV).trans bv_imp_elim,
      (le_inf (inf_le_left.trans (_root_.deduction.mp hVU)) ((le_inf (inf_le_left.trans hC) inf_le_right).trans bv_imp_elim)).trans bv_imp_elim⟩
  have hB : Γ ≤ S ∈ᴮ binaryBorel I := le_top.trans (namedBinarySection_mem_binaryBorel E)
  have hRow : Γ ≤ bSet.pair (P U) p ∈ᴮ g :=
    completedBinaryProbabilityGraph_of_representation (P U) (P N) E bSet.preimage_subset hB hN' hRep
  have hTy : Γ ≤ bSet.pair (P U) p ∈ᴮ bSet.prod (binaryCompletedFamily I) (dedekindCutSpace I) :=
    bSet.mem_of_mem_subset (le_top.trans ((completedBinaryProbabilityGraph_is_function I).trans inf_le_right)) hRow
  have hC : Γ ≤ U ∈ᴮ binaryPushforwardCompletedFamily X decoder :=
    (le_inf hU (bSet.mem_left_of_prod_mem hTy)).trans_eq (binaryPushforwardCompletedFamily_mem X decoder U).symm
  exact (le_inf (bSet.prod_mem hC (bSet.mem_right_of_prod_mem hTy)) hRow).trans_eq
    (binaryPushforwardCompletedProbabilityGraph_pair X decoder U p).symm

/-- Every outer-null set of the canonical completed circle law
is null for the original marked-circle law as well. -/
theorem markedCircleCanonicalOuterNull_subset {I : Type} {Γ : B I}
    (μ : NamedProbabilityCutReading Γ (markedCircleInputCarrier I) (circleTaggedBorel I 3)
      (markedCircleBorelProbabilityGraph I) (markedCircleNullFamily I)) :
    Γ ≤ namedBorelOuterNull (markedCircleInputCarrier I) (circleTaggedBorel I 3) μ.mass ⊆ᴮ markedCircleNullFamily I := by
  apply namedEvent_subset_of_mem
  intro U
  let D := Γ ⊓ (U ∈ᴮ namedBorelOuterNull (markedCircleInputCarrier I) (circleTaggedBorel I 3) μ.mass)
  obtain ⟨N,hN,h₀,hSub⟩ := exists_namedBorelOuterNull_cover μ (inf_le_left : D ≤ Γ) inf_le_right
  have hOldN : D ≤ N ∈ᴮ markedCircleNullFamily I :=
    (le_inf le_rfl h₀).trans (le_bihimp_iff.mp ((le_inf inf_le_left hN).trans (μ.null_iff N))).2
  have hN' := hOldN.trans_eq (markedCircleNullFamily_mem N)
  have hU := bSet.subset_trans' hSub (hN'.trans inf_le_left)
  exact (le_inf hU (randomCodedNull_mono
    (binaryDecoderPreimage_subset_mono (markedCircleDecodeGraph I) hSub) (hN'.trans inf_le_right))).trans_eq
      (markedCircleNullFamily_mem U).symm

set_option maxHeartbeats 1500000 in
/-- On every canonically completed test event, the original completed
probability graph has precisely the canonical completion's mass. -/
theorem markedCircleCanonicalCompletion_matches {I : Type} {Γ D : B I}
    (μ : NamedProbabilityCutReading Γ (markedCircleInputCarrier I) (circleTaggedBorel I 3)
      (markedCircleBorelProbabilityGraph I) (markedCircleNullFamily I))
    (hD : D ≤ Γ) (U : Name I)
    (hU : D ≤ U ∈ᴮ namedCompletedFamily (markedCircleInputCarrier I) (circleTaggedBorel I 3)
      (namedBorelOuterNull (markedCircleInputCarrier I) (circleTaggedBorel I 3) μ.mass)) :
    D ≤ bSet.pair U (μ.completion.reading.mass U) ∈ᴮ markedCircleCompletedProbabilityGraph I := by
  let X := markedCircleInputCarrier I
  let gg := markedCircleDecodeGraph I
  let σ := circleTaggedBorel I 3
  let C := μ.completion
  obtain ⟨V,N,hV,hN,h₀,hEq⟩ := exists_namedCompletedBorel_rep μ hD hU
  have hSub : D ≤ U ⊆ᴮ X := bSet.bv_powerset_spec.mpr
    ((hU.trans_eq (namedCompletedFamily_mem _ _ _ U)).trans inf_le_left)
  have hN' : D ≤ N ∈ᴮ markedCircleNullFamily I :=
    (le_inf le_rfl h₀).trans (le_bihimp_iff.mp ((le_inf hD hN).trans (μ.null_iff N))).2
  have hVG : D ≤ bSet.pair V (μ.mass V) ∈ᴮ markedCircleBorelProbabilityGraph I :=
    (le_inf hD hV).trans (μ.lookup V)
  obtain ⟨E,hE,hP⟩ := markedCircleBorelProbabilityGraph_represents hVG
  have hPush : D ≤ bSet.pair U (namedSectionDataProbability E) ∈ᴮ markedCircleCompletedProbabilityGraph I :=
    binaryPushforwardCompletedProbabilityGraph_of_null_patch X gg U V N E
      (le_top.trans (markedCircleDecodeGraph_is_function I)) hSub hE hN' hEq
  have enter (W : Name I) (hW : D ≤ W ∈ᴮ σ) :
      D ≤ W ∈ᴮ namedCompletedFamily X σ (namedBorelOuterNull X σ μ.mass) :=
    namedCompletedBorel_enter μ hD (sigmaEvent_subset (hD.trans μ.finite.sigma) hW) hW
      (hD.trans μ.finite.empty_mem) (hD.trans μ.finite.empty) (namedAgreesOff_of_eq bSet.bv_refl)
  have hVc := enter V hV
  have hNc := enter N hN
  have hZero : D ≤ C.reading.mass N =ᴮ checkedCut 0 :=
    bSet.bv_trans ((le_inf hD hN).trans (C.preserves_borel_mass N)) h₀
  have hUV : D ≤ C.reading.mass U =ᴮ C.reading.mass V :=
    (C.reading.finite.on hD).eq_of_agreesOff hU hVc hNc hZero hEq
  have hM : D ≤ C.reading.mass U =ᴮ namedSectionDataProbability E :=
    bSet.bv_trans hUV (bSet.bv_trans ((le_inf hD hV).trans (C.preserves_borel_mass V)) hP)
  exact bSet.mem_congr (bSet.pair_congr bSet.bv_refl (bSet.bv_symm hM)) bSet.bv_refl hPush

theorem markedCircleCanonicalCompletion_subset {I : Type} {Γ : B I}
    (μ : NamedProbabilityCutReading Γ (markedCircleInputCarrier I) (circleTaggedBorel I 3)
      (markedCircleBorelProbabilityGraph I) (markedCircleNullFamily I)) :
    Γ ≤ namedCompletedFamily (markedCircleInputCarrier I) (circleTaggedBorel I 3)
      (namedBorelOuterNull (markedCircleInputCarrier I) (circleTaggedBorel I 3) μ.mass) ⊆ᴮ
        markedCircleCompletedFamily I := by
  apply namedEvent_subset_of_mem
  intro U
  have hr := markedCircleCanonicalCompletion_matches μ inf_le_left U inf_le_right
  exact bSet.mem_left_of_prod_mem ((hr.trans_eq (markedCircleCompletedProbabilityGraph_pair U _)).trans inf_le_left)

#print axioms binaryPushforwardCompletedProbabilityGraph_of_null_patch
#print axioms markedCircleCanonicalOuterNull_subset
#print axioms markedCircleCanonicalCompletion_matches

end A4MarkedCircle

