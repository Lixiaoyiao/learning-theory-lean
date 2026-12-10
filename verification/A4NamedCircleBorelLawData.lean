import A4RandomCutCarrierBridge
import A4NamedBinaryCompletedNull
import A4CHNamedReferenceGraph

/-! Measure readings and elementary laws of the actual marked-circle
Borel marginal. These use the existing completed-decoder graph. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open A4Probability A4RationalCovers A4BooleanReal A4Borel A4CH Set MeasureTheory Filter Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4MarkedCircle

private abbrev Stream := ℕ → Bool
private abbrev Sample (I : Type) := I → Stream
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

theorem markedCircleBorelProbabilityGraph_lookup {I : Type} (U p : Name I) :
    (bSet.pair U p ∈ᴮ markedCircleBorelProbabilityGraph I) =
      ((U ∈ᴮ circleTaggedBorel I 3) ⊓ (p ∈ᴮ dedekindCutSpace I)) ⊓
        (bSet.pair U p ∈ᴮ markedCircleCompletedProbabilityGraph I) :=
  namedGraphOfValues_mem _ _ _ (fun _ => bSet.B_ext_pair_mem_left) (fun _ => bSet.B_ext_pair_mem_right) U p

theorem markedCircleBorelProbabilityGraph_rounded {I : Type} :
    (⊤ : B I) ≤ bSet.is_function (circleTaggedBorel I 3) (roundedCutCarrier (B I))
      (markedCircleBorelProbabilityGraph I) := by
  have h := markedCircleBorelProbabilityGraph_is_function I
  let M := markedCircleBorelProbabilityGraph I
  let σ := circleTaggedBorel I 3
  let R := roundedCutCarrier (B I)
  let S := dedekindCutSpace I
  have hEq : (⊤ : B I) ≤ S =ᴮ R := dedekindCutSpace_eq_roundedCutCarrier I
  refine le_inf (le_inf (h.trans (inf_le_left.trans inf_le_left)) ?_) ?_
  · apply le_iInf
    intro U
    rw [← _root_.deduction]
    obtain ⟨p,hp,hU⟩ := namedFunction_value_exists (le_top.trans h)
      (inf_le_right : (⊤ : B I) ⊓ (U ∈ᴮ σ) ≤ U ∈ᴮ σ)
    exact le_iSup_of_le p (le_inf (bSet.mem_congr bSet.bv_refl (le_top.trans hEq) hp) hU)
  · exact bSet.subset_trans' (h.trans inf_le_right) (bSet.prod_subset bSet.subset_self
      ((hEq.trans (bSet.subset_subset_of_eq S R)).trans inf_le_left))

theorem markedCircleBorelProbabilityGraph_of_section {I : Type} {Γ : B I}
    (U : Name I) (E : SectionData I)
    (hU : Γ ≤ U ∈ᴮ circleTaggedBorel I 3)
    (hE : Γ ≤ markedCirclePreimage U =ᴮ namedBinarySection E.val E.property) :
    Γ ≤ bSet.pair U (namedBinarySectionProbability E.val E.property) ∈ᴮ markedCircleBorelProbabilityGraph I := by
  have hSub : Γ ≤ U ⊆ᴮ markedCircleInputCarrier I :=
    (hU.trans_eq (generatedBorelName_mem _ _ _)).trans inf_le_left
  have hProbe := binaryPushforwardProbabilityGraph_of_represented_section (markedCircleInputCarrier I)
    (markedCircleDecodeGraph I) U E hSub hE
  have hP : Γ ≤ namedBinarySectionProbability E.val E.property ∈ᴮ dedekindCutSpace I :=
    bSet.mem_right_of_prod_mem (hProbe.trans
      ((markedCircleCompletedProbabilityGraph_pair U (namedBinarySectionProbability E.val E.property)).le.trans inf_le_left))
  exact (le_inf (le_inf hU hP) hProbe).trans_eq (markedCircleBorelProbabilityGraph_lookup U _).symm

theorem markedCircleBorelProbabilityGraph_represents {I : Type} {Γ : B I} {U p : Name I}
    (h : Γ ≤ bSet.pair U p ∈ᴮ markedCircleBorelProbabilityGraph I) :
    ∃ E : SectionData I, (Γ ≤ markedCirclePreimage U =ᴮ namedBinarySection E.val E.property) ∧
      Γ ≤ p =ᴮ namedBinarySectionProbability E.val E.property := by
  have hU : Γ ≤ U ∈ᴮ circleTaggedBorel I 3 :=
    (h.trans_eq (markedCircleBorelProbabilityGraph_lookup U p)).trans (inf_le_left.trans inf_le_left)
  have hMeas := bSet.mem_of_mem_subset (le_top.trans (binaryBorel_subset_sections I)) (markedCircleBorel_preimage hU)
  obtain ⟨E,hE⟩ := measuredSectionFamily_represents hMeas
  have hE' := markedCircleBorelProbabilityGraph_of_section U E hU hE
  exact ⟨E,hE,bSet.eq_of_is_func_of_eq
    (le_top.trans ((markedCircleBorelProbabilityGraph_is_function I).trans (inf_le_left.trans inf_le_left)))
    bSet.bv_refl h hE'⟩

set_option maxHeartbeats 1000000 in
private theorem markedCirclePreimage_disjoint {I : Type} {Γ : B I} {U V : Name I}
    (h : Γ ≤ namedDisjointValue U V) :
    Γ ≤ namedDisjointValue (markedCirclePreimage U) (markedCirclePreimage V) := by
  apply le_iInf
  intro z
  rw [← _root_.deduction]
  let D := Γ ⊓ ((z ∈ᴮ markedCirclePreimage U) ⊓ (z ∈ᴮ markedCirclePreimage V))
  let G := markedCircleDecodeGraph I
  have hPoint {W : Name I} (hW : D ≤ z ∈ᴮ markedCirclePreimage W) :
      ∃ y : Name I, D ≤ (y ∈ᴮ W) ⊓ (bSet.pair z y ∈ᴮ G) :=
    bSet.exists_convert ((hW.trans_eq (markedCirclePreimage_mem W z)).trans inf_le_right)
      (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_right)
  obtain ⟨u,hu⟩ := hPoint (inf_le_right.trans inf_le_left)
  obtain ⟨v,hv⟩ := hPoint (inf_le_right.trans inf_le_right)
  have he : D ≤ u =ᴮ v := bSet.eq_of_is_func_of_eq
    (le_top.trans ((markedCircleDecodeGraph_is_function I).trans (inf_le_left.trans inf_le_left)))
    bSet.bv_refl (hu.trans inf_le_right) (hv.trans inf_le_right)
  have hV : D ≤ u ∈ᴮ V := bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl (hv.trans inf_le_left)
  exact (le_inf (inf_le_left.trans (h.trans (iInf_le _ u))) (le_inf (hu.trans inf_le_left) hV)).trans bv_imp_elim

theorem markedCircleBorel_sections_disjoint {I : Type} {Γ : B I} {U V : Name I} {E F : SectionData I}
    (h : Γ ≤ namedDisjointValue U V)
    (hE : Γ ≤ markedCirclePreimage U =ᴮ namedBinarySection E.val E.property)
    (hF : Γ ≤ markedCirclePreimage V =ᴮ namedBinarySection F.val F.property) :
    Γ ≤ namedDisjointValue (namedBinarySection E.val E.property) (namedBinarySection F.val F.property) := by
  apply le_iInf
  intro z
  rw [← _root_.deduction]
  have hEU := bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans hE))
    (inf_le_right.trans inf_le_left :
      Γ ⊓ ((z ∈ᴮ namedBinarySection E.val E.property) ⊓ (z ∈ᴮ namedBinarySection F.val F.property)) ≤ _)
  have hFV := bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans hF))
    (inf_le_right.trans inf_le_right :
      Γ ⊓ ((z ∈ᴮ namedBinarySection E.val E.property) ⊓ (z ∈ᴮ namedBinarySection F.val F.property)) ≤ _)
  exact (le_inf (inf_le_left.trans ((markedCirclePreimage_disjoint h).trans (iInf_le _ z)))
    (le_inf hEU hFV)).trans bv_imp_elim

/-- Typed event names can have section representatives that vary with the
forcing sample. Taking their actual named union corresponds to the
native union of the representing sections. -/
theorem markedCircleBorel_represented_union {I J : Type} [Countable J] {Γ : B I}
    (U : J → Name I) (E : J → SectionData I)
    (h : ∀ j, Γ ≤ markedCirclePreimage (U j) =ᴮ namedBinarySection (E j).val (E j).property) :
    Γ ≤ markedCirclePreimage (namedIndexedUnion U) =ᴮ
      namedBinarySection (⋃ j, (E j).val) (MeasurableSet.iUnion fun j => (E j).property) := by
  have he : Γ ≤ namedIndexedUnion U =ᴮ namedFamilyUnion U := by
    apply namedEvent_eq_of_mem
    intro z
    rw [namedIndexedUnion_mem,namedFamilyUnion_mem]
  apply bSet.bv_trans (markedCirclePreimage_congr he)
  apply namedEvent_eq_of_mem
  intro z
  rw [show (z ∈ᴮ markedCirclePreimage (namedFamilyUnion U)) = ⨆ j, z ∈ᴮ markedCirclePreimage (U j) from
    binaryDecoderPreimage_namedFamilyUnion_mem (markedCircleDecodeGraph I) U z, namedBinarySection_union_mem E]
  rw [inf_iSup_eq',inf_iSup_eq']
  apply iSup_congr
  intro j
  exact le_antisymm
    (le_inf inf_le_left (bSet.mem_congr bSet.bv_refl (inf_le_left.trans (h j)) inf_le_right))
    (le_inf inf_le_left (bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans (h j))) inf_le_right))

set_option maxHeartbeats 1700000 in
theorem markedCircleBorelProbabilityGraph_null_iff {I : Type} {Γ : B I} {U p : Name I}
    (hp : Γ ≤ bSet.pair U p ∈ᴮ markedCircleBorelProbabilityGraph I) :
    Γ ≤ bihimp (U ∈ᴮ markedCircleNullFamily I) (p =ᴮ checkedCut 0) := by
  have hU : Γ ≤ U ∈ᴮ circleTaggedBorel I 3 :=
    (hp.trans_eq (markedCircleBorelProbabilityGraph_lookup U p)).trans (inf_le_left.trans inf_le_left)
  have hSub : Γ ≤ U ⊆ᴮ markedCircleInputCarrier I :=
    (hU.trans_eq (generatedBorelName_mem _ _ _)).trans inf_le_left
  obtain ⟨E,hE,hP⟩ := markedCircleBorelProbabilityGraph_represents hp
  let c : Name I := measurableRationalCutName (fun _ : Sample I => (0 : ℝ)) measurable_const
  have hz : (⊤ : B I) ≤ c =ᴮ checkedCut 0 := by
    simpa only [c,Rat.cast_zero] using (measurableRationalCut_const_rat (I := I) 0)
  apply le_bihimp_iff.mpr
  constructor
  · let D := Γ ⊓ (U ∈ᴮ markedCircleNullFamily I)
    have hNull : D ≤ randomCodedNull (markedCirclePreimage U) :=
      (inf_le_right : D ≤ U ∈ᴮ markedCircleNullFamily I).trans ((markedCircleNullFamily_mem U).le.trans inf_le_right)
    have hN : D ≤ randomCodedNull (namedBinarySection E.val E.property) :=
      (le_inf (inf_le_left.trans hE) hNull).trans (randomCodedNull_ext _ _)
    exact bSet.bv_trans (inf_le_left.trans hP)
      (bSet.bv_trans (namedBinarySectionProbability_zero_of_codedNull E hN) (le_top.trans hz))
  · let D := Γ ⊓ (p =ᴮ checkedCut 0)
    have hP' : D ≤ p =ᴮ c := bSet.bv_trans (inf_le_right : D ≤ p =ᴮ checkedCut 0)
      (bSet.bv_symm (le_top.trans hz))
    have hC := (hp.trans_eq (markedCircleBorelProbabilityGraph_lookup U p)).trans inf_le_right
    have hN : D ≤ randomCodedNull (markedCirclePreimage U) :=
      completedBinaryProbabilityGraph_codedNull_of_zero (markedCirclePreimage U)
        (bSet.mem_congr (bSet.pair_congr bSet.bv_refl hP') bSet.bv_refl
          (inf_le_left.trans (hC.trans ((markedCircleCompletedProbabilityGraph_pair U p).le.trans inf_le_right))))
    exact (le_inf (inf_le_left.trans hSub) hN).trans_eq (markedCircleNullFamily_mem U).symm

#print axioms markedCircleBorelProbabilityGraph_represents
#print axioms markedCircleBorel_represented_union
#print axioms markedCircleBorelProbabilityGraph_null_iff

end A4MarkedCircle

