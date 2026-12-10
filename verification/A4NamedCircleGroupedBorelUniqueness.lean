import A4NamedCircleGroupedTrainingHeadTail

/-! The original task-major sampling graph is a recursive IID series
on all Borel events of its nested training records. -/

open LeanPapers.DirectSums.Risk A4Probability A4RationalCovers A4BooleanReal A4Borel A4CH
open Set MeasureTheory Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4MarkedCircle

open private iidBorelReading_represents namedSectionDataProbability_prod prod_empty_eq from A4NamedCircleIIDBorelUniqueness

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I
private abbrev singleBorel (I : Type) (n : ℕ) :=
  namedIidCylinderSigma n (markedCircleIIDCarrier I n) (circleTaggedBorel I 3)
private abbrev groupedBorel (I : Type) (r n : ℕ) :=
  namedIidCylinderSigma r (markedCircleProductTrainCarrier I r n) (singleBorel I n)

theorem markedCircleGroupedTrainCarrier_eq (I : Type) (r n : ℕ) :
    markedCircleProductTrainCarrier I r n = namedIidCarrier r (markedCircleIIDCarrier I n) :=
  circleTupleCarrier_eq_namedIidCarrier _ r

private theorem groupedRectangle_mem {I : Type} {Γ : B I} (r n : ℕ) {U V : Name I}
    (hU : Γ ≤ U ∈ᴮ singleBorel I n) (hV : Γ ≤ V ∈ᴮ groupedBorel I r n) :
    Γ ≤ bSet.prod U V ∈ᴮ groupedBorel I (r+1) n := by
  have hS := (markedCircleIIDBorelProbabilityReading I n).finite.sigma
  have hT := (markedCircleProductTrainBorelReading I r n).finite.sigma
  have hEq := namedIidCylinderSigma_succ_eq_product r hS
  simp only [← markedCircleGroupedTrainCarrier_eq] at hEq
  exact bSet.mem_congr bSet.bv_refl (bSet.bv_symm (le_top.trans hEq))
    (namedProductBorel_rectangle_measurable (le_top.trans hS) (le_top.trans hT) hU hV)

set_option maxHeartbeats 1200000 in
private theorem groupedBorelReading_represents {I : Type} {Γ : B I} (r n : ℕ) {V : Name I}
    (hV : Γ ≤ V ∈ᴮ groupedBorel I r n) :
    ∃ F : SectionData I,
      (Γ ≤ binaryDecoderPreimage (markedCircleProductTrainDecodeGraph I r n) V =ᴮ namedBinarySection F.val F.property) ∧
      Γ ≤ (markedCircleProductTrainBorelReading I r n).mass V =ᴮ namedSectionDataProbability F := by
  let P := markedCircleProductTrainBorelReading I r n
  let X := markedCircleProductTrainCarrier I r n
  let d := markedCircleProductTrainDecodeGraph I r n
  obtain ⟨F,hF⟩ := measuredSectionFamily_represents
    (bSet.mem_of_mem_subset (le_top.trans (binaryBorel_subset_sections I)) (markedCircleProductTrainBorel_preimage r n hV))
  have hSub : Γ ≤ V ⊆ᴮ X := sigmaEvent_subset (le_top.trans P.finite.sigma) hV
  have hOld : Γ ≤ bSet.pair V (namedSectionDataProbability F) ∈ᴮ markedCircleProductTrainProbabilityGraph I r n :=
    binaryPushforwardProbabilityGraph_of_represented_section X d V F hSub hF
  have hNew : Γ ≤ bSet.pair V (namedSectionDataProbability F) ∈ᴮ markedCircleProductTrainBorelGraph I r n := by
    rw [markedCircleProductTrainBorelGraph,decoderBorelProbabilityGraph_lookup]
    exact le_inf (le_inf hV (le_top.trans (measurableRationalCut_typed_rounded (nativeBinarySectionMass F) (nativeBinarySectionMass_measurable F)))) hOld
  exact ⟨F,hF,bSet.eq_of_is_func_of_eq (le_top.trans
    ((markedCircleProductTrainBorelGraph_law I r n).function.trans (inf_le_left.trans inf_le_left)))
    bSet.bv_refl ((le_inf le_top hV).trans (P.lookup V)) hNew⟩

set_option maxHeartbeats 1400000 in
private theorem groupedRectangle_succ (I : Type)
    (r n : ℕ) :
    NamedRectangleProductLaw (⊤ : B I) (singleBorel I n) (groupedBorel I (r+1) n)
      (markedCircleIIDBorelProbabilityReading I n).mass (markedCircleProductTrainBorelReading I (r+1) n).mass
      (markedCircleProductTrainBorelReading I (r+2) n).mass := by
  intro U V
  let Γ := ((⊤ : B I) ⊓ (U ∈ᴮ singleBorel I n)) ⊓ (V ∈ᴮ groupedBorel I (r+1) n)
  let P := markedCircleProductTrainBorelReading I (r+2) n
  let R := bSet.prod U V
  have hU : Γ ≤ U ∈ᴮ singleBorel I n := inf_le_left.trans inf_le_right
  have hV : Γ ≤ V ∈ᴮ groupedBorel I (r+1) n := inf_le_right
  have hR := groupedRectangle_mem (r+1) n hU hV
  have hSub : Γ ≤ R ⊆ᴮ markedCircleProductTrainCarrier I (r+2) n :=
    sigmaEvent_subset (le_top.trans P.finite.sigma) hR
  obtain ⟨E,hE,hp⟩ := iidBorelReading_represents n hU
  obtain ⟨F,hF,hq⟩ := groupedBorelReading_represents (r+1) n hV
  obtain ⟨H,hOld,hMass⟩ := markedCircleGroupedHeadTail_native_row r n U V E F hSub hE hF
  have hNew : Γ ≤ bSet.pair R (namedSectionDataProbability H) ∈ᴮ markedCircleProductTrainBorelGraph I (r+2) n := by
    rw [markedCircleProductTrainBorelGraph,decoderBorelProbabilityGraph_lookup]
    exact le_inf (le_inf hR (le_top.trans (measurableRationalCut_typed_rounded (nativeBinarySectionMass H) (nativeBinarySectionMass_measurable H)))) hOld
  have hr : Γ ≤ P.mass R =ᴮ namedSectionDataProbability H := bSet.eq_of_is_func_of_eq
    (le_top.trans ((markedCircleProductTrainBorelGraph_law I (r+2) n).function.trans
      (inf_le_left.trans inf_le_left))) bSet.bv_refl ((le_inf le_top hR).trans (P.lookup R)) hNew
  exact bSet.bv_trans hr (bSet.bv_trans (le_top.trans (namedSectionDataProbability_prod E F H hMass))
    (nonnegativeMulCut_congr_on (bSet.bv_symm hp) (bSet.bv_symm hq)))

set_option maxHeartbeats 1400000 in
private theorem groupedRectangle_zero (I : Type)
    (n : ℕ) :
    NamedRectangleProductLaw (⊤ : B I) (singleBorel I n) (groupedBorel I 0 n)
      (markedCircleIIDBorelProbabilityReading I n).mass (markedCircleProductTrainBorelReading I 0 n).mass
      (markedCircleProductTrainBorelReading I 1 n).mass := by
  intro U V
  let μ := markedCircleIIDBorelProbabilityReading I n
  let D := ((⊤ : B I) ⊓ (U ∈ᴮ singleBorel I n)) ⊓ (V ∈ᴮ groupedBorel I 0 n)
  let p := (∅ : Name I) ∈ᴮ V
  let X := markedCircleProductTrainCarrier I 0 n
  let A := markedCircleProductTrainBorelReading I 0 n
  let P := markedCircleProductTrainBorelReading I 1 n
  have hU : D ≤ U ∈ᴮ singleBorel I n := inf_le_left.trans inf_le_right
  have hUSub := sigmaEvent_subset (le_top.trans μ.finite.sigma) hU
  have hVSub : D ≤ V ⊆ᴮ X := sigmaEvent_subset (le_top.trans A.finite.sigma) inf_le_right
  have hTrue : D ⊓ p ≤ V =ᴮ X := by
    refine bSet.subset_ext (inf_le_left.trans hVSub) ?_
    apply namedEvent_subset_of_mem
    intro z
    exact bSet.mem_congr (bSet.bv_symm (bSet.eq_mem_singleton inf_le_right)) bSet.bv_refl
      (inf_le_left.trans inf_le_right)
  have hFalse : D ⊓ pᶜ ≤ V =ᴮ (∅ : Name I) := by
    refine bSet.subset_ext ?_ bSet.empty_subset
    apply namedEvent_subset_of_mem
    intro z
    have hz := bSet.mem_of_mem_subset (inf_le_left.trans (inf_le_left.trans hVSub))
      (inf_le_right : (D ⊓ pᶜ) ⊓ (z ∈ᴮ V) ≤ z ∈ᴮ V)
    have hp := bSet.mem_congr (bSet.eq_mem_singleton hz) bSet.bv_refl
      (inf_le_right : (D ⊓ pᶜ) ⊓ (z ∈ᴮ V) ≤ z ∈ᴮ V)
    exact ((le_inf hp (inf_le_left.trans inf_le_right)).trans inf_compl_eq_bot.le).trans bot_le
  change D ≤ P.mass (bSet.prod U V) =ᴮ nonnegativeMulCut ((markedCircleIIDBorelProbabilityReading I n).mass U) (A.mass V)
  rw [show D = (D ⊓ p) ⊔ (D ⊓ pᶜ) by rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq] ]
  apply sup_le
  · let W := namedIidCylinderEvent 1 (markedCircleProductTrainCarrier I 1 n) (fun _ => U)
    have hW : D ≤ W =ᴮ bSet.prod U X :=
      namedIidCylinderEvent_eq 1 _ (fun _ => U) (fun _ => hUSub)
    have hCyl : D ≤ P.mass W =ᴮ nonnegativeMulCut ((markedCircleIIDBorelProbabilityReading I n).mass U) (checkedCut 1) :=
      (le_inf le_top (le_iInf fun _ => hU)).trans
        (markedCircleProductTrainBorelReading_cylinders (I := I) 1 n (fun _ => U))
    have hProd : D ⊓ p ≤ bSet.prod U V =ᴮ W :=
      bSet.bv_trans (bSet.B_congr_prod_right hTrue) (bSet.bv_symm (inf_le_left.trans hW))
    have hTail := bSet.bv_trans ((le_inf le_top hTrue).trans (A.finite.congr V X)) (le_top.trans A.one)
    exact bSet.bv_trans ((le_inf le_top hProd).trans (P.finite.congr _ _))
      (bSet.bv_trans (inf_le_left.trans hCyl) (nonnegativeMulCut_congr_on bSet.bv_refl (bSet.bv_symm hTail)))
  · have hProd := bSet.bv_trans (bSet.B_congr_prod_right (x := U) hFalse) (le_top.trans (prod_empty_eq U))
    have hTail := bSet.bv_trans ((le_inf le_top hFalse).trans (A.finite.congr V ∅)) (le_top.trans A.finite.empty)
    have hMass : D ⊓ pᶜ ≤ P.mass (bSet.prod U V) =ᴮ checkedCut 0 :=
      bSet.bv_trans ((le_inf le_top hProd).trans (P.finite.congr _ _)) (le_top.trans P.finite.empty)
    have hZero := nonnegativeMulCut_checked_right (G := D ⊓ pᶜ) 0 (le_refl 0)
      ((le_inf le_top (inf_le_left.trans hU)).trans (μ.finite.typed U))
      ((le_inf le_top (inf_le_left.trans hU)).trans (μ.finite.nonnegative U))
    have hScale : D ⊓ pᶜ ≤ scaleCut 0 ((markedCircleIIDBorelProbabilityReading I n).mass U) =ᴮ checkedCut 0 := by
      simpa only [scaleCut,lt_irrefl,if_false] using
        (bSet.bv_refl : D ⊓ pᶜ ≤ checkedCut 0 =ᴮ checkedCut 0)
    exact bSet.bv_trans hMass (bSet.bv_symm (bSet.bv_trans
      (nonnegativeMulCut_congr_on bSet.bv_refl hTail) (bSet.bv_trans hZero hScale)))

private def groupedCanonicalReading (I : Type) (n r : ℕ) :
    NamedProbabilityCutReading (⊤ : B I) (namedIidCarrier r (markedCircleIIDCarrier I n))
      (namedIidCylinderSigma r (namedIidCarrier r (markedCircleIIDCarrier I n)) (singleBorel I n))
      (markedCircleProductTrainBorelGraph I r n) (markedCircleProductTrainNullFamily I r n) where
  mass := (markedCircleProductTrainBorelReading I r n).mass
  finite := by rw [← markedCircleGroupedTrainCarrier_eq]; exact (markedCircleProductTrainBorelReading I r n).finite
  countable := by rw [← markedCircleGroupedTrainCarrier_eq]; exact (markedCircleProductTrainBorelReading I r n).countable
  lookup := by rw [← markedCircleGroupedTrainCarrier_eq]; exact (markedCircleProductTrainBorelReading I r n).lookup
  one := by rw [← markedCircleGroupedTrainCarrier_eq]; exact (markedCircleProductTrainBorelReading I r n).one
  null_iff := by rw [← markedCircleGroupedTrainCarrier_eq]; exact (markedCircleProductTrainBorelReading I r n).null_iff


def markedCircleGroupedBorelProductSeries (I : Type) (n : ℕ) :
    NamedIidProductSeries (markedCircleIIDBorelProbabilityReading I n) where
  graph r := markedCircleProductTrainBorelGraph I r n
  nulls r := markedCircleProductTrainNullFamily I r n
  reading := groupedCanonicalReading I n
  probability r := by rw [← markedCircleGroupedTrainCarrier_eq]; exact markedCircleProductTrainBorelGraph_law I r n
  rectangles r := by
    change NamedRectangleProductLaw _ _ _ _ (markedCircleProductTrainBorelReading I r n).mass
      (markedCircleProductTrainBorelReading I (r+1) n).mass
    rw [← markedCircleGroupedTrainCarrier_eq]
    cases r with
    | zero => exact groupedRectangle_zero I n
    | succ r => exact groupedRectangle_succ I r n

#print axioms markedCircleGroupedBorelProductSeries
end A4MarkedCircle
