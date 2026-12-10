import A4NamedCircleIIDHeadTail
import A4CHNamedIidProductSeries
import A4CHNamedTrainingProductRecordBijection

/-! The marked-circle sampler has the canonical recursively defined IID
probability on every event of the full generated Borel algebra. -/

open LeanPapers.DirectSums.Risk
open A4Probability A4RationalCovers A4BooleanReal A4Borel A4CH
open Set MeasureTheory Lattice
open scoped bSet Flypitch

noncomputable section
namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

theorem markedCircleIIDCarrier_eq (I : Type) (n : ℕ) :
    markedCircleIIDCarrier I n = namedIidCarrier n (markedCircleInputCarrier I) :=
  circleTupleCarrier_eq_namedIidCarrier _ n

private def baseReading (I : Type) :=
  NamedProbabilityCutGraph.exists_reading (markedCircleBorelProbabilityGraph_law I) |> Classical.choice

private abbrev iidSigma (I : Type) (n : ℕ) :=
  namedIidCylinderSigma n (markedCircleIIDCarrier I n) (circleTaggedBorel I 3)

private theorem iidRectangle_mem {I : Type} {Γ : B I} (n : ℕ) {U V : Name I}
    (hU : Γ ≤ U ∈ᴮ circleTaggedBorel I 3) (hV : Γ ≤ V ∈ᴮ iidSigma I n) :
    Γ ≤ bSet.prod U V ∈ᴮ iidSigma I (n+1) := by
  have hS := (baseReading I).finite.sigma
  have hT := (markedCircleIIDBorelProbabilityReading I n).finite.sigma
  have hEq := namedIidCylinderSigma_succ_eq_product n hS
  simp only [← markedCircleIIDCarrier_eq] at hEq
  exact bSet.mem_congr bSet.bv_refl (bSet.bv_symm (le_top.trans hEq))
    (namedProductBorel_rectangle_measurable (le_top.trans hS) (le_top.trans hT) hU hV)

set_option maxHeartbeats 1200000 in
private theorem iidBorelReading_represents {I : Type} {Γ : B I} (n : ℕ) {V : Name I}
    (hV : Γ ≤ V ∈ᴮ iidSigma I n) :
    ∃ F : SectionData I,
      (Γ ≤ binaryDecoderPreimage (markedCircleIIDDecodeGraph I n) V =ᴮ namedBinarySection F.val F.property) ∧
      Γ ≤ (markedCircleIIDBorelProbabilityReading I n).mass V =ᴮ namedSectionDataProbability F := by
  let P := markedCircleIIDBorelProbabilityReading I n
  let X := markedCircleIIDCarrier I n
  let d := markedCircleIIDDecodeGraph I n
  obtain ⟨F,hF⟩ := measuredSectionFamily_represents
    (bSet.mem_of_mem_subset (le_top.trans (binaryBorel_subset_sections I)) (markedCircleIIDBorel_preimage n hV))
  have hSub : Γ ≤ V ⊆ᴮ X := sigmaEvent_subset (le_top.trans P.finite.sigma) hV
  have hOld : Γ ≤ bSet.pair V (namedSectionDataProbability F) ∈ᴮ markedCircleIIDProbabilityGraph I n :=
    binaryPushforwardProbabilityGraph_of_represented_section X d V F hSub hF
  have hNew : Γ ≤ bSet.pair V (namedSectionDataProbability F) ∈ᴮ markedCircleIIDBorelProbabilityGraph I n := by
    rw [markedCircleIIDBorelProbabilityGraph,decoderBorelProbabilityGraph_lookup]
    exact le_inf (le_inf hV (le_top.trans (measurableRationalCut_typed_rounded (nativeBinarySectionMass F) (nativeBinarySectionMass_measurable F)))) hOld
  exact ⟨F,hF,bSet.eq_of_is_func_of_eq (le_top.trans
    ((markedCircleIIDBorelProbabilityGraph_law I n).function.trans (inf_le_left.trans inf_le_left)))
    bSet.bv_refl ((le_inf le_top hV).trans (P.lookup V)) hNew⟩

private theorem namedSectionDataProbability_prod {I : Type} (E F H : SectionData I)
    (h : ∀ ω, nativeBinarySectionMass H ω = nativeBinarySectionMass E ω * nativeBinarySectionMass F ω) :
    (⊤ : B I) ≤ namedSectionDataProbability H =ᴮ
      nonnegativeMulCut (namedSectionDataProbability E) (namedSectionDataProbability F) := by
  have hp := measurableRationalCut_nonnegativeMulCut _ _
    (nativeBinarySectionMass_measurable E) (nativeBinarySectionMass_measurable F)
    (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
  have he : nativeBinarySectionMass H = fun ω => nativeBinarySectionMass E ω * nativeBinarySectionMass F ω :=
    funext h
  unfold namedSectionDataProbability
  change _ ≤ measurableRationalCutName (nativeBinarySectionMass H) (nativeBinarySectionMass_measurable H) =ᴮ _
  have hCongr (f g : (I → ℕ → Bool) → ℝ) (hf : Measurable f) (hg : Measurable g)
      (e : f = g) : (⊤ : B I) ≤ measurableRationalCutName f hf =ᴮ measurableRationalCutName g hg := by
    subst g
    exact bSet.bv_refl
  exact bSet.bv_trans (hCongr _ _ _ _ he) (bSet.bv_symm hp)

set_option maxHeartbeats 1400000 in
private theorem iidRectangle_succ (I : Type)
    (μ : NamedProbabilityCutReading (⊤ : B I) (markedCircleInputCarrier I) (circleTaggedBorel I 3)
      (markedCircleBorelProbabilityGraph I) (markedCircleNullFamily I)) (n : ℕ) :
    NamedRectangleProductLaw (⊤ : B I) (circleTaggedBorel I 3) (iidSigma I (n+1))
      μ.mass (markedCircleIIDBorelProbabilityReading I (n+1)).mass
      (markedCircleIIDBorelProbabilityReading I (n+2)).mass := by
  intro U V
  let Γ := ((⊤ : B I) ⊓ (U ∈ᴮ circleTaggedBorel I 3)) ⊓ (V ∈ᴮ iidSigma I (n+1))
  let P := markedCircleIIDBorelProbabilityReading I (n+2)
  let R := bSet.prod U V
  have hU : Γ ≤ U ∈ᴮ circleTaggedBorel I 3 := inf_le_left.trans inf_le_right
  have hV : Γ ≤ V ∈ᴮ iidSigma I (n+1) := inf_le_right
  have hR := iidRectangle_mem (n+1) hU hV
  have hSub : Γ ≤ R ⊆ᴮ markedCircleIIDCarrier I (n+2) :=
    sigmaEvent_subset (le_top.trans P.finite.sigma) hR
  obtain ⟨E,hE,hp⟩ := markedCircleBorelProbabilityGraph_represents ((le_inf le_top hU).trans (μ.lookup U))
  obtain ⟨F,hF,hq⟩ := iidBorelReading_represents (n+1) hV
  obtain ⟨H,hOld,hMass⟩ := markedCircleIIDHeadTail_native_row n U V E F hSub hE hF
  have hNew : Γ ≤ bSet.pair R (namedSectionDataProbability H) ∈ᴮ markedCircleIIDBorelProbabilityGraph I (n+2) := by
    rw [markedCircleIIDBorelProbabilityGraph,decoderBorelProbabilityGraph_lookup]
    exact le_inf (le_inf hR (le_top.trans (measurableRationalCut_typed_rounded (nativeBinarySectionMass H) (nativeBinarySectionMass_measurable H)))) hOld
  have hr : Γ ≤ P.mass R =ᴮ namedSectionDataProbability H := bSet.eq_of_is_func_of_eq
    (le_top.trans ((markedCircleIIDBorelProbabilityGraph_law I (n+2)).function.trans
      (inf_le_left.trans inf_le_left))) bSet.bv_refl ((le_inf le_top hR).trans (P.lookup R)) hNew
  exact bSet.bv_trans hr (bSet.bv_trans (le_top.trans (namedSectionDataProbability_prod E F H hMass))
    (nonnegativeMulCut_congr_on (bSet.bv_symm hp) (bSet.bv_symm hq)))

private theorem prod_empty_eq {I : Type} (U : Name I) :
    (⊤ : B I) ≤ bSet.prod U ∅ =ᴮ (∅ : Name I) := by
  apply bSet.subset_ext _ bSet.empty_subset
  apply namedEvent_subset_of_mem
  intro z
  obtain ⟨x,_,y,hy,_⟩ := bSet.mem_prod_iff₂.mp
    (inf_le_right : (⊤ : B I) ⊓ (z ∈ᴮ bSet.prod U ∅) ≤ _)
  exact (bSet.bot_of_mem_empty hy).trans bot_le

set_option maxHeartbeats 1400000 in
private theorem iidRectangle_zero (I : Type)
    (μ : NamedProbabilityCutReading (⊤ : B I) (markedCircleInputCarrier I) (circleTaggedBorel I 3)
      (markedCircleBorelProbabilityGraph I) (markedCircleNullFamily I)) :
    NamedRectangleProductLaw (⊤ : B I) (circleTaggedBorel I 3) (iidSigma I 0)
      μ.mass (markedCircleIIDBorelProbabilityReading I 0).mass
      (markedCircleIIDBorelProbabilityReading I 1).mass := by
  intro U V
  let D := ((⊤ : B I) ⊓ (U ∈ᴮ circleTaggedBorel I 3)) ⊓ (V ∈ᴮ iidSigma I 0)
  let p := (∅ : Name I) ∈ᴮ V
  let X := markedCircleIIDCarrier I 0
  let A := markedCircleIIDBorelProbabilityReading I 0
  let P := markedCircleIIDBorelProbabilityReading I 1
  have hU : D ≤ U ∈ᴮ circleTaggedBorel I 3 := inf_le_left.trans inf_le_right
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
  change D ≤ P.mass (bSet.prod U V) =ᴮ nonnegativeMulCut (μ.mass U) (A.mass V)
  rw [show D = (D ⊓ p) ⊔ (D ⊓ pᶜ) by rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq] ]
  apply sup_le
  · let W := namedIidCylinderEvent 1 (markedCircleIIDCarrier I 1) (fun _ => U)
    have hW : D ≤ W =ᴮ bSet.prod U X :=
      namedIidCylinderEvent_eq 1 _ (fun _ => U) (fun _ => hUSub)
    have hCyl : D ≤ P.mass W =ᴮ nonnegativeMulCut (μ.mass U) (checkedCut 1) :=
      (le_inf le_top (le_iInf fun _ => hU)).trans
        (markedCircleIIDBorelProbabilityReading_cylinderLaw I 1 μ (fun _ => U))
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
    have hScale : D ⊓ pᶜ ≤ scaleCut 0 (μ.mass U) =ᴮ checkedCut 0 := by
      simpa only [scaleCut,lt_irrefl,if_false] using
        (bSet.bv_refl : D ⊓ pᶜ ≤ checkedCut 0 =ᴮ checkedCut 0)
    exact bSet.bv_trans hMass (bSet.bv_symm (bSet.bv_trans
      (nonnegativeMulCut_congr_on bSet.bv_refl hTail) (bSet.bv_trans hZero hScale)))

private def canonicalReading (I : Type) (n : ℕ) :
    NamedProbabilityCutReading (⊤ : B I) (namedIidCarrier n (markedCircleInputCarrier I))
      (namedIidCylinderSigma n (namedIidCarrier n (markedCircleInputCarrier I)) (circleTaggedBorel I 3))
      (markedCircleIIDBorelProbabilityGraph I n) (markedCircleIIDNullFamily I n) where
  mass := (markedCircleIIDBorelProbabilityReading I n).mass
  finite := by rw [← markedCircleIIDCarrier_eq]; exact (markedCircleIIDBorelProbabilityReading I n).finite
  countable := by rw [← markedCircleIIDCarrier_eq]; exact (markedCircleIIDBorelProbabilityReading I n).countable
  lookup := by rw [← markedCircleIIDCarrier_eq]; exact (markedCircleIIDBorelProbabilityReading I n).lookup
  one := by rw [← markedCircleIIDCarrier_eq]; exact (markedCircleIIDBorelProbabilityReading I n).one
  null_iff := by rw [← markedCircleIIDCarrier_eq]; exact (markedCircleIIDBorelProbabilityReading I n).null_iff

/-- The actual old fair-stream training graph with its entire Borel sigma
algebra is a valid IID product series for the actual single-input law. -/
def markedCircleIIDBorelProductSeries {I : Type}
    (μ : NamedProbabilityCutReading (⊤ : B I) (markedCircleInputCarrier I) (circleTaggedBorel I 3)
      (markedCircleBorelProbabilityGraph I) (markedCircleNullFamily I)) : NamedIidProductSeries μ where
  graph := markedCircleIIDBorelProbabilityGraph I
  nulls := markedCircleIIDNullFamily I
  reading := canonicalReading I
  probability n := by rw [← markedCircleIIDCarrier_eq]; exact markedCircleIIDBorelProbabilityGraph_law I n
  rectangles n := by
    change NamedRectangleProductLaw _ _ _ _ (markedCircleIIDBorelProbabilityReading I n).mass
      (markedCircleIIDBorelProbabilityReading I (n+1)).mass
    rw [← markedCircleIIDCarrier_eq]
    cases n with
    | zero => exact iidRectangle_zero I μ
    | succ n => exact iidRectangle_succ I μ n

/-- Exact equality of the old restricted Borel probability graph and the
canonical IID graph, on all named Borel events and for all finite sample counts. -/
theorem markedCircleIIDBorelProbabilityGraph_eq_canonical {I : Type}
    (μ : NamedProbabilityCutReading (⊤ : B I) (markedCircleInputCarrier I) (circleTaggedBorel I 3)
      (markedCircleBorelProbabilityGraph I) (markedCircleNullFamily I))
    (P : NamedIidProductSeries μ) (n : ℕ) :
    (⊤ : B I) ≤ markedCircleIIDBorelProbabilityGraph I n =ᴮ P.graph n :=
  (markedCircleIIDBorelProductSeries μ).graph_eq P n

/-- Read the same cut in either graph under any local Borel-membership condition. -/
theorem markedCircleIIDBorelMass_eq_canonical {I : Type}
    (μ : NamedProbabilityCutReading (⊤ : B I) (markedCircleInputCarrier I) (circleTaggedBorel I 3)
      (markedCircleBorelProbabilityGraph I) (markedCircleNullFamily I))
    (P : NamedIidProductSeries μ) (n : ℕ) {Γ : B I} {U : Name I}
    (hU : Γ ≤ U ∈ᴮ namedIidCylinderSigma n (markedCircleIIDCarrier I n) (circleTaggedBorel I 3)) :
    Γ ≤ (markedCircleIIDBorelProbabilityReading I n).mass U =ᴮ (P.reading n).mass U := by
  have hUc : Γ ≤ U ∈ᴮ namedIidCylinderSigma n (namedIidCarrier n (markedCircleInputCarrier I))
      (circleTaggedBorel I 3) := by
    rw [← markedCircleIIDCarrier_eq]
    exact hU
  exact (le_inf le_top hUc).trans ((canonicalReading I n).mass_eq_of_graph_eq (P.reading n)
    ((P.probability n).function.trans (inf_le_left.trans inf_le_left))
    (markedCircleIIDBorelProbabilityGraph_eq_canonical μ P n) U)

#print axioms markedCircleIIDBorelMass_eq_canonical
#print axioms markedCircleIIDBorelProductSeries
#print axioms markedCircleIIDBorelProbabilityGraph_eq_canonical

end A4MarkedCircle
