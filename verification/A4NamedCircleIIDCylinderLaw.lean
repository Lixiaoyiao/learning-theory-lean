import A4NamedCircleIIDNativeReadout
import A4MeasuredCutFiniteProducts

/-! The original marked-circle IID training graph satisfies the exact
named cylinder multiplication law on its actual Borel input events. -/

open LeanPapers.DirectSums.Risk
open A4Probability A4RationalCovers A4CH
open Set MeasureTheory Lattice
open scoped bSet Flypitch

noncomputable section
namespace A4MarkedCircle

open private sectionProbability sectionProbability_measurable from A4NamedProbabilitySections

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

private theorem namedBinarySectionProbability_eq_iidProduct {I : Type} (n : ℕ)
    (E : Fin n → SectionData I) (H : SectionData I)
    (h : ∀ ω, fairBinaryRealMeasure.real (Prod.mk ω ⁻¹' H.val) =
      ∏ i : Fin n, fairBinaryRealMeasure.real (Prod.mk ω ⁻¹' (E i).val)) :
    (⊤ : B I) ≤ namedBinarySectionProbability H.val H.property =ᴮ
      namedIidCutProduct n (fun i => namedBinarySectionProbability (E i).val (E i).property) := by
  have he : namedBinarySectionProbability H.val H.property =
      measurableRationalCutName (fun ω => ∏ i : Fin n, sectionProbability (E i).val ω)
        (Finset.measurable_fun_prod _ (fun i _ => sectionProbability_measurable (E i).property)) := by
    unfold namedBinarySectionProbability
    congr 1
    funext ω
    exact h ω
  rw [he]
  exact bSet.bv_symm (measurableRationalCut_namedIidProduct n
    (fun i => sectionProbability (E i).val) (fun i => sectionProbability_measurable (E i).property)
    (fun i ω => ENNReal.toReal_nonneg))

/-- The actual named training graph realizes the independent product
on every internal Borel cylinder, for all Boolean names and sample sizes. -/
theorem markedCircleIIDCylinderGraphLaw (I : Type) (n : ℕ) :
    NamedIidCylinderGraphLaw (⊤ : B I) n (markedCircleIIDCarrier I n) (circleTaggedBorel I 3)
      (markedCircleBorelProbabilityGraph I) (markedCircleIIDProbabilityGraph I n) := by
  intro U p a
  let W := namedIidCylinderEvent n (markedCircleIIDCarrier I n) U
  let D := (⊤ : B I) ⊓ (⨅ i, (U i ∈ᴮ circleTaggedBorel I 3) ⊓
      (bSet.pair (U i) (p i) ∈ᴮ markedCircleBorelProbabilityGraph I)) ⊓
      (bSet.pair W a ∈ᴮ markedCircleIIDProbabilityGraph I n)
  have hU (i : Fin n) : D ≤ (U i ∈ᴮ circleTaggedBorel I 3) ⊓
      (bSet.pair (U i) (p i) ∈ᴮ markedCircleBorelProbabilityGraph I) :=
    inf_le_left.trans (inf_le_right.trans (iInf_le _ i))
  obtain ⟨E,H,hE,hH,hNative⟩ := markedCircleIIDCylinder_native_readout n U
    (Γ := D) (fun i => (hU i).trans inf_le_left)
  have hMarginal (i : Fin n) : D ≤ bSet.pair (U i) (p i) ∈ᴮ markedCircleCompletedProbabilityGraph I := by
    have hi := (hU i).trans inf_le_right
    rw [markedCircleBorelProbabilityGraph,namedGraphOfValues_mem _ _ _ (fun _ => bSet.B_ext_pair_mem_left)
      (fun _ => bSet.B_ext_pair_mem_right)] at hi
    exact hi.trans inf_le_right
  have hP (i : Fin n) : D ≤ namedBinarySectionProbability (E i).val (E i).property =ᴮ p i :=
    bSet.eq_of_is_func_of_eq
      (le_top.trans ((markedCircleCompletedProbabilityGraph_is_function I).trans (inf_le_left.trans inf_le_left)))
      bSet.bv_refl (hE i) (hMarginal i)
  have hH' : D ≤ a =ᴮ namedBinarySectionProbability H.val H.property :=
    bSet.eq_of_is_func_of_eq
      (le_top.trans ((markedCircleIIDProbabilityGraph_is_function I n).trans (inf_le_left.trans inf_le_left)))
      bSet.bv_refl inf_le_right hH
  exact bSet.bv_trans hH' (bSet.bv_trans
    (le_top.trans (namedBinarySectionProbability_eq_iidProduct n E H hNative))
    (namedIidCutProduct_congr_on n (fun i => namedBinarySectionProbability (E i).val (E i).property) p hP))

#print axioms markedCircleIIDCylinderGraphLaw

end A4MarkedCircle
