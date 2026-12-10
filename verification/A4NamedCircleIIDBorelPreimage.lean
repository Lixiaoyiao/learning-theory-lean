import A4NamedCircleIIDNativeReadout
import A4NamedFunctionPreimageBorel

/-! The genuine IID decoder pulls the entire internal cylinder sigma
algebra back to the actual binary Borel family. -/

open LeanPapers.DirectSums.Risk
open A4Probability A4RationalCovers A4CH A4Borel
open Lattice
open scoped bSet Flypitch

noncomputable section
namespace A4MarkedCircle

open private iidCylinderSection iidCylinderPreimage_realizes from A4NamedCircleIIDNativeReadout
open private iidCylinderGeneratorValue_ext from A4CHNamedIidMeasureGraph

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

theorem markedCircleIIDCylinder_preimage_borel {I : Type} {Γ : B I} (n : ℕ) (U : Fin n → Name I)
    (hU : ∀ i, Γ ≤ U i ∈ᴮ circleTaggedBorel I 3) :
    Γ ≤ binaryDecoderPreimage (markedCircleIIDDecodeGraph I n)
      (namedIidCylinderEvent n (markedCircleIIDCarrier I n) U) ∈ᴮ binaryBorel I := by
  have hb (i : Fin n) : Γ ≤ markedCirclePreimage (U i) ∈ᴮ measuredSectionFamily I :=
    bSet.mem_congr bSet.bv_refl (le_top.trans (binaryBorel_eq_measuredSectionFamily I))
      (markedCircleBorel_preimage (hU i))
  choose E hE using fun i => measuredSectionFamily_represents (hb i)
  exact bSet.mem_congr (bSet.bv_symm (iidCylinderPreimage_realizes n U E hE)) bSet.bv_refl
    (le_top.trans (namedBinarySection_mem_binaryBorel (iidCylinderSection n E)))

theorem markedCircleIIDBorel_preimage {I : Type} {Γ : B I} (n : ℕ) {W : Name I}
    (hW : Γ ≤ W ∈ᴮ namedIidCylinderSigma n (markedCircleIIDCarrier I n) (circleTaggedBorel I 3)) :
    Γ ≤ binaryDecoderPreimage (markedCircleIIDDecodeGraph I n) W ∈ᴮ binaryBorel I := by
  let Z := markedCircleIIDCarrier I n
  let σ := circleTaggedBorel I 3
  let decoder := markedCircleIIDDecodeGraph I n
  let C := namedIidCylinderGenerators n Z σ
  have hC : (⊤ : B I) ≤ C ⊆ᴮ bSet.bv_powerset Z := le_top.trans bSet.subset.mk_subset
  have hPre (A : Name I) : (⊤ : B I) ⊓ (A ∈ᴮ C) ≤ binaryDecoderPreimage decoder A ∈ᴮ binaryBorel I := by
    have hMem : (A ∈ᴮ C) = (A ∈ᴮ bSet.bv_powerset Z) ⊓ iidCylinderGeneratorValue n Z σ A := by
      unfold C namedIidCylinderGenerators
      exact comprehension_mem_value _ _ (iidCylinderGeneratorValue_ext n Z σ) A
    rw [top_inf_eq,hMem]
    apply inf_le_right.trans
    unfold iidCylinderGeneratorValue
    apply iSup_le
    intro U
    let D := (⨅ i, U i ∈ᴮ σ) ⊓ (A =ᴮ namedIidCylinderEvent n Z U)
    have hU (i : Fin n) : D ≤ U i ∈ᴮ σ := inf_le_left.trans (iInf_le _ i)
    have he : D ≤ A =ᴮ namedIidCylinderEvent n Z U := inf_le_right
    exact bSet.mem_congr (bSet.bv_symm (binaryDecoderPreimage_congr decoder he)) bSet.bv_refl
      (markedCircleIIDCylinder_preimage_borel n U hU)
  apply (le_inf le_top hW).trans
  exact namedPreimage_mem_of_generatedPreimages (markedCircleIIDDecodeGraph_is_function I n)
    (generatedBorelName_sigmaFamily (binaryCarrier I) (binaryBorelGenerators I)) hC hPre W

#print axioms markedCircleIIDBorel_preimage

end A4MarkedCircle
