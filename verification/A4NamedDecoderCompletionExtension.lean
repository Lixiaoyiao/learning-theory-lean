import A4NamedDecoderBorelLaw
import A4NamedCircleCompletionMatching
import A4CHNamedCompletedReferenceLaw

/-! The canonical completion of a named Borel decoder law embeds
into the original completed decoder family with the same masses. -/

open LeanPapers.DirectSums.Risk
open A4RationalCovers A4Probability A4BooleanReal A4Borel A4CH
open MeasureTheory Lattice
open scoped bSet Flypitch

noncomputable section
namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

set_option maxHeartbeats 1450000 in
private theorem decoderCompletedLookup_of_Borel_rep {I : Type} {D : B I} {X σ decoder : Name I}
    (hFn : (⊤ : B I) ≤ bSet.is_function (binaryCarrier I) X decoder)
    (hPre : ∀ {Γ : B I} {U : Name I}, Γ ≤ U ∈ᴮ σ → Γ ≤ binaryDecoderPreimage decoder U ∈ᴮ binaryBorel I)
    (μ : NamedProbabilityCutReading (⊤ : B I) X σ (decoderBorelProbabilityGraph X σ decoder)
      (binaryPushforwardNullFamily X decoder))
    {P Q N : Name I} (hSub : D ≤ P ⊆ᴮ X) (hQ : D ≤ Q ∈ᴮ σ) (hN : D ≤ N ∈ᴮ σ)
    (hZ : D ≤ μ.mass N =ᴮ checkedCut 0) (hAgree : D ≤ namedAgreesOff P Q N) :
    D ≤ bSet.pair P (μ.mass Q) ∈ᴮ binaryPushforwardCompletedProbabilityGraph X decoder := by
  have hQold : D ≤ bSet.pair Q (μ.mass Q) ∈ᴮ binaryPushforwardCompletedProbabilityGraph X decoder :=
    ((le_inf le_top hQ).trans (μ.lookup Q)).trans ((decoderBorelProbabilityGraph_lookup _ _ _ _ _).le.trans inf_le_right)
  have hNold : D ≤ N ∈ᴮ binaryPushforwardNullFamily X decoder :=
    (le_inf le_rfl hZ).trans (le_bihimp_iff.mp ((le_inf le_top hN).trans (μ.null_iff N))).2
  have hRep : D ≤ binaryDecoderPreimage decoder Q ∈ᴮ measuredSectionFamily I :=
    bSet.mem_of_mem_subset (le_top.trans (binaryBorel_subset_sections I)) (hPre hQ)
  obtain ⟨E,hE⟩ := measuredSectionFamily_represents hRep
  let p := namedSectionDataProbability E
  have hPold : D ≤ bSet.pair P p ∈ᴮ binaryPushforwardCompletedProbabilityGraph X decoder :=
    binaryPushforwardCompletedProbabilityGraph_of_null_patch X decoder P Q N E
      (le_top.trans hFn) hSub hE hNold hAgree
  have hQp : D ≤ bSet.pair Q p ∈ᴮ binaryPushforwardCompletedProbabilityGraph X decoder :=
    binaryPushforwardProbabilityGraph_of_represented_section _ _ _ E
      (sigmaEvent_subset (le_top.trans μ.finite.sigma) hQ) hE
  have hp : D ≤ p =ᴮ μ.mass Q :=
    bSet.eq_of_is_func_of_eq
      (le_top.trans ((binaryPushforwardCompletedProbabilityGraph_is_function X decoder).trans
        (inf_le_left.trans inf_le_left))) bSet.bv_refl hQp hQold
  exact bSet.mem_congr (bSet.pair_congr bSet.bv_refl hp) bSet.bv_refl hPold

/-- Every event in the canonical completion has its canonical mass
in the original completed decoder graph. -/
theorem decoderBorelCompletion_lookup {I : Type} {D : B I} {X σ decoder P : Name I}
    (hFn : (⊤ : B I) ≤ bSet.is_function (binaryCarrier I) X decoder)
    (hPre : ∀ {Γ : B I} {U : Name I}, Γ ≤ U ∈ᴮ σ → Γ ≤ binaryDecoderPreimage decoder U ∈ᴮ binaryBorel I)
    (μ : NamedProbabilityCutReading (⊤ : B I) X σ (decoderBorelProbabilityGraph X σ decoder)
      (binaryPushforwardNullFamily X decoder))
    (C : NamedCompletedReferenceLaw μ)
    (hP : D ≤ P ∈ᴮ namedCompletedFamily X σ (namedBorelOuterNull X σ μ.mass)) :
    D ≤ bSet.pair P (C.reading.mass P) ∈ᴮ binaryPushforwardCompletedProbabilityGraph X decoder := by
  obtain ⟨Q,N,hQ,hN,hZ,hOff⟩ := exists_namedCompletedBorel_rep μ le_top hP
  have hSub : D ≤ P ⊆ᴮ X := sigmaEvent_subset (le_top.trans C.reading.finite.sigma) hP
  have hOld := decoderCompletedLookup_of_Borel_rep hFn hPre μ hSub hQ hN hZ hOff
  have hσ : D ≤ sigmaFamilyValue X σ := le_top.trans μ.finite.sigma
  have h₀ : D ≤ (∅ : Name I) ∈ᴮ namedBorelOuterNull X σ μ.mass := le_top.trans (namedBorelOuterNull_empty μ)
  have hQ' := namedCompletedFamily_contains hσ hQ h₀
  have hN' := namedCompletedFamily_contains hσ hN h₀
  have hCompN := bSet.bv_trans ((le_inf le_top hN).trans (C.preserves_borel_mass N)) hZ
  have hMass := bSet.bv_trans ((C.reading.finite.on (show D ≤ (⊤ : B I) from le_top)).eq_of_agreesOff
    hP hQ' hN' hCompN hOff) ((le_inf le_top hQ).trans (C.preserves_borel_mass Q))
  exact bSet.mem_congr (bSet.pair_congr bSet.bv_refl (bSet.bv_symm hMass)) bSet.bv_refl hOld

/-- The canonical completed null events are genuine old decoder null
events, with masses certified by the actual original graph. -/
theorem decoderBorelCompletion_null {I : Type} {D : B I} {X σ decoder P : Name I}
    (hFn : (⊤ : B I) ≤ bSet.is_function (binaryCarrier I) X decoder)
    (hPre : ∀ {Γ : B I} {U : Name I}, Γ ≤ U ∈ᴮ σ → Γ ≤ binaryDecoderPreimage decoder U ∈ᴮ binaryBorel I)
    (μ : NamedProbabilityCutReading (⊤ : B I) X σ (decoderBorelProbabilityGraph X σ decoder)
      (binaryPushforwardNullFamily X decoder))
    (C : NamedCompletedReferenceLaw μ) (hN : D ≤ P ∈ᴮ namedBorelOuterNull X σ μ.mass) :
    D ≤ P ∈ᴮ binaryPushforwardNullFamily X decoder := by
  have hP := namedBorelOuterNull_in_completion μ le_top hN
  have hZero : D ≤ C.reading.mass P =ᴮ checkedCut 0 :=
    (le_inf le_rfl hN).trans (le_bihimp_iff.mp ((le_inf le_top hP).trans (C.reading.null_iff P))).1
  have hC : (⊤ : B I) ≤ measurableRationalCutName (fun _ : I → ℕ → Bool => (0 : ℝ)) measurable_const =ᴮ checkedCut 0 := by
    simpa only [Rat.cast_zero] using (measurableRationalCut_const_rat (I := I) 0)
  have hOld := decoderBorelCompletion_lookup hFn hPre μ C hP
  exact binaryPushforwardNullFamily_mem_of_probability_zero X decoder P
    (bSet.mem_congr (bSet.pair_congr bSet.bv_refl (bSet.bv_trans hZero (bSet.bv_symm (le_top.trans hC))))
      bSet.bv_refl hOld)

#print axioms decoderBorelCompletion_lookup
#print axioms decoderBorelCompletion_null

end A4MarkedCircle
