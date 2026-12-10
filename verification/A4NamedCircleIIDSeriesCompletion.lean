import A4NamedCircleIIDBorelUniqueness
import A4NamedDecoderCompletionExtension

/-! The canonical IID completion and its probability values embed into
the original marked-circle IID experiment for any canonical product series. -/

open LeanPapers.DirectSums.Risk
open A4Probability A4RationalCovers A4BooleanReal A4Borel A4CH
open Set MeasureTheory Lattice
open scoped bSet Flypitch

noncomputable section
namespace A4MarkedCircle

open private decoderCompletedLookup_of_Borel_rep from A4NamedDecoderCompletionExtension

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

variable {I : Type} {D : B I}
variable {μ : NamedProbabilityCutReading (⊤ : B I) (markedCircleInputCarrier I) (circleTaggedBorel I 3)
  (markedCircleBorelProbabilityGraph I) (markedCircleNullFamily I)}

private abbrev Y (I : Type) (n : ℕ) := namedIidCarrier n (markedCircleInputCarrier I)

private abbrev σ (I : Type) (n : ℕ) := namedIidCylinderSigma n (Y I n) (circleTaggedBorel I 3)

private abbrev N (P : NamedIidProductSeries μ) (n : ℕ) :=
  namedBorelOuterNull (Y I n) (σ I n) (P.reading n).mass

private abbrev F (P : NamedIidProductSeries μ) (n : ℕ) := namedCompletedFamily (Y I n) (σ I n) (N P n)

set_option maxHeartbeats 1600000 in
/-- Exact original decoder probability of every event in the canonical
completion of the independently constructed Borel IID law. -/
theorem markedCircleIIDSeriesCompletion_lookup (P : NamedIidProductSeries μ) (n : ℕ) {U : Name I}
    (hU : D ≤ U ∈ᴮ F P n) :
    D ≤ bSet.pair U ((P.reading n).completion.reading.mass U) ∈ᴮ markedCircleIIDProbabilityGraph I n := by
  let ν := P.reading n
  let C := ν.completion
  let νold := markedCircleIIDBorelProbabilityReading I n
  obtain ⟨Q,E,hQ,hE,hZ,hOff⟩ := exists_namedCompletedBorel_rep ν le_top hU
  have hSub : D ≤ U ⊆ᴮ markedCircleIIDCarrier I n := by
    rw [markedCircleIIDCarrier_eq]
    exact sigmaEvent_subset (le_top.trans C.reading.finite.sigma) hU
  have hQold : D ≤ Q ∈ᴮ namedIidCylinderSigma n (markedCircleIIDCarrier I n) (circleTaggedBorel I 3) := by
    rw [markedCircleIIDCarrier_eq]
    exact hQ
  have hEold : D ≤ E ∈ᴮ namedIidCylinderSigma n (markedCircleIIDCarrier I n) (circleTaggedBorel I 3) := by
    rw [markedCircleIIDCarrier_eq]
    exact hE
  have hZold : D ≤ νold.mass E =ᴮ checkedCut 0 :=
    bSet.bv_trans (markedCircleIIDBorelMass_eq_canonical μ P n hEold) hZ
  have hRow : D ≤ bSet.pair U (νold.mass Q) ∈ᴮ markedCircleIIDProbabilityGraph I n :=
    decoderCompletedLookup_of_Borel_rep (markedCircleIIDDecodeGraph_is_function I n)
      (fun h => markedCircleIIDBorel_preimage n h) νold hSub hQold hEold hZold hOff
  have hσ : D ≤ sigmaFamilyValue (Y I n) (σ I n) := le_top.trans ν.finite.sigma
  have h₀ : D ≤ (∅ : Name I) ∈ᴮ N P n := le_top.trans (namedBorelOuterNull_empty ν)
  have hQ' := namedCompletedFamily_contains hσ hQ h₀
  have hE' := namedCompletedFamily_contains hσ hE h₀
  have hCZ := bSet.bv_trans ((le_inf le_top hE).trans (C.preserves_borel_mass E)) hZ
  have hMass : D ≤ C.reading.mass U =ᴮ ν.mass Q :=
    bSet.bv_trans ((C.reading.finite.on (show D ≤ (⊤ : B I) from le_top)).eq_of_agreesOff
      hU hQ' hE' hCZ hOff) ((le_inf le_top hQ).trans (C.preserves_borel_mass Q))
  exact bSet.mem_congr (bSet.pair_congr bSet.bv_refl
    (bSet.bv_trans (markedCircleIIDBorelMass_eq_canonical μ P n hQold) (bSet.bv_symm hMass))) bSet.bv_refl hRow

theorem markedCircleIIDSeriesCompletion_subset (P : NamedIidProductSeries μ) (n : ℕ) :
    (⊤ : B I) ≤ F P n ⊆ᴮ markedCircleIIDCompletedFamily I n := by
  apply namedEvent_subset_of_mem
  intro U
  have hg := markedCircleIIDSeriesCompletion_lookup P n
    (show (⊤ : B I) ⊓ (U ∈ᴮ F P n) ≤ _ from inf_le_right)
  exact bSet.mem_left_of_prod_mem
    (bSet.mem_of_mem_subset (le_top.trans ((markedCircleIIDProbabilityGraph_is_function I n).trans inf_le_right)) hg)

theorem markedCircleIIDSeriesOuterNull_subset (P : NamedIidProductSeries μ) (n : ℕ) :
    (⊤ : B I) ≤ N P n ⊆ᴮ markedCircleIIDNullFamily I n := by
  apply namedEvent_subset_of_mem
  intro U
  let G := (⊤ : B I) ⊓ (U ∈ᴮ N P n)
  let ν := P.reading n
  let C := ν.completion
  have hU : G ≤ U ∈ᴮ F P n := namedBorelOuterNull_in_completion ν le_top inf_le_right
  have hZero : G ≤ C.reading.mass U =ᴮ checkedCut 0 :=
    (le_inf le_rfl inf_le_right).trans (le_bihimp_iff.mp ((le_inf le_top hU).trans (C.reading.null_iff U))).1
  have hC : (⊤ : B I) ≤ measurableRationalCutName (fun _ : I → ℕ → Bool => (0 : ℝ)) measurable_const =ᴮ checkedCut 0 := by
    simpa only [Rat.cast_zero] using (measurableRationalCut_const_rat (I := I) 0)
  exact binaryPushforwardNullFamily_mem_of_probability_zero _ _ U
    (bSet.mem_congr (bSet.pair_congr bSet.bv_refl (bSet.bv_trans hZero (bSet.bv_symm (le_top.trans hC))))
      bSet.bv_refl (markedCircleIIDSeriesCompletion_lookup P n hU))

#print axioms markedCircleIIDSeriesCompletion_lookup
#print axioms markedCircleIIDSeriesCompletion_subset
#print axioms markedCircleIIDSeriesOuterNull_subset

end A4MarkedCircle
