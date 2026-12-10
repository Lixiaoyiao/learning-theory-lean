import A4NamedSectionBorelCantelli
import A4NamedCircleProbabilitySectionBridge

/-! Summable exceptional sections along the circle parameters used in A.4. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle
open LeanPapers.DirectSums.Risk.MeasurableEventGerm A4Probability A4RationalCovers
open MeasureTheory Set Filter Lattice
open scoped bSet Flypitch ENNReal

noncomputable section

namespace A4MarkedCircle

private abbrev Stream := ℕ → Bool
private abbrev Sample (I : Type) := I → Stream
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := bSet (B I)
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

/-- The Haar parameter read from a single independent binary real. -/
def fairHaarParameter (w : Stream) : G := (fairRationalPoint w : G)

theorem fairHaarParameter_measurePreserving :
    MeasurePreserving fairHaarParameter fairBinaryRealMeasure haar := by
  have h := AddCircle.measurePreserving_mk (1 : ℝ) 0
  rw [zero_add,restrict_Ioc_eq_restrict_Icc] at h
  exact h.comp fairRationalPoint_measurePreserving

private abbrev coordinateHaar {I : Type} (j : I) (ω : Sample I) : G := fairHaarParameter (ω j)

private theorem coordinateHaar_measurable {I : Type} (j : I) : Measurable (coordinateHaar j) :=
  fairHaarParameter_measurePreserving.measurable.comp (measurable_pi_apply j)

/-- The Haar decoder gives the very same internal parameter used by the
small nonnull family and the fresh-coordinate argument. -/
theorem namedCircleParam_coordinate {I : Type} (j : I) :
    (⊤ : B I) ≤ namedCircleParam (coordinateHaar j) (coordinateHaar_measurable j) =ᴮ randomLebesgueCutName j := by
  rw [← ofSet_univ]
  unfold namedCircleParam randomLebesgueCutName
  apply measuredCut_eq_of_ae_on
  have h := coordinateRationalPoint_measurePreserving j
  rw [← restrict_Ioc_eq_restrict_Icc] at h
  have hUnit := h.quasiMeasurePreserving.ae (ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) 1)))
  filter_upwards [hUnit] with ω hω _
  change realRepresentative ((coordinateRationalPoint j ω : ℝ) : G) = coordinateRationalPoint j ω
  unfold realRepresentative circleLebesgueUnitEquiv
  change (AddCircle.equivIoc (1 : ℝ) 0 ((coordinateRationalPoint j ω : ℝ) : G)).val = _
  rw [AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) (a := 0) (by simpa only [zero_add] using hω)]

/-- Decode the bad events into the actual Haar sections and take their
internal limsup. The independent parameter misses that limsup under the
given forcing condition if the conditional probabilities are summable. -/
theorem namedHaarLimsupSection_fresh {I : Type} (E : ℕ → Set (Sample I × G))
    (hE : ∀ n, MeasurableSet (E n)) (A : Set (Sample I)) (hA : MeasurableSet A)
    (hSum : ∀ᵐ ω ∂randomRealProductMeasure I, ω ∈ A → (∑' n, haar (Prod.mk ω ⁻¹' E n)) ≠ ∞) :
    let L := binaryLimsupSection (fun n => decoderSectionData fairHaarParameter
      fairHaarParameter_measurePreserving.measurable (E n) (hE n))
    ∃ S : Set I, S.Countable ∧ ∀ j ∉ S,
      (ofSet A hA : B I) ⊓ (randomRealName j ∈ᴮ namedBinarySection L.val L.property) = ⊥ := by
  apply namedBinaryLimsupSection_fresh
  filter_upwards [hSum] with ω hω hmem
  have h (n : ℕ) : fairBinaryRealMeasure (fairHaarParameter ⁻¹' (Prod.mk ω ⁻¹' E n)) =
      haar (Prod.mk ω ⁻¹' E n) := by
    have hs : MeasurableSet (Prod.mk ω ⁻¹' E n) :=
      (hE n).preimage (measurable_const.prodMk measurable_id)
    rw [← Measure.map_apply (μ := fairBinaryRealMeasure) fairHaarParameter_measurePreserving.measurable hs,
      fairHaarParameter_measurePreserving.map_eq]
  change (∑' n, fairBinaryRealMeasure (fairHaarParameter ⁻¹' (Prod.mk ω ⁻¹' E n))) ≠ ∞
  simpa only [h] using hω hmem

/-- Apply the summable Haar bound to a Boolean-valued event on the exact
circle names. A measurable representation may be supplied as a one-sided
bound on the failure event. -/
theorem namedHaarFailure_fresh {I : Type} (E : ℕ → Set (Sample I × G))
    (hE : ∀ n, MeasurableSet (E n)) (A : Set (Sample I)) (hA : MeasurableSet A)
    (hSum : ∀ᵐ ω ∂randomRealProductMeasure I, ω ∈ A → (∑' n, haar (Prod.mk ω ⁻¹' E n)) ≠ ∞)
    (failure : Name I → B I) (hExt : bSet.B_ext failure)
    (hFailure : ∀ (f : Sample I → G) (hf : Measurable f), (ofSet A hA : B I) ⊓ failure (namedCircleParam f hf) ≤
      ⨅ k : ℕ, ⨆ n : {n : ℕ // k ≤ n}, ofSet ((fun ω => (ω,f ω)) ⁻¹' E n)
        ((hE n).preimage (measurable_id.prodMk hf))) :
    ∃ S : Set I, S.Countable ∧ ∀ j ∉ S, (ofSet A hA : B I) ⊓ failure (randomLebesgueCutName j) = ⊥ := by
  obtain ⟨S,hS,hFresh⟩ := namedHaarLimsupSection_fresh E hE A hA hSum
  refine ⟨S,hS,fun j hj => le_antisymm ?_ bot_le⟩
  let f := coordinateHaar j
  let hf := coordinateHaar_measurable j
  have hName : failure (randomLebesgueCutName j) ≤ failure (namedCircleParam f hf) := by
    have hEq := hExt (randomLebesgueCutName j) (namedCircleParam f hf)
    exact (le_inf (le_top.trans (bSet.bv_symm (namedCircleParam_coordinate j))) le_rfl).trans hEq
  refine (le_inf inf_le_left ((inf_le_inf_left _ hName).trans (hFailure f hf))).trans ?_
  specialize hFresh j hj
  have hm : Measurable (fun ω : Sample I => ω j) := measurable_pi_apply j
  rw [show randomRealName j = measurableBinaryName (fun ω : Sample I => ω j) hm from rfl,
    namedBinarySection_mem_measuredPoint] at hFresh
  have hEvent (n : ℕ) : MeasurableSet ((fun ω => (ω,f ω)) ⁻¹' E n) :=
    (hE n).preimage (measurable_id.prodMk hf)
  have he : (⨅ k : ℕ, ⨆ n : {n : ℕ // k ≤ n}, (ofSet ((fun ω => (ω,f ω)) ⁻¹' E n) (hEvent n) : B I)) =
      ofSet (⋂ k : ℕ, ⋃ n : {n : ℕ // k ≤ n}, (fun ω => (ω,f ω)) ⁻¹' E n)
        (MeasurableSet.iInter (fun _ => MeasurableSet.iUnion (fun n => hEvent n))) := by
    simp_rw [← ofSet_iUnion]
    rw [← ofSet_iInter]
  rw [he]
  refine (le_of_eq ?_).trans hFresh.le
  congr 1
  apply ofSet_congr _ _ _
  ext ω
  simp only [mem_preimage,mem_iInter,mem_iUnion,binaryLimsupSection,decoderSectionData,f,coordinateHaar]

#print axioms namedCircleParam_coordinate
#print axioms namedHaarLimsupSection_fresh
#print axioms namedHaarFailure_fresh

end A4MarkedCircle
