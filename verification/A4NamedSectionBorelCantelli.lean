import A4NamedProbabilitySections
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Borel–Cantelli for the actual named binary probability sections. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open MeasureTheory Set Filter Lattice
open scoped bSet Flypitch ENNReal

noncomputable section

namespace A4Probability

private abbrev Stream := ℕ → Bool
private abbrev Sample (I : Type) := I → Stream
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := bSet (B I)

private def restrictSection {I X : Type} (S : Set I) (p : Sample I × X) :
    (S → Stream) × X := (S.restrict p.1,p.2)

private theorem section_countable_support {I X : Type} [MeasurableSpace X]
    {E : Set (Sample I × X)} (hE : MeasurableSet E) :
    ∃ S : Set I, S.Countable ∧ ∃ F : Set ((S → Stream) × X), MeasurableSet F ∧
      restrictSection S ⁻¹' F = E := by
  let C : Set (Set (Sample I × X)) :=
    Set.image2 (· ×ˢ ·) {s : Set (Sample I) | MeasurableSet s} {t : Set X | MeasurableSet t}
  have hC : MeasurableSpace.generateFrom C = (inferInstance : MeasurableSpace (Sample I × X)) :=
    generateFrom_prod
  have hgen : MeasurableSet[MeasurableSpace.generateFrom C] E := hC.symm ▸ hE
  refine MeasurableSpace.generateFrom_induction C (fun A _ =>
    ∃ S : Set I, S.Countable ∧ ∃ F : Set ((S → Stream) × X), MeasurableSet F ∧
      restrictSection S ⁻¹' F = A) ?_ ?_ ?_ ?_ E hgen
  · rintro _ ⟨A,hA,T,hT,rfl⟩ _
    obtain ⟨S,hS,F,hF,hEq⟩ := measurableSet_eq_preimage_countable_coordinates hA
    refine ⟨S,hS,F ×ˢ T,hF.prod hT,?_⟩
    ext p
    change (S.restrict p.1 ∈ F ∧ p.2 ∈ T) ↔ p.1 ∈ A ∧ p.2 ∈ T
    rw [← hEq]
    rfl
  · exact ⟨∅,countable_empty,∅,MeasurableSet.empty,rfl⟩
  · rintro _ _ ⟨S,hS,F,hF,rfl⟩
    exact ⟨S,hS,Fᶜ,hF.compl,preimage_compl⟩
  · intro E _ ih
    choose S hS F hF hEq using ih
    let U := ⋃ k, S k
    let project (k : ℕ) (p : (U → Stream) × X) : (S k → Stream) × X :=
      ((fun i => p.1 ⟨i.val,subset_iUnion S k i.property⟩),p.2)
    have hProject (k : ℕ) : Measurable (project k) :=
      (measurable_pi_iff.mpr (fun j : S k =>
        (measurable_pi_apply (⟨j.val,subset_iUnion S k j.property⟩ : U)).comp measurable_fst)).prodMk
          measurable_snd
    refine ⟨U,Set.countable_iUnion hS,⋃ k, project k ⁻¹' F k,
      MeasurableSet.iUnion (fun k => (hF k).preimage (hProject k)),?_⟩
    ext p
    simp only [mem_preimage,mem_iUnion]
    exact exists_congr (fun k => by rw [← hEq k]; rfl)

/-- An almost-sure null family of measurable sections, restricted to an
arbitrary Boolean condition, misses every coordinate outside countable
support. The event is evaluated at the actual named independent real. -/
theorem namedBinarySection_fresh_null_on {I : Type} (E : SectionData I)
    (A : Set (Sample I)) (hA : MeasurableSet A)
    (hNull : ∀ᵐ ω ∂randomRealProductMeasure I, ω ∈ A →
      fairBinaryRealMeasure (Prod.mk ω ⁻¹' E.val) = 0) :
    ∃ S : Set I, S.Countable ∧ ∀ j ∉ S,
      (ofSet A hA : B I) ⊓ (randomRealName j ∈ᴮ namedBinarySection E.val E.property) = ⊥ := by
  let gated := Prod.fst ⁻¹' A ∩ E.val
  have hGated : MeasurableSet gated := (hA.preimage measurable_fst).inter E.property
  obtain ⟨S,hS,F,hF,hEq⟩ := section_countable_support hGated
  have hp : MeasurePreserving (S.restrict : Sample I → (S → Stream))
      (randomRealProductMeasure I) (randomRealProductMeasure S) :=
    ⟨Set.measurable_restrict S,Measure.infinitePi_map_restrict' (fun _ : I => fairBinaryRealMeasure)⟩
  have hNullF : ∀ᵐ v ∂randomRealProductMeasure S, fairBinaryRealMeasure (Prod.mk v ⁻¹' F) = 0 := by
    have hM : MeasurableSet {v : S → Stream | fairBinaryRealMeasure (Prod.mk v ⁻¹' F) = 0} :=
      measurableSet_eq_fun (measurable_measure_prodMk_left hF) measurable_const
    rw [← hp.map_eq]
    apply (ae_map_iff hp.measurable.aemeasurable hM).mpr
    filter_upwards [hNull] with ω hω
    have he : Prod.mk (S.restrict ω) ⁻¹' F = Prod.mk ω ⁻¹' gated := by
      rw [← hEq]
      rfl
    rw [he]
    by_cases h : ω ∈ A
    · convert hω h using 2
      ext z
      simp [gated,h]
    · rw [show Prod.mk ω ⁻¹' gated = ∅ by ext z; simp [gated,h],measure_empty]
  refine ⟨S,hS,fun j hj => ?_⟩
  have hm : Measurable (fun ω : Sample I => ω j) := measurable_pi_apply j
  have hn : randomRealName j = measurableBinaryName (fun ω : Sample I => ω j) hm := rfl
  rw [hn,namedBinarySection_mem_measuredPoint,← ofSet_inter]
  have hFibre : A ∩ (fun ω : Sample I => (ω,ω j)) ⁻¹' E.val =
      (fun ω : Sample I => (S.restrict ω,ω j)) ⁻¹' F := by
    ext ω
    exact (Set.ext_iff.mp hEq (ω,ω j)).symm
  exact (ofSet_congr hFibre _ _).trans (randomRealFresh_null_event_eq_bot S j hj hF hNullF)

/-- The bad event that occurs infinitely often along a sequence of named
experiments. Its ordinary reading is a countable intersection of tails. -/
def binaryLimsupSection {I : Type} (E : ℕ → SectionData I) : SectionData I :=
  ⟨⋂ k : ℕ, ⋃ n : {n : ℕ // k ≤ n}, (E n).val,
    MeasurableSet.iInter (fun _ => MeasurableSet.iUnion (fun n => (E n).property))⟩

theorem binaryLimsupSection_fibre {I : Type} (E : ℕ → SectionData I) (ω : Sample I) :
    Prod.mk ω ⁻¹' (binaryLimsupSection E).val =
      Filter.limsup (fun n => Prod.mk ω ⁻¹' (E n).val) atTop := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  ext u
  simp only [binaryLimsupSection,mem_preimage,iInf_eq_iInter,iSup_eq_iUnion,mem_iInter,mem_iUnion]
  exact forall_congr' (fun _ => Subtype.exists)

/-- Summable conditional bad probabilities force the actual Boolean
exceptional section to have zero probability on the given condition. -/
theorem namedBinaryLimsupSection_probability_zero {I : Type} (E : ℕ → SectionData I)
    (A : Set (Sample I)) (hA : MeasurableSet A)
    (hSum : ∀ᵐ ω ∂randomRealProductMeasure I, ω ∈ A →
      (∑' n, fairBinaryRealMeasure (Prod.mk ω ⁻¹' (E n).val)) ≠ ∞) :
    let F := binaryLimsupSection E
    (ofSet A hA : B I) ≤ namedBinarySectionProbability F.val F.property =ᴮ
      measurableRationalCutName (fun _ : Sample I => (0:ℝ)) measurable_const := by
  dsimp only
  unfold namedBinarySectionProbability
  apply measuredCut_eq_of_ae_on
  filter_upwards [hSum] with ω hω hmem
  change fairBinaryRealMeasure.real (Prod.mk ω ⁻¹' (binaryLimsupSection E).val) = 0
  rw [binaryLimsupSection_fibre,measureReal_def,measure_limsup_atTop_eq_zero (hω hmem),ENNReal.toReal_zero]

/-- The named independent parameter avoids infinitely many bad events
under the given condition whenever the bad probabilities are summable. -/
theorem namedBinaryLimsupSection_fresh {I : Type} (E : ℕ → SectionData I)
    (A : Set (Sample I)) (hA : MeasurableSet A)
    (hSum : ∀ᵐ ω ∂randomRealProductMeasure I, ω ∈ A →
      (∑' n, fairBinaryRealMeasure (Prod.mk ω ⁻¹' (E n).val)) ≠ ∞) :
    let F := binaryLimsupSection E
    ∃ S : Set I, S.Countable ∧ ∀ j ∉ S,
      (ofSet A hA : B I) ⊓ (randomRealName j ∈ᴮ namedBinarySection F.val F.property) = ⊥ := by
  apply namedBinarySection_fresh_null_on
  filter_upwards [hSum] with ω hω hmem
  rw [binaryLimsupSection_fibre]
  exact measure_limsup_atTop_eq_zero (hω hmem)

#print axioms namedBinarySection_fresh_null_on
#print axioms namedBinaryLimsupSection_probability_zero
#print axioms namedBinaryLimsupSection_fresh

end A4Probability
