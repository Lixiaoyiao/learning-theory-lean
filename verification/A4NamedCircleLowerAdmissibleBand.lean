import A4NamedCircleLowerMarkerRisk
import A4DedekindReadings

/-! The completed training sublevel supplied by actual admissibility
contains all nonexceptional marker failures. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle
open LeanPapers.DirectSums.Risk.MeasurableEventGerm A4RationalCovers A4SectionRisk
open MeasureTheory Set Filter Lattice
open scoped bSet Flypitch

noncomputable section

namespace A4MarkedCircle

private abbrev Sample (I : Type) := I → ℕ → Bool
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I
private abbrev markerName (I : Type) : Name I :=
  tagged 1 (namedCircleParam (fun _ : Sample I => 0) measurable_const)

/-- The exact named test success probability is strictly below the checked cut. -/
def markedCircleSectionBelow {I : Type} (T : Name I) (n : ℕ) (rule t s : Name I) (q : ℚ) : B I :=
  let d := markedCircleRiskNames T n
  (s ∈ᴮ d.training) ⊓ ⨆ p : Name I, (p ∈ᴮ d.reals) ⊓
    (sectionProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s d.testing d.testMeasure p ⊓
      (bSet.pair p (rationalNameTag q) ∈ᴮ d.realRatLess))

/-- Admissibility gives an actual completed training sublevel whose
membership agrees with the checked rational comparison on every named training tuple. -/
theorem markedCircleAdmissible_sublevel {I : Type} (T : Name I) (n : ℕ) (rule t : Name I) (q : ℚ) {Γ : B I}
    (hRule : Γ ≤ (markedCircleRiskNames T n).admissible rule)
    (ht : Γ ≤ t ∈ᴮ (markedCircleRiskNames T n).targets) :
    ∃ U : Name I, (Γ ≤ U ∈ᴮ (markedCircleRiskNames T n).trainComplete) ∧
      ∀ s : Name I, Γ ⊓ (s ∈ᴮ U) = Γ ⊓ markedCircleSectionBelow T n rule t s q := by
  let d := markedCircleRiskNames T n
  let P (s : Name I) := markedCircleSectionBelow T n rule t s q
  let good (U : Name I) := (U ∈ᴮ d.trainComplete) ⊓
    ⨅ s : Name I, ((s ∈ᴮ U) ⟹ P s) ⊓ (P s ⟹ (s ∈ᴮ U))
  have hg : Γ ≤ ⨆ U : Name I, good U := by
    have hh := (le_inf ((hRule.trans inf_le_right).trans (iInf_le _ t)) ht).trans bv_imp_elim
    have hQ : Γ ≤ rationalNameTag q ∈ᴮ d.rationals := le_top.trans (bSet.mem_mk' (rationalNameCarrier I) q)
    exact (le_inf ((hh.trans inf_le_right).trans (iInf_le _ (rationalNameTag q))) hQ).trans bv_imp_elim
  have hExt : bSet.B_ext good := bSet.B_ext_inf bSet.B_ext_mem_left (bSet.B_ext_iInf
    (h := fun _ => bSet.B_ext_inf
      (bSet.B_ext_imp (h₁ := bSet.B_ext_mem_right) (h₂ := bSet.B_ext_const))
      (bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := bSet.B_ext_mem_right))))
  obtain ⟨U,hU⟩ := bSet.exists_convert hg hExt
  refine ⟨U,hU.trans inf_le_left,fun s => ?_⟩
  have hs := (hU.trans inf_le_right).trans (iInf_le _ s)
  exact le_antisymm
    (le_inf inf_le_left ((le_inf (inf_le_left.trans (hs.trans inf_le_left)) inf_le_right).trans bv_imp_elim))
    (le_inf inf_le_left ((le_inf (inf_le_left.trans (hs.trans inf_le_right)) inf_le_right).trans bv_imp_elim))

/-- The section-admissibility clause supplies a single completed null
exception and all test probability lookups off that exception. -/
theorem markedCircleAdmissible_probability_off_exception {I : Type} (T : Name I) (n : ℕ) (rule t : Name I)
    {Γ : B I} (hRule : Γ ≤ (markedCircleRiskNames T n).admissible rule)
    (ht : Γ ≤ t ∈ᴮ (markedCircleRiskNames T n).targets) :
    let d := markedCircleRiskNames T n
    ∃ N : Name I, (Γ ≤ N ∈ᴮ d.trainNull) ∧ ∀ s : Name I,
      Γ ⊓ (s ∈ᴮ d.training) ⊓ (s ∈ᴮ N)ᶜ ≤ ⨆ p : Name I, (p ∈ᴮ d.reals) ⊓
        sectionProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s d.testing d.testMeasure p := by
  let d := markedCircleRiskNames T n
  let E (s : Name I) := actualSuccessSection rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s d.testing
  let C (s : Name I) := ⨆ event : Name I, (event ∈ᴮ d.testComplete) ⊓ (event =ᴮ E s)
  let good (N : Name I) := (N ∈ᴮ d.trainNull) ⊓ ⨅ s : Name I,
    (s ∈ᴮ d.training) ⟹ ((s ∈ᴮ N)ᶜ ⟹ C s)
  have hBoth := (le_inf ((hRule.trans inf_le_right).trans (iInf_le _ t)) ht).trans bv_imp_elim
  have hC : Γ ≤ ⨆ N : Name I, good N := by
    have h := hBoth.trans inf_le_left
    simp only [sectionAdmissibilityValue,successSectionValue_eq_actual] at h
    exact h
  have hExt : bSet.B_ext good := bSet.B_ext_inf bSet.B_ext_mem_left (bSet.B_ext_iInf
    (h := fun _ => bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ :=
      bSet.B_ext_imp (h₁ := bSet.B_ext_neg (h := bSet.B_ext_mem_right)) (h₂ := bSet.B_ext_const))))
  obtain ⟨N,hN⟩ := bSet.exists_convert hC hExt
  refine ⟨N,hN.trans inf_le_left,fun s => ?_⟩
  let Δ := (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ N)ᶜ
  have hs := (hN.trans inf_le_right).trans (iInf_le _ s)
  have hComplete : Δ ≤ E s ∈ᴮ d.testComplete := by
    refine ((le_inf ((le_inf (inf_le_left.trans hs) inf_le_right).trans bv_imp_elim |>.trans' inf_le_left)
      (inf_le_right : Δ ≤ (s ∈ᴮ N)ᶜ)).trans bv_imp_elim).trans ?_
    exact iSup_le fun _ => bSet.mem_congr inf_le_right bSet.bv_refl inf_le_left
  have hTot := (markedCircleCompletedProbabilityGraph_is_function I).trans (inf_le_left.trans inf_le_right)
  simp only [sectionProbabilityValue_actualLookup]
  exact (le_inf (le_top.trans (hTot.trans (iInf_le _ (E s)))) hComplete).trans bv_imp_elim

private theorem namedCutBelowSevenEighths_of_cap {I : Type} (p : Name I) {Γ : B I}
    (hp : Γ ≤ p ∈ᴮ dedekindCutSpace I)
    (hCap : Γ ≤ p ⊆ᴮ measurableRationalCutName (fun _ : Sample I => (3/4 : ℝ)) measurable_const) :
    Γ ≤ bSet.pair p (rationalNameTag (7/8)) ∈ᴮ realRatLessGraph I := by
  obtain ⟨f,hf,hReading⟩ := exists_dedekindSpaceReading hp
  have h := bSet.bv_rw'' hReading hCap bSet.B_ext_subset_left
  rw [measurableRationalCutName_subset_eq] at h
  have hLt : Γ ≤ (ofSet {ω | f ω < (↑(7/8 : ℚ) : ℝ)} (measurableSet_lt hf measurable_const) : B I) :=
    h.trans ((ofSet_le_iff _ _).mpr (Eventually.of_forall fun ω hω => lt_of_le_of_lt hω (by norm_num)))
  rw [← realRatLessGraph_mem (7/8) f hf] at hLt
  exact bSet.bv_rw'' (bSet.bv_symm hReading) hLt bSet.B_ext_pair_mem_left

/-- A marker error off the null exception is in the admissible completed
training band of test success strictly below seven eighths. -/
theorem markedCircleAdmissible_marker_failure_in_sublevel {I : Type}
    (T : Name I) (n : ℕ) (rule t : Name I) {Γ : B I}
    (hRule : Γ ≤ (markedCircleRiskNames T n).admissible rule)
    (ht : Γ ≤ t ∈ᴮ (markedCircleRiskNames T n).targets) :
    let d := markedCircleRiskNames T n
    ∃ N U : Name I, (Γ ≤ N ∈ᴮ d.trainNull) ∧ (Γ ≤ U ∈ᴮ d.trainComplete) ∧
      (∀ s : Name I, Γ ⊓ (s ∈ᴮ U) = Γ ⊓ markedCircleSectionBelow T n rule t s (7/8)) ∧
      (∀ s : Name I, Γ ⊓ (s ∈ᴮ d.training) ⊓ (s ∈ᴮ N)ᶜ ⊓
        (successAtValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s (markerName I))ᶜ ≤ s ∈ᴮ U) := by
  let d := markedCircleRiskNames T n
  obtain ⟨U,hU,hSublevel⟩ := markedCircleAdmissible_sublevel T n rule t (7/8) hRule ht
  obtain ⟨N,hN,hExist⟩ := markedCircleAdmissible_probability_off_exception T n rule t hRule ht
  refine ⟨N,U,hN,hU,hSublevel,fun s => ?_⟩
  let Δ := Γ ⊓ (s ∈ᴮ d.training) ⊓ (s ∈ᴮ N)ᶜ ⊓
    (successAtValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s (markerName I))ᶜ
  let good (p : Name I) := (p ∈ᴮ d.reals) ⊓
    sectionProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s d.testing d.testMeasure p
  have hGood : Δ ≤ ⨆ p : Name I, good p := inf_le_left.trans (hExist s)
  have hExt : bSet.B_ext good := by
    unfold good
    simp only [sectionProbabilityValue_actualLookup]
    exact bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_right
  obtain ⟨p,hp⟩ := bSet.exists_convert hGood hExt
  have hCap := markedCircleSectionProbability_marker_cap T n rule t s p (hp.trans inf_le_right)
    (inf_le_right : Δ ≤ _)
  have hLess := namedCutBelowSevenEighths_of_cap p (hp.trans inf_le_left) hCap
  have hHere : Δ ≤ markedCircleSectionBelow T n rule t s (7/8) :=
    le_inf (inf_le_left.trans (inf_le_left.trans inf_le_right))
      (le_iSup_of_le p (le_inf (hp.trans inf_le_left) (le_inf (hp.trans inf_le_right) hLess)))
  exact ((le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left)) hHere).trans_eq (hSublevel s).symm).trans inf_le_right

#print axioms markedCircleAdmissible_sublevel
#print axioms markedCircleAdmissible_probability_off_exception
#print axioms markedCircleAdmissible_marker_failure_in_sublevel

end A4MarkedCircle
