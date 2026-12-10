import A4NamedCirclePrefixJointProbability
import A4CutComparison

/-! Completed training sublevels of the actual shared-prefix learner. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle A4RationalCovers
open LeanPapers.DirectSums.Risk.MeasurableEventGerm A4SectionRisk
open MeasureTheory Set Lattice
open scoped bSet Flypitch Cardinal Classical

noncomputable section

namespace A4MarkedCircle

set_option maxHeartbeats 850000

private abbrev I := (PSet.card_ex (Cardinal.aleph 2)).Type
private abbrev B := RandomRealProbabilityAlgebra I
private abbrev Name := RandomRationalName I
private abbrev Sample := I → ℕ → Bool
private abbrev Training (r n : ℕ) := Fin r → Fin n → Input

private def sublevelValue (d : ModelRiskCutNames B) (rule t s q : Name) : B :=
  (s ∈ᴮ d.training) ⊓ ⨆ p : Name, (p ∈ᴮ d.reals) ⊓
    (sectionProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s d.testing d.testMeasure p ⊓
      (bSet.pair p q ∈ᴮ d.realRatLess))

private theorem sublevelValue_ext_training (d : ModelRiskCutNames B) (rule t q : Name) :
    bSet.B_ext (fun s => sublevelValue d rule t s q) := by
  unfold sublevelValue
  simp only [sectionProbabilityValue_actualLookup]
  exact bSet.B_ext_inf bSet.B_ext_mem_left (bSet.B_ext_iSup (h := fun _ =>
    bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_inf
      (bSet.B_ext_term _ _ bSet.B_ext_pair_mem_left
        (actualSuccessSection_congr_training rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t d.testing))
      bSet.B_ext_const)))

private theorem sublevelValue_ext_threshold (d : ModelRiskCutNames B) (rule t s : Name) :
    bSet.B_ext (sublevelValue d rule t s) := by
  unfold sublevelValue
  refine bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_iSup (h := fun p =>
    bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_inf bSet.B_ext_const ?_)))
  intro a b
  exact bSet.mem_congr (bSet.pair_congr bSet.bv_refl inf_le_left) bSet.bv_refl inf_le_right

private theorem sublevelValue_compare (T : Name) (r n : ℕ) (rule t s p : Name) (q : ℚ) {Γ : B}
    (hS : Γ ≤ s ∈ᴮ (markedCircleProductRiskNames T r n).training)
    (hReal : Γ ≤ p ∈ᴮ dedekindCutSpace I)
    (h : let d := markedCircleProductRiskNames T r n
      Γ ≤ sectionProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s d.testing d.testMeasure p) :
    Γ ⊓ sublevelValue (markedCircleProductRiskNames T r n) rule t s (rationalNameTag q) =
      Γ ⊓ (bSet.pair p (rationalNameTag q) ∈ᴮ realRatLessGraph I) := by
  let d := markedCircleProductRiskNames T r n
  let cut (u : Name) := bSet.pair u (rationalNameTag q) ∈ᴮ realRatLessGraph I
  let prob (u : Name) := sectionProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s d.testing d.testMeasure u
  let F (u : Name) := (u ∈ᴮ d.reals) ⊓ (prob u ⊓ cut u)
  change Γ ⊓ ((s ∈ᴮ d.training) ⊓ ⨆ u : Name, F u) = Γ ⊓ cut p
  apply le_antisymm
  · apply le_inf inf_le_left
    rw [← inf_assoc,inf_iSup_eq']
    apply iSup_le
    intro u
    let Δ := (Γ ⊓ (s ∈ᴮ d.training)) ⊓ F u
    have hGraph (v : Name) : prob v = (bSet.pair (actualSuccessSection rule d.obsGraph d.labelGraph d.obsCarrier
        d.labelCarrier t s d.testing) v ∈ᴮ markedCircleIIDProbabilityGraph I r) := sectionProbabilityValue_actualLookup ..
    have hEq : Δ ≤ u =ᴮ p :=
      bSet.eq_of_is_func_of_eq (le_top.trans ((markedCircleIIDProbabilityGraph_is_function I r).trans
        (inf_le_left.trans inf_le_left))) bSet.bv_refl
        ((inf_le_right.trans (inf_le_right.trans inf_le_left)).trans_eq (hGraph u))
        ((inf_le_left.trans (inf_le_left.trans h)).trans_eq (hGraph p))
    exact bSet.mem_congr (bSet.pair_congr hEq bSet.bv_refl) bSet.bv_refl (inf_le_right.trans (inf_le_right.trans inf_le_right))
  · exact le_inf inf_le_left (le_inf (inf_le_left.trans hS) (le_iSup_of_le p
      (le_inf (inf_le_left.trans hReal) (le_inf (inf_le_left.trans h) inf_le_right))))

/-- Every checked sublevel of the actual prefix learner is measurable in
the original rectangular training law. -/
theorem prefixProbability_sublevels {Γ : B} {r n : ℕ} (T : Name)
    (kind : Fin r → Bool) (p : Fin r → Sample → G) (hp : ∀ i, Measurable (p i))
    (hT : (⊤ : B) ≤ T ⊆ᴮ circleParamSpace I)
    (ht : ∀ i, Γ ≤ circleTargetName (kind i) (namedCircleParam (p i) (hp i)) ∈ᴮ markedCircleTargetCarrier T) :
    let t := circleTupleName r (fun i => circleTargetName (kind i) (namedCircleParam (p i) (hp i)))
    let d := markedCircleProductRiskNames T r n
    Γ ≤ probabilityAdmissibilityValue (markedCirclePrefixLearnerGraph smallLebesgueCutPrefixRelation r n)
      d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t d.training d.testing d.trainComplete d.testMeasure
      d.rationals d.reals d.realRatLess := by
  let t := circleTupleName r (fun i => circleTargetName (kind i) (namedCircleParam (p i) (hp i)))
  let d := markedCircleProductRiskNames T r n
  let rule := markedCirclePrefixLearnerGraph smallLebesgueCutPrefixRelation r n
  obtain ⟨score,hScore,hRead⟩ := prefixProbability_joint_measured T kind p hp hT ht (n := n)
  let U (q : ℚ) := bSet.subset.mk (u := d.training)
    (fun i => sublevelValue d rule t (d.training.func i) (rationalNameTag q))
  have hU (q : ℚ) (s : Name) : (s ∈ᴮ U q) = sublevelValue d rule t s (rationalNameTag q) := by
    unfold U
    rw [A4Borel.comprehension_mem_value _ _ (sublevelValue_ext_training d rule t (rationalNameTag q))]
    exact inf_eq_right.mpr inf_le_left
  have hComplete (q : ℚ) : Γ ≤ U q ∈ᴮ d.trainComplete := by
    let E : Set (Sample × Training r n) := {z | score z < (q : ℝ)}
    have hE : MeasurableSet E := measurableSet_lt hScore measurable_const
    have hGraph := binaryPushforwardProbabilityGraph_of_native_section (Γ := Γ)
      (markedCircleProductTrainCarrier I r n) (markedCircleProductTrainDecodeGraph I r n) (U q)
      (markedCircleProductTrainLaw r n) (fairMarkedCircleProductTrain r n) (fairMarkedCircleProductTrain_measurePreserving r n)
      E hE (le_top.trans bSet.subset.mk_subset) (fun f hf => by
        let F : BinaryReading I := ⟨f,hf⟩
        let x := fairMarkedCircleProductTrain r n ∘ f
        let hx := (fairMarkedCircleProductTrain_measurePreserving r n).measurable.comp hf
        let c (ω : Sample) := score (ω,x ω)
        let hc := hScore.comp (measurable_id.prodMk hx)
        let pv := measurableRationalCutName c hc
        rw [show (measurableBinaryName f hf ∈ᴮ binaryDecoderPreimage (markedCircleProductTrainDecodeGraph I r n) (U q)) =
          (namedMarkedCircleProductTrainReading r n F ∈ᴮ U q) from markedCircleProductTrainPreimage_mem_reading r n (U q) F,
          hU]
        have hS : Γ ≤ physicalTrainingName x hx ∈ᴮ d.training := le_top.trans (namedMarkedCircleProductTrainReading_mem r n F)
        have hReal : Γ ≤ pv ∈ᴮ dedekindCutSpace I := by
          rw [dedekindCutSpace_mem,measurableRationalCut_isDedekind]; exact le_top
        exact (sublevelValue_compare T r n rule t (physicalTrainingName x hx) pv q hS hReal (hRead x hx)).trans
          (congrArg (Γ ⊓ ·) (realRatLessGraph_mem q c hc)))
    rw [binaryPushforwardCompletedProbabilityGraph_pair] at hGraph
    exact bSet.mem_left_of_prod_mem (hGraph.trans inf_le_left)
  dsimp only
  unfold probabilityAdmissibilityValue
  apply le_iInf
  intro q'
  have hQ : (q' ∈ᴮ d.rationals) = ⨆ q : ℚ, (q' =ᴮ rationalNameTag q) := by
    rw [bSet.mem_unfold]
    exact iSup_congr (fun _ => top_inf_eq _)
  rw [← deduction,hQ,inf_iSup_eq']
  apply iSup_le
  intro q
  let Δ := Γ ⊓ (q' =ᴮ rationalNameTag q)
  apply le_iSup_of_le (U q)
  refine le_inf (inf_le_left.trans (hComplete q)) (le_iInf fun s => ?_)
  have hg := GuardAgreement.of_ext (show Δ ≤ q' =ᴮ rationalNameTag q from inf_le_right)
    (sublevelValue_ext_threshold d rule t s)
  have hm : Δ ⊓ (s ∈ᴮ U q) = Δ ⊓ sublevelValue d rule t s q' := (congrArg (Δ ⊓ ·) (hU q s)).trans hg.symm
  exact le_inf (deduction.mp (hm.le.trans inf_le_right)) (deduction.mp (hm.ge.trans inf_le_right))

#print axioms prefixProbability_sublevels

end A4MarkedCircle
