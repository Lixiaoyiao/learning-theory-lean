import A4NamedCirclePrefixLearnerGood
import A4NamedCirclePrefixTestProbability

/-! A good training rectangle has test success probability exactly one in
the actual product graph. -/

open LeanPapers.DirectSums.Risk A4RationalCovers A4SectionRisk MeasureTheory Lattice
open scoped bSet Flypitch Cardinal

noncomputable section

namespace A4MarkedCircle

set_option maxHeartbeats 1600000

private abbrev I := (PSet.card_ex (Cardinal.aleph 2)).Type
private abbrev B := RandomRealProbabilityAlgebra I
private abbrev Name := RandomRationalName I

theorem markedCirclePrefixLearner_successProbability_one_outsideBad {Γ : B} (r n : ℕ)
    (D : Fin r → NamedCircleRecords I (n+1)) (kind : Fin r → Bool) (target x₀ : Fin r → Name)
    (idx : Fin r → smallLebesgueCutFamily.type) (largest : Fin r) (hLargest : kind largest = true)
    (hIndex : ∀ i, kind i = true → Γ ≤ target i =ᴮ smallLebesgueCutFamily.func (idx i))
    (hMax : ∀ i, kind i = true → smallLebesgueCutRank (idx i) ≤ smallLebesgueCutRank (idx largest))
    (hTargetPoint : ∀ i, Γ ≤ target i ∈ᴮ circleParamSpace I)
    (hInput : ∀ i j, Γ ≤ (D i j).inputName ∈ᴮ markedCircleInputCarrier I)
    (hObs : ∀ i j, Γ ≤ (D i j).outputName ∈ᴮ markedCircleLabelCarrier I)
    (hTest₀ : ∀ i, Γ ≤ x₀ i ∈ᴮ markedCircleInputCarrier I)
    (hObserve : Γ ≤ bSet.pair (bSet.pair (circleTupleName r (fun i => circleTargetName (kind i) (target i)))
      (bSet.pair (circleTupleName r (fun i => circleTupleName (n+1) (fun j => (D i j).inputName))) (circleTupleName r x₀)))
      (circleTupleName r (fun i => circleTupleName (n+1) (fun j => (D i j).outputName))) ∈ᴮ
        markedCircleProductObservationGraph smallLebesgueCutFamily r (n+1)) :
    let z := circleTupleName r (fun i => circleTupleName (n+1) (fun j => (D i j).inputName))
    let t := circleTupleName r (fun i => circleTargetName (kind i) (target i))
    let d := markedCircleProductRiskNames smallLebesgueCutFamily r (n+1)
    Γ ≤ (z ∈ᴮ markedCircleBadTrainingEvent I n largest)ᶜ →
    Γ ≤ (z ∈ᴮ namedFamilyUnion (prefixTrainException (n := n) (idx largest) target))ᶜ →
    Γ ≤ sectionProbabilityValue (markedCirclePrefixLearnerGraph smallLebesgueCutPrefixRelation r (n+1))
      d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t z d.testing d.testMeasure
      (measurableRationalCutName (fun _ : I → ℕ → Bool => (1 : ℝ)) measurable_const) := by
  let t := fun i => circleTargetName (kind i) (target i)
  let s := fun i => circleTupleName (n+1) (fun j => (D i j).inputName)
  let a := fun i => circleTupleName (n+1) (fun j => (D i j).outputName)
  let T := smallLebesgueCutFamily
  let d := markedCircleProductRiskNames T r (n+1)
  dsimp only
  intro hBad hSafe
  refine prefixSuccessSection_probability_one (Γ := Γ) T smallLebesgueCutPrefixRelation r (n+1)
    (circleTupleName r t) (circleTupleName r s) ?_
  dsimp only
  intro x
  let Δ := Γ ⊓ (x ∈ᴮ d.testing)
  have hΔ : Δ ≤ Γ := inf_le_left
  obtain ⟨xx,hXX,hRowX⟩ := circleTupleName_exists (markedCircleInputCarrier I) r x (inf_le_right : Δ ≤ x ∈ᴮ d.testing)
  have ht (i : Fin r) : Δ ≤ t i ∈ᴮ markedCircleTargetCarrier T := by
    change Δ ≤ circleTargetName (kind i) (target i) ∈ᴮ markedCircleTargetCarrier T
    cases hi : kind i with
    | true => exact constantTarget_mem _ _ (bSet.mem_congr (bSet.bv_symm (hΔ.trans (hIndex i hi))) bSet.bv_refl
        (le_top.trans (bSet.mem_mk' smallLebesgueCutFamily (idx i))))
    | false => exact translationTarget_mem _ _ (hΔ.trans (hTargetPoint i))
  have hs (i : Fin r) : Δ ≤ s i ∈ᴮ markedCircleIIDCarrier I (n+1) :=
    circleTupleName_mem _ _ _ (fun j => hΔ.trans (hInput i j))
  have ha (i : Fin r) : Δ ≤ a i ∈ᴮ circleTupleCarrier (markedCircleLabelCarrier I) (n+1) :=
    circleTupleName_mem _ _ _ (fun j => hΔ.trans (hObs i j))
  have hO := markedCircleProductObservationGraph_changeTest T r (n+1) t s x₀ xx a ht hs
    (fun i => hΔ.trans (hTest₀ i)) hRowX ha (hΔ.trans hObserve)
  let k := bSet.pair (circleTupleName r t) (bSet.pair (circleTupleName r s) (circleTupleName r xx))
  have hk : Δ ≤ k ∈ᴮ bSet.prod d.targets (bSet.prod d.training d.testing) :=
    bSet.prod_mem (circleTupleName_mem _ _ _ ht) (bSet.prod_mem (circleTupleName_mem _ _ _ hs) (circleTupleName_mem _ _ _ hRowX))
  have hTotal : (⊤ : B) ≤ bSet.is_total (bSet.prod d.targets (bSet.prod d.training d.testing)) d.labelCarrier d.labelGraph :=
    (markedCircleProductRiskNames_labels T r (n+1) smallLebesgueCutFamily_subset_circleParamSpace).trans (inf_le_left.trans inf_le_right)
  have hY : Δ ≤ ⨆ y : Name, (y ∈ᴮ d.labelCarrier) ⊓ (bSet.pair k y ∈ᴮ d.labelGraph) :=
    (le_inf (le_top.trans (hTotal.trans (iInf_le _ k))) hk).trans bv_imp_elim
  obtain ⟨y,hy⟩ := bSet.exists_convert hY (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_right)
  obtain ⟨yy,hYY,hRowY⟩ := circleTupleName_exists (markedCircleLabelCarrier I) r y (hy.trans inf_le_left)
  have hTruth : Δ ≤ bSet.pair k (circleTupleName r yy) ∈ᴮ d.labelGraph :=
    bSet.mem_congr (bSet.pair_congr bSet.bv_refl hYY) bSet.bv_refl (hy.trans inf_le_right)
  have hSuccess := markedCirclePrefixLearnerGraph_success_outsideBad r n D kind target xx yy idx largest hLargest
    (fun i hi => hΔ.trans (hIndex i hi)) hMax (fun i => hΔ.trans (hTargetPoint i)) (fun i j => hΔ.trans (hInput i j))
    (fun i j => hΔ.trans (hObs i j)) hRowX hRowY hO hTruth (hΔ.trans hBad) (hΔ.trans hSafe)
  exact (le_inf (bSet.bv_symm hXX) hSuccess).trans (successAtValue_ext_test
    (markedCirclePrefixLearnerGraph smallLebesgueCutPrefixRelation r (n+1)) d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier
      (circleTupleName r t) (circleTupleName r s) (circleTupleName r xx) x)

#print axioms markedCirclePrefixLearner_successProbability_one_outsideBad

end A4MarkedCircle
