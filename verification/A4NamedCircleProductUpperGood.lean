import A4NamedCircleUpperRisk
import A4NamedCircleTargetPartition
import A4NamedCirclePrefixGoodProbability
import A4NamedCircleBadEventBound

/-! The fixed-prefix success condition applies to arbitrary named training
samples, including tuples containing only translated targets. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle
open A4RationalCovers A4SectionRisk A4Probability
open MeasureTheory Lattice
open scoped bSet Flypitch Cardinal Classical

noncomputable section

namespace A4MarkedCircle

private abbrev I := (PSet.card_ex (Cardinal.aleph 2)).Type
private abbrev B := RandomRealProbabilityAlgebra I
private abbrev Name := RandomRationalName I
private abbrev Index := smallLebesgueCutFamily.type

set_option maxHeartbeats 2600000 in
/-- For a fixed-kind and fixed-constant-rank branch, every named training
sample outside the actual bad event and null exception has success one. -/
theorem markedCirclePrefixLearner_goodScore_on_target_partition {Γ : B} (r n : ℕ)
    (kind : Fin r → Bool) (target : Fin r → Name) (idx : Fin r → Index) (largest : Fin r) (t : Name)
    (hEq : Γ ≤ t =ᴮ circleTupleName r (fun i => circleTargetName (kind i) (target i)))
    (hPoint : ∀ i, Γ ≤ target i ∈ᴮ circleParamSpace I)
    (hIndex : ∀ i, kind i = true → Γ ≤ target i =ᴮ smallLebesgueCutFamily.func (idx i))
    (hMax : ∀ i, kind i = true → smallLebesgueCutRank (idx i) ≤ smallLebesgueCutRank (idx largest))
    (hCase : kind largest = true ∨ ∀ i, kind i = false) :
    let d := markedCircleProductRiskNames smallLebesgueCutFamily r (n+1)
    let rule := markedCirclePrefixLearnerGraph smallLebesgueCutPrefixRelation r (n+1)
    let bad := markedCircleBadTrainingEvent I n largest
    let excluded := namedFamilyUnion (prefixTrainException (n := n) (idx largest) target)
    ∀ s : Name, ((Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ bad)ᶜ) ⊓ (s ∈ᴮ excluded)ᶜ ≤
      sectionProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s d.testing d.testMeasure
        (scalarRiskCut I 1) := by
  let T := smallLebesgueCutFamily
  let O := smallLebesgueCutPrefixRelation
  let d := markedCircleProductRiskNames T r (n+1)
  let rule := markedCirclePrefixLearnerGraph O r (n+1)
  let trow := fun i => circleTargetName (kind i) (target i)
  let t₀ := circleTupleName r trow
  let bad := markedCircleBadTrainingEvent I n largest
  let excluded := namedFamilyUnion (prefixTrainException (n := n) (idx largest) target)
  let basic := namedFamilyUnion (basicTrainException (I := I) (r := r) (n := n))
  have hTB (i : Fin r) : Γ ≤ trow i ∈ᴮ markedCircleTargetCarrier T := by
    change Γ ≤ circleTargetName (kind i) (target i) ∈ᴮ markedCircleTargetCarrier T
    cases hi : kind i with
    | true =>
      exact constantTarget_mem _ _ (bSet.mem_congr (bSet.bv_symm (hIndex i hi)) bSet.bv_refl
        (le_top.trans (bSet.mem_mk' smallLebesgueCutFamily (idx i))))
    | false => exact translationTarget_mem _ _ (hPoint i)
  have hT₀ : Γ ≤ t₀ ∈ᴮ d.targets := circleTupleName_mem _ _ _ hTB
  dsimp only
  intro s
  let Δ := ((Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ bad)ᶜ) ⊓ (s ∈ᴮ excluded)ᶜ
  have hΓ : Δ ≤ Γ := inf_le_left.trans (inf_le_left.trans inf_le_left)
  have hS : Δ ≤ s ∈ᴮ d.training := inf_le_left.trans (inf_le_left.trans inf_le_right)
  have hGood : Δ ≤ sectionProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t₀ s
      d.testing d.testMeasure (scalarRiskCut I 1) := by
    refine prefixSuccessSection_probability_one T O r (n+1) t₀ s (fun x => ?_)
    let Ξ := Δ ⊓ (x ∈ᴮ d.testing)
    have hD : Ξ ≤ Δ := inf_le_left
    have hG : Ξ ≤ Γ := hD.trans hΓ
    have hX : Ξ ≤ x ∈ᴮ d.testing := inf_le_right
    let key := bSet.pair t₀ (bSet.pair s x)
    have hKey : Ξ ≤ key ∈ᴮ bSet.prod d.targets (bSet.prod d.training d.testing) :=
      bSet.prod_mem (hG.trans hT₀) (bSet.prod_mem (hD.trans hS) hX)
    have hGet (Y graph : Name)
        (hGraph : (⊤ : B) ≤ bSet.is_function (bSet.prod d.targets (bSet.prod d.training d.testing)) Y graph) :
        ∃ a : Name, (Ξ ≤ a ∈ᴮ Y) ∧ (Ξ ≤ bSet.pair key a ∈ᴮ graph) := by
      have hf : Ξ ≤ ⨆ a : Name, (a ∈ᴮ Y) ⊓ (bSet.pair key a ∈ᴮ graph) :=
        (le_inf (le_top.trans ((hGraph.trans (inf_le_left.trans inf_le_right)).trans (iInf_le _ key))) hKey).trans bv_imp_elim
      obtain ⟨a,ha⟩ := bSet.exists_convert hf (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_right)
      exact ⟨a,ha.trans inf_le_left,ha.trans inf_le_right⟩
    obtain ⟨a,ha,haGraph⟩ := hGet d.obsCarrier d.obsGraph
      (markedCircleProductRiskNames_observations T r (n+1) smallLebesgueCutFamily_subset_circleParamSpace)
    obtain ⟨y,hy,hyGraph⟩ := hGet d.labelCarrier d.labelGraph
      (markedCircleProductRiskNames_labels T r (n+1) smallLebesgueCutFamily_subset_circleParamSpace)
    obtain ⟨ss,hSS,hsRow⟩ := circleTupleName_exists (markedCircleIIDCarrier I (n+1)) r s (hD.trans hS)
    obtain ⟨aa,hAA,haRow⟩ := circleTupleName_exists (circleTupleCarrier (markedCircleLabelCarrier I) (n+1)) r a ha
    obtain ⟨xx,hXX,hxRow⟩ := circleTupleName_exists (markedCircleInputCarrier I) r x hX
    obtain ⟨yy,hYY,hyRow⟩ := circleTupleName_exists (markedCircleLabelCarrier I) r y hy
    choose D hInEq hOutEq _ using fun i : Fin r => exists_namedCircleRecords (n+1) (ss i) (aa i) (hsRow i) (haRow i)
    let sD (i : Fin r) := circleTupleName (n+1) (fun j => (D i j).inputName)
    let aD (i : Fin r) := circleTupleName (n+1) (fun j => (D i j).outputName)
    let train := circleTupleName r sD
    have hTrain : Ξ ≤ s =ᴮ train :=
      bSet.bv_trans hSS (circleTupleName_congr r _ _ hInEq)
    have hRecLabel : Ξ ≤ a =ᴮ circleTupleName r aD :=
      bSet.bv_trans hAA (circleTupleName_congr r _ _ hOutEq)
    have hInput (i : Fin r) : ∀ j, Ξ ≤ (D i j).inputName ∈ᴮ markedCircleInputCarrier I :=
      circleTupleName_component_mem _ _ _ (bSet.mem_congr (hInEq i) bSet.bv_refl (hsRow i))
    have hObs (i : Fin r) : ∀ j, Ξ ≤ (D i j).outputName ∈ᴮ markedCircleLabelCarrier I :=
      circleTupleName_component_mem _ _ _ (bSet.mem_congr (hOutEq i) bSet.bv_refl (haRow i))
    let key' := bSet.pair t₀ (bSet.pair train (circleTupleName r xx))
    have hKeyEq : Ξ ≤ key =ᴮ key' := bSet.pair_congr bSet.bv_refl (bSet.pair_congr hTrain hXX)
    have hObs' : Ξ ≤ bSet.pair key' (circleTupleName r aD) ∈ᴮ d.obsGraph :=
      bSet.mem_congr (bSet.pair_congr hKeyEq hRecLabel) bSet.bv_refl haGraph
    have hLabel' : Ξ ≤ bSet.pair key' (circleTupleName r yy) ∈ᴮ d.labelGraph :=
      bSet.mem_congr (bSet.pair_congr hKeyEq hYY) bSet.bv_refl hyGraph
    have hBad : Ξ ≤ (train ∈ᴮ bad)ᶜ :=
      (le_inf hTrain (hD.trans (inf_le_left.trans inf_le_right))).trans (bSet.B_ext_neg (h := bSet.B_ext_mem_left) s train)
    have hExcluded : Ξ ≤ (train ∈ᴮ excluded)ᶜ :=
      (le_inf hTrain (hD.trans inf_le_right)).trans (bSet.B_ext_neg (h := bSet.B_ext_mem_left) s train)
    have hFitPoint (i : Fin r) := hG.trans (hPoint i)
    have hSuccess : Ξ ≤ successAtValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t₀ train (circleTupleName r xx) := by
      rcases hCase with hLargest | hNone
      · exact markedCirclePrefixLearnerGraph_success_outsideBad r n D kind target xx yy idx largest hLargest
          (fun i hi => hG.trans (hIndex i hi)) hMax hFitPoint hInput hObs hxRow hyRow hObs' hLabel' hBad hExcluded
      · have ht (i : Fin r) := hG.trans (hTB i)
        have hFit := namedProductRecordsFit_of_observation T r (n+1) D kind target xx
          ht hFitPoint hInput hObs hxRow hObs'
        have hIncl : (train ∈ᴮ basic) ≤ (train ∈ᴮ excluded) :=
          bSet.mem_of_mem_subset (le_top.trans (basicTrainException_union_subset_prefixTrainException_union (n := n) (idx largest) target)) le_rfl
        let zero := namedCircleParam (fun _ : I → ℕ → Bool => (0 : G)) measurable_const
        obtain ⟨hAvail,_⟩ := namedRecords_available_and_selected_recognized D kind target zero largest hInput hFit
          hBad (hExcluded.trans (compl_le_compl hIncl))
        refine markedCirclePrefixLearnerGraph_success T O r (n+1) D kind target xx yy
          ht hFitPoint hInput hObs hxRow hyRow hObs' hLabel' hAvail ?_ ?_
        · intro i hi
          exact Bool.false_ne_true ((hNone i).symm.trans hi) |>.elim
        · intro i _
          have hEmpty : truePrefixHit O kind target (prefixSignals D i).outputPoint = (⊥ : B) := by
            simp [truePrefixHit,hNone]
          rw [hEmpty,compl_bot]
          exact le_top
    have hSuccessX : Ξ ≤ successAtValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t₀ train x :=
      (le_inf (bSet.bv_symm hXX) hSuccess).trans (successAtValue_ext_test rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t₀ train _ _)
    let E (z : Name) := actualSuccessSection rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t₀ z d.testing
    have hMem : Ξ ≤ x ∈ᴮ E train := by
      unfold E
      rw [actualSuccessSection_mem]
      exact le_inf hX hSuccessX
    have hMem' : Ξ ≤ x ∈ᴮ E s := bSet.mem_congr bSet.bv_refl
      (actualSuccessSection_congr_training rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t₀ d.testing (bSet.bv_symm hTrain)) hMem
    unfold E at hMem'
    rw [actualSuccessSection_mem] at hMem'
    exact hMem'.trans inf_le_right
  rw [sectionProbabilityValue_actualLookup] at hGood ⊢
  have hSect := actualSuccessSection_congr_target rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier s d.testing
    (bSet.bv_symm (hΓ.trans hEq))
  exact bSet.mem_congr (bSet.pair_congr hSect bSet.bv_refl) bSet.bv_refl hGood

#print axioms markedCirclePrefixLearner_goodScore_on_target_partition

end A4MarkedCircle
