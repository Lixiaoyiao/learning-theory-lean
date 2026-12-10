import A4NamedCirclePrefixPrediction
import A4GeneratedBorel
import A4SectionRiskFormulas

/-! The shared-prefix learner is a total, single-valued internal function
on the paper's actual product observation domain. -/

open LeanPapers.DirectSums.Risk A4RationalCovers A4SectionRisk
open Lattice
open scoped bSet Flypitch

noncomputable section

namespace A4MarkedCircle

set_option maxHeartbeats 1200000

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I
private abbrev PrefixTrain (I : Type) (r n : ℕ) := markedCircleProductTrainCarrier I r n
private abbrev PrefixTest (I : Type) (r : ℕ) := markedCircleIIDCarrier I r
private abbrev PrefixObs (I : Type) (r n : ℕ) := circleTupleCarrier (circleTupleCarrier (markedCircleLabelCarrier I) n) r
private abbrev PrefixLabel (I : Type) (r : ℕ) := circleTupleCarrier (markedCircleLabelCarrier I) r

private def learnerKey {I : Type} (s x a : Name I) : Name I := bSet.pair (bSet.pair s x) a

def markedCirclePrefixInputDomain (I : Type) (r n : ℕ) : Name I :=
  bSet.prod (bSet.prod (PrefixTrain I r n) (PrefixTest I r)) (PrefixObs I r n)

private structure LearnerReading (I : Type) (r n : ℕ) where
  records : Fin r → NamedCircleRecords I n
  testing : Fin r → Name I

private def inputsOf {I : Type} {r n : ℕ} (D : LearnerReading I r n) (i : Fin r) : Name I :=
  circleTupleName n (fun j => (D.records i j).inputName)

private def observationsOf {I : Type} {r n : ℕ} (D : LearnerReading I r n) (i : Fin r) : Name I :=
  circleTupleName n (fun j => (D.records i j).outputName)

private def readingKey {I : Type} {r n : ℕ} (D : LearnerReading I r n) : Name I :=
  learnerKey (circleTupleName r (inputsOf D)) (circleTupleName r D.testing) (circleTupleName r (observationsOf D))

private def readingOutput {I : Type} {r n : ℕ} (orderRel : Name I) (D : LearnerReading I r n) : Name I :=
  circleTupleName r (fun i => prefixPredictionName orderRel D.records i (D.testing i))

private def readingCondition {I : Type} {r n : ℕ} (D : LearnerReading I r n) : B I :=
  ⨅ i : Fin r, (D.testing i ∈ᴮ markedCircleInputCarrier I) ⊓ ⨅ j : Fin n,
    ((D.records i j).inputPoint ∈ᴮ circleParamSpace I) ⊓ ((D.records i j).outputPoint ∈ᴮ circleParamSpace I)

private theorem readingCondition_intro {I : Type} {r n : ℕ} {Γ : B I} (D : LearnerReading I r n)
    (hX : ∀ i, Γ ≤ D.testing i ∈ᴮ markedCircleInputCarrier I)
    (hR : ∀ i j, (D.records i j).PointsTyped Γ) : Γ ≤ readingCondition D :=
  le_iInf fun i => le_inf (hX i) (le_iInf fun j => le_inf (hR i j).inputPoint (hR i j).outputPoint)

private theorem readingCondition_points {I : Type} {r n : ℕ} {Γ : B I} {D : LearnerReading I r n}
    (h : Γ ≤ readingCondition D) (i : Fin r) (j : Fin n) : (D.records i j).PointsTyped Γ := by
  have hp := h.trans ((iInf_le _ i).trans (inf_le_right.trans (iInf_le _ j)))
  exact ⟨hp.trans inf_le_left,hp.trans inf_le_right⟩

private theorem readingOutput_mem {I : Type} {r n : ℕ} {Γ : B I} (orderRel : Name I) (D : LearnerReading I r n)
    (h : Γ ≤ readingCondition D) : Γ ≤ readingOutput orderRel D ∈ᴮ PrefixLabel I r :=
  circleTupleName_mem _ _ _ (fun i => prefixPredictionName_mem orderRel D.records i (D.testing i)
    (readingCondition_points h i) (h.trans ((iInf_le _ i).trans inf_le_left)))

private theorem readingOutput_congr {I : Type} {r n : ℕ} {Γ : B I} (orderRel : Name I)
    (D E : LearnerReading I r n) (hKey : Γ ≤ readingKey D =ᴮ readingKey E) (hValid : Γ ≤ readingCondition E) :
    Γ ≤ readingOutput orderRel D =ᴮ readingOutput orderRel E := by
  obtain ⟨hSX,hObs⟩ := bSet.pair_eq_pair_iff.mp hKey
  obtain ⟨hTrain,hTest⟩ := bSet.pair_eq_pair_iff.mp hSX
  have hDE (i : Fin r) (j : Fin n) : (D.records i j).Agrees Γ (E.records i j) := by
    have hx : Γ ≤ inputsOf D i =ᴮ inputsOf E i := circleTupleName_eq_component r _ _ hTrain i
    have hy : Γ ≤ observationsOf D i =ᴮ observationsOf E i := circleTupleName_eq_component r _ _ hObs i
    have hX := bSet.pair_eq_pair_iff.mp (circleTupleName_eq_component n _ _ hx j)
    have hY := bSet.pair_eq_pair_iff.mp (circleTupleName_eq_component n _ _ hy j)
    exact ⟨hX.1,hX.2,hY.1,hY.2⟩
  exact circleTupleName_congr r _ _ (fun i => prefixPredictionName_congr orderRel i hDE (readingCondition_points hValid)
    (circleTupleName_eq_component r _ _ hTest i) (hValid.trans ((iInf_le _ i).trans inf_le_left)))

private theorem readingKey_exists {I : Type} {r n : ℕ} {Γ : B I} (k : Name I)
    (h : Γ ≤ k ∈ᴮ markedCirclePrefixInputDomain I r n) :
    ∃ D : LearnerReading I r n, (Γ ≤ k =ᴮ readingKey D) ∧ Γ ≤ readingCondition D := by
  obtain ⟨sx,hSX,a,hObs,hKey⟩ := bSet.mem_prod_iff₂.mp h
  obtain ⟨s,hTrain,x,hTest,hSXeq⟩ := bSet.mem_prod_iff₂.mp hSX
  obtain ⟨ss,hS,hRowS⟩ := circleTupleName_exists _ r s hTrain
  obtain ⟨xx,hX,hRowX⟩ := circleTupleName_exists _ r x hTest
  obtain ⟨aa,hA,hRowA⟩ := circleTupleName_exists _ r a hObs
  have hRec (i : Fin r) := exists_namedCircleRecords n (ss i) (aa i) (hRowS i) (hRowA i)
  choose d hd using hRec
  let D : LearnerReading I r n := ⟨d,xx⟩
  have hS' : Γ ≤ s =ᴮ circleTupleName r (inputsOf D) := bSet.bv_trans hS
    (circleTupleName_congr r _ _ (fun i => (hd i).1))
  have hA' : Γ ≤ a =ᴮ circleTupleName r (observationsOf D) := bSet.bv_trans hA
    (circleTupleName_congr r _ _ (fun i => (hd i).2.1))
  exact ⟨D,bSet.bv_trans hKey (bSet.pair_congr (bSet.bv_trans hSXeq (bSet.pair_congr hS' hX)) hA'),
    readingCondition_intro D hRowX (fun i j => ⟨((hd i).2.2 j).1,((hd i).2.2 j).2⟩)⟩

private def prefixGraphValue {I : Type} (orderRel : Name I) (r n : ℕ) (z : Name I) : B I :=
  ⨆ D : LearnerReading I r n, (z =ᴮ bSet.pair (readingKey D) (readingOutput orderRel D)) ⊓ readingCondition D

private theorem prefixGraphValue_ext {I : Type} (orderRel : Name I) (r n : ℕ) :
    bSet.B_ext (prefixGraphValue orderRel r n) :=
  bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_bv_eq_left bSet.B_ext_const)

/-- The predictor's actual parameter-free function graph, relative only to
the specified prefix order. It consumes training inputs, test inputs and
observed training labels, as expected by `ruleGraphFormula`. -/
def markedCirclePrefixLearnerGraph {I : Type} (orderRel : Name I) (r n : ℕ) : Name I :=
  let U := bSet.prod (markedCirclePrefixInputDomain I r n) (PrefixLabel I r)
  bSet.subset.mk (u := U) (fun i => prefixGraphValue orderRel r n (U.func i))

private theorem prefixLearnerGraph_mem {I : Type} (orderRel : Name I) (r n : ℕ) (z : Name I) :
    (z ∈ᴮ markedCirclePrefixLearnerGraph orderRel r n) =
      (z ∈ᴮ bSet.prod (markedCirclePrefixInputDomain I r n) (PrefixLabel I r)) ⊓ prefixGraphValue orderRel r n z :=
  A4Borel.comprehension_mem_value _ _ (prefixGraphValue_ext orderRel r n) z

private theorem prefixLearner_unique {I : Type} (orderRel : Name I) (r n : ℕ) {Γ : B I} {k l p q : Name I}
    (hk : Γ ≤ bSet.pair k p ∈ᴮ markedCirclePrefixLearnerGraph orderRel r n)
    (hl : Γ ≤ bSet.pair l q ∈ᴮ markedCirclePrefixLearnerGraph orderRel r n)
    (heq : Γ ≤ k =ᴮ l) : Γ ≤ p =ᴮ q := by
  rw [prefixLearnerGraph_mem] at hk hl
  refine (le_inf (le_inf (hk.trans inf_le_right) (hl.trans inf_le_right)) heq).trans ?_
  unfold prefixGraphValue
  rw [iSup_inf_iSup,iSup_inf_eq]
  apply iSup_le
  rintro ⟨D,E⟩
  let Δ := (((bSet.pair k p =ᴮ bSet.pair (readingKey D) (readingOutput orderRel D)) ⊓ readingCondition D) ⊓
    ((bSet.pair l q =ᴮ bSet.pair (readingKey E) (readingOutput orderRel E)) ⊓ readingCondition E)) ⊓ (k =ᴮ l)
  obtain ⟨hK,hP⟩ := bSet.pair_eq_pair_iff.mp (inf_le_left.trans (inf_le_left.trans inf_le_left) : Δ ≤ _)
  obtain ⟨hL,hQ⟩ := bSet.pair_eq_pair_iff.mp (inf_le_left.trans (inf_le_right.trans inf_le_left) : Δ ≤ _)
  have hKeys : Δ ≤ readingKey D =ᴮ readingKey E := bSet.bv_trans (bSet.bv_symm hK) (bSet.bv_trans inf_le_right hL)
  exact bSet.bv_trans hP (bSet.bv_trans (readingOutput_congr orderRel D E hKeys
    (inf_le_left.trans (inf_le_right.trans inf_le_right))) (bSet.bv_symm hQ))

theorem markedCirclePrefixLearnerGraph_is_function {I : Type} (orderRel : Name I) (r n : ℕ) :
    (⊤ : B I) ≤ bSet.is_function (markedCirclePrefixInputDomain I r n) (PrefixLabel I r)
      (markedCirclePrefixLearnerGraph orderRel r n) := by
  refine le_inf (le_inf ?_ ?_) bSet.subset.mk_subset
  · refine le_iInf fun k => le_iInf fun l => le_iInf fun p => le_iInf fun q => ?_
    rw [← _root_.deduction,top_inf_eq,← _root_.deduction]
    exact prefixLearner_unique orderRel r n (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) inf_le_right
  · apply le_iInf
    intro k
    rw [← _root_.deduction,top_inf_eq]
    let Γ := (k ∈ᴮ markedCirclePrefixInputDomain I r n)
    obtain ⟨D,hK,hD⟩ := readingKey_exists k (le_rfl : Γ ≤ _)
    let y := readingOutput orderRel D
    have hY : Γ ≤ y ∈ᴮ PrefixLabel I r := readingOutput_mem orderRel D hD
    refine le_iSup_of_le y (le_inf hY ?_)
    rw [prefixLearnerGraph_mem]
    exact le_inf (bSet.prod_mem le_rfl hY)
      (le_iSup_of_le D (le_inf (bSet.pair_congr hK bSet.bv_refl) hD))

theorem markedCirclePrefixLearnerGraph_ruleValue {I : Type} (T orderRel : Name I) (r n : ℕ) :
    let d := markedCircleProductRiskNames T r n
    (⊤ : B I) ≤ ruleGraphValue (markedCirclePrefixLearnerGraph orderRel r n) d.training d.testing d.obsCarrier d.labelCarrier := by
  let f := markedCirclePrefixLearnerGraph orderRel r n
  have hF := markedCirclePrefixLearnerGraph_is_function orderRel r n
  refine le_inf (hF.trans (inf_le_left.trans inf_le_left)) (le_iInf fun s => ?_)
  rw [← _root_.deduction,top_inf_eq]
  apply le_iInf
  intro x
  rw [← _root_.deduction]
  apply le_iInf
  intro a
  rw [← _root_.deduction]
  have hDom := bSet.prod_mem (bSet.prod_mem (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right))
    (inf_le_right : (((s ∈ᴮ PrefixTrain I r n) ⊓ (x ∈ᴮ PrefixTest I r)) ⊓ (a ∈ᴮ PrefixObs I r n)) ≤ _)
  have hTotal : (⊤ : B I) ≤ bSet.is_total (markedCirclePrefixInputDomain I r n) (PrefixLabel I r) f :=
    hF.trans (inf_le_left.trans inf_le_right)
  exact (le_inf (le_top.trans (hTotal.trans (iInf_le _ (learnerKey s x a)))) hDom).trans bv_imp_elim

/-- The internal graph really returns the shared-prefix computation on
the supplied named training rectangle and test tuple. -/
theorem markedCirclePrefixLearnerGraph_records {I : Type} {r n : ℕ} {Γ : B I} (orderRel : Name I)
    (D : Fin r → NamedCircleRecords I n) (x : Fin r → Name I)
    (hInput : ∀ i j, Γ ≤ (D i j).inputName ∈ᴮ markedCircleInputCarrier I)
    (hObs : ∀ i j, Γ ≤ (D i j).outputName ∈ᴮ markedCircleLabelCarrier I)
    (hTest : ∀ i, Γ ≤ x i ∈ᴮ markedCircleInputCarrier I) :
    let input := circleTupleName r (fun i => circleTupleName n (fun j => (D i j).inputName))
    let test := circleTupleName r x
    let observations := circleTupleName r (fun i => circleTupleName n (fun j => (D i j).outputName))
    let labels := circleTupleName r (fun i => prefixPredictionName orderRel D i (x i))
    Γ ≤ bSet.pair (bSet.pair (bSet.pair input test) observations) labels ∈ᴮ markedCirclePrefixLearnerGraph orderRel r n := by
  let F : LearnerReading I r n := ⟨D,x⟩
  have hD : Γ ≤ readingCondition F := readingCondition_intro F hTest (fun i j =>
    ⟨bSet.mem_right_of_prod_mem (hInput i j),bSet.mem_right_of_prod_mem (hObs i j)⟩)
  have hK : Γ ≤ readingKey F ∈ᴮ markedCirclePrefixInputDomain I r n :=
    bSet.prod_mem
      (bSet.prod_mem (circleTupleName_mem _ _ _ (fun i => circleTupleName_mem _ _ _ (hInput i)))
        (circleTupleName_mem _ _ _ hTest))
      (circleTupleName_mem _ _ _ (fun i => circleTupleName_mem _ _ _ (hObs i)))
  change Γ ≤ bSet.pair (readingKey F) (readingOutput orderRel F) ∈ᴮ markedCirclePrefixLearnerGraph orderRel r n
  rw [prefixLearnerGraph_mem]
  exact le_inf (bSet.prod_mem hK (readingOutput_mem orderRel F hD)) (le_iSup_of_le F (le_inf bSet.bv_refl hD))

#print axioms markedCirclePrefixLearnerGraph_is_function
#print axioms markedCirclePrefixLearnerGraph_ruleValue
#print axioms markedCirclePrefixLearnerGraph_records

end A4MarkedCircle
