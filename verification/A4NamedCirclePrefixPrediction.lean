import A4NamedCircleTrainingRecognition
import A4NamedCircleProductProbabilityData
import A4NamedCircleLabelReadings
import A4NamedCirclePrefixReading

/-! The actual shared-prefix learner evaluates arbitrary typed product
records, using the paper's fallback when a task has no observed signal. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle A4RationalCovers
open LeanPapers.DirectSums.Risk.MeasurableEventGerm MeasureTheory Lattice Set
open scoped bSet Flypitch

noncomputable section

namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I
private abbrev Sample (I : Type) := I → ℕ → Bool

private def prefixZeroParam (I : Type) : Name I := namedCircleParam (fun _ : Sample I => (0 : G)) measurable_const

private theorem prefixZeroParam_mem (I : Type) : (⊤ : B I) ≤ prefixZeroParam I ∈ᴮ circleParamSpace I :=
  namedCircleParam_mem _ measurable_const

private def prefixDefaultTarget (I : Type) : Name I := circleTargetName false (prefixZeroParam I)

private def prefixDefaultLabel (I : Type) : Name I := tagged 0 (prefixZeroParam I)

private theorem prefixDefaultLabel_mem (I : Type) : (⊤ : B I) ≤ prefixDefaultLabel I ∈ᴮ markedCircleLabelCarrier I :=
  bSet.prod_mem (bSet.mem_mk' (finiteTagCarrier I 4) (0 : Fin 4)) (prefixZeroParam_mem I)

private def emptyCircleTraining (I : Type) : Name I := circleTupleCarrier (markedCircleInputCarrier I) 0

private def fullCircleLabelGraph (I : Type) : Name I :=
  markedCircleLabelGraph (circleParamSpace I) (emptyCircleTraining I)

private def fullCircleLabelKey {I : Type} (t x : Name I) : Name I := bSet.pair t (bSet.pair ∅ x)

private def fullCircleLabelCond {I : Type} (t x : Name I) : B I :=
  (t ∈ᴮ fullCircleTargetCarrier I) ⊓ (x ∈ᴮ markedCircleInputCarrier I)

private theorem fullCircleLabel_exists {I : Type} (t x : Name I) :
    ∃ y : Name I, fullCircleLabelCond t x ≤ (y ∈ᴮ markedCircleLabelCarrier I) ⊓
      (bSet.pair (fullCircleLabelKey t x) y ∈ᴮ fullCircleLabelGraph I) := by
  apply bSet.exists_convert ?_ (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_right)
  exact markedCircleLabelGraph_total (circleParamSpace I) (emptyCircleTraining I) bSet.subset_self t ∅ x
    inf_le_left (bSet.mem_singleton_of_eq bSet.bv_refl) inf_le_right

private def fullCircleLabelName {I : Type} (t x : Name I) : Name I := (fullCircleLabel_exists t x).choose

private theorem fullCircleLabelName_value {I : Type} (t x : Name I) {Γ : B I}
    (ht : Γ ≤ t ∈ᴮ fullCircleTargetCarrier I) (hx : Γ ≤ x ∈ᴮ markedCircleInputCarrier I) :
    Γ ≤ (fullCircleLabelName t x ∈ᴮ markedCircleLabelCarrier I) ⊓
      (bSet.pair (fullCircleLabelKey t x) (fullCircleLabelName t x) ∈ᴮ fullCircleLabelGraph I) :=
  (le_inf ht hx).trans (fullCircleLabel_exists t x).choose_spec

private theorem fullCircleLabelName_congr {I : Type} {Γ : B I} {t t' x x' : Name I}
    (ht : Γ ≤ t =ᴮ t') (hx : Γ ≤ x =ᴮ x') (ht' : Γ ≤ t' ∈ᴮ fullCircleTargetCarrier I)
    (hx' : Γ ≤ x' ∈ᴮ markedCircleInputCarrier I) : Γ ≤ fullCircleLabelName t x =ᴮ fullCircleLabelName t' x' := by
  have hF : Γ ≤ bSet.is_func (fullCircleLabelGraph I) :=
    le_top.trans (markedCircleLabelGraph_is_func (circleParamSpace I) (emptyCircleTraining I))
  have hT := bSet.mem_congr (bSet.bv_symm ht) bSet.bv_refl ht'
  have hX := bSet.mem_congr (bSet.bv_symm hx) bSet.bv_refl hx'
  exact bSet.eq_of_is_func_of_eq hF (bSet.pair_congr ht (bSet.pair_congr bSet.bv_refl hx))
    ((fullCircleLabelName_value t x hT hX).trans inf_le_right) ((fullCircleLabelName_value t' x' ht' hx').trans inf_le_right)

def prefixSignals {I : Type} {r n : ℕ} (D : Fin r → NamedCircleRecords I n) : Fin r → NamedCircleSignal I :=
  fun i => namedCircleSignalOfRecords (D i) (prefixZeroParam I)

/-- Evaluate the recovered target, or return the zero label on an empty
column as in the paper's shared-prefix predictor. -/
def prefixPredictionName {I : Type} {r n : ℕ} (orderRel : Name I) (D : Fin r → NamedCircleRecords I n)
    (i : Fin r) (x : Name I) : Name I :=
  let o := prefixSignals D
  chooseCircleName ((o i).recognized ⊔ (o i).recorded)
    (fullCircleLabelName (prefixRecoveredTarget orderRel o i (prefixDefaultTarget I)) x) (prefixDefaultLabel I)

theorem prefixPredictionName_mem {I : Type} {r n : ℕ} {Γ : B I} (orderRel : Name I) (D : Fin r → NamedCircleRecords I n)
    (i : Fin r) (x : Name I) (hD : ∀ j, (D i j).PointsTyped Γ) (hx : Γ ≤ x ∈ᴮ markedCircleInputCarrier I) :
    Γ ≤ prefixPredictionName orderRel D i x ∈ᴮ markedCircleLabelCarrier I := by
  have hSignal := namedCircleSignalOfRecords_typed hD (le_top.trans (prefixZeroParam_mem I))
  have hRecover := prefixRecoveredTarget_mem_full orderRel (prefixSignals D) i (prefixDefaultTarget I) hSignal
    (circleTargetName_mem_full false (le_top.trans (prefixZeroParam_mem I)))
  exact chooseCircleName_mem ((fullCircleLabelName_value _ _ hRecover hx).trans inf_le_left)
    (le_top.trans (prefixDefaultLabel_mem I))

theorem prefixPredictionName_congr {I : Type} {r n : ℕ} {Γ : B I} (orderRel : Name I)
    {D E : Fin r → NamedCircleRecords I n} (i : Fin r) {x y : Name I}
    (hDE : ∀ k j, (D k j).Agrees Γ (E k j)) (hE : ∀ k j, (E k j).PointsTyped Γ)
    (hxy : Γ ≤ x =ᴮ y) (hy : Γ ≤ y ∈ᴮ markedCircleInputCarrier I) :
    Γ ≤ prefixPredictionName orderRel D i x =ᴮ prefixPredictionName orderRel E i y := by
  have hSignal (k : Fin r) : (prefixSignals D k).Agrees Γ (prefixSignals E k) :=
    namedCircleSignalOfRecords_congr (hDE k) (hE k) (prefixZeroParam I)
  have hT := namedCircleSignalOfRecords_typed (hE i) (le_top.trans (prefixZeroParam_mem I))
  have hRecover := prefixRecoveredTarget_congr orderRel hSignal i (prefixDefaultTarget I) hT
  have hTyped := prefixRecoveredTarget_mem_full orderRel (prefixSignals E) i (prefixDefaultTarget I) hT
    (circleTargetName_mem_full false (le_top.trans (prefixZeroParam_mem I)))
  unfold prefixPredictionName
  exact chooseCircleName_congr ((hSignal i).recognized.sup (hSignal i).recorded)
    (fullCircleLabelName_congr hRecover hxy hTyped hy) bSet.bv_refl

theorem prefixPredictionName_empty {I : Type} {r n : ℕ} {Γ : B I} (orderRel : Name I)
    (D : Fin r → NamedCircleRecords I n) (i : Fin r) (x : Name I)
    (h : Γ ≤ ((prefixSignals D i).recognized ⊔ (prefixSignals D i).recorded)ᶜ) :
    Γ ≤ prefixPredictionName orderRel D i x =ᴮ prefixDefaultLabel I :=
  h.trans (chooseCircleName_false _ _ _)

/-- On the shared-prefix good event, the name returned by the learner is
the actual true test label. The true label may come from the original
training-dependent graph and any enclosing target class. -/
theorem prefixPredictionName_eq_trueLabel {I : Type} {r n : ℕ} {Γ : B I} (T S orderRel : Name I)
    (D : Fin r → NamedCircleRecords I n) (kind : Fin r → Bool) (target : Fin r → Name I) (i : Fin r)
    (s x y : Name I) (hx : Γ ≤ x ∈ᴮ markedCircleInputCarrier I)
    (hFit : ∀ k, (prefixSignals D k).Fits Γ (kind k) (target k))
    (hAvailable : Γ ≤ (prefixSignals D i).recognized ⊔ (prefixSignals D i).recorded)
    (hConst : kind i = true → Γ ≤ sharedPrefixHit orderRel (prefixSignals D) (target i))
    (hTrans : kind i = false → Γ ⊓ (prefixSignals D i).recorded ≤
      (truePrefixHit orderRel kind target (prefixSignals D i).outputPoint)ᶜ)
    (hLabel : Γ ≤ bSet.pair (bSet.pair (circleTargetName (kind i) (target i)) (bSet.pair s x)) y ∈ᴮ markedCircleLabelGraph T S) :
    Γ ≤ prefixPredictionName orderRel D i x =ᴮ y := by
  let t := circleTargetName (kind i) (target i)
  let q := prefixRecoveredTarget orderRel (prefixSignals D) i (prefixDefaultTarget I)
  have hRec : Γ ≤ q =ᴮ t := prefixRecoveredTarget_eq orderRel (prefixSignals D) kind target i (prefixDefaultTarget I)
    hFit hAvailable hConst hTrans
  have hT : Γ ≤ t ∈ᴮ fullCircleTargetCarrier I := circleTargetName_mem_full (kind i) (hFit i).point_mem
  have hY : Γ ≤ bSet.pair (fullCircleLabelKey t x) y ∈ᴮ fullCircleLabelGraph I :=
    markedCircleLabelGraph_changeContext T S (circleParamSpace I) (emptyCircleTraining I) t s x y ∅ hLabel hT
      (bSet.mem_singleton_of_eq bSet.bv_refl)
  have hEq : Γ ≤ fullCircleLabelName t x =ᴮ y := bSet.eq_of_is_func_of_eq
    (le_top.trans (markedCircleLabelGraph_is_func (circleParamSpace I) (emptyCircleTraining I))) bSet.bv_refl
    ((fullCircleLabelName_value t x hT hx).trans inf_le_right) hY
  exact bSet.bv_trans (hAvailable.trans (chooseCircleName_true _ _ _))
    (bSet.bv_trans (fullCircleLabelName_congr hRec bSet.bv_refl hT hx) hEq)

/-- After fixing the named training records, the prediction has a jointly
measurable reading in the forcing sample and the physical test point. -/
theorem prefixPredictionName_measured {I : Type} {r n : ℕ} {Γ : B I} (orderRel : Name I)
    (D : Fin r → NamedCircleRecords I n) (i : Fin r) (hD : ∀ j, (D i j).PointsTyped Γ) :
    ∃ f : Sample I × Input → Label, ∃ hf : Measurable f, ∀ (g : Sample I → Input) (hg : Measurable g),
      Γ ≤ prefixPredictionName orderRel D i (namedCircleDatum g hg) =ᴮ
        namedCircleDatum (fun ω => f (ω,g ω)) (hf.comp (measurable_id.prodMk hg)) := by
  classical
  let o := prefixSignals D
  let t := prefixRecoveredTarget orderRel o i (prefixDefaultTarget I)
  let available := ((o i).recognized ⊔ (o i).recorded)
  have hSignal := namedCircleSignalOfRecords_typed hD (le_top.trans (prefixZeroParam_mem I))
  have ht : Γ ≤ t ∈ᴮ fullCircleTargetCarrier I := prefixRecoveredTarget_mem_full orderRel o i _ hSignal
    (circleTargetName_mem_full false (le_top.trans (prefixZeroParam_mem I)))
  obtain ⟨q,hq,hRepr⟩ := namedCircleTarget_reading (circleParamSpace I) t bSet.subset_self ht
  obtain ⟨A,hA,hE⟩ := available.property
  have hAvailable : (ofSet A hA : B I) = available := Subtype.ext hE
  let y (z : Sample I × Input) := nativeCircleLabel (q z.1,z.2)
  have hy : Measurable y := nativeCircleLabel_measurable.comp ((hq.comp measurable_fst).prodMk measurable_snd)
  let zeroLabel : Label := (0,0)
  let f (z : Sample I × Input) := if z.1 ∈ A then y z else zeroLabel
  have hf : Measurable f := Measurable.ite (hA.preimage measurable_fst) hy
    (measurable_const : Measurable (fun _ : Sample I × Input => zeroLabel))
  refine ⟨f,hf,fun g hg => ?_⟩
  let x := namedCircleDatum g hg
  let w (ω : Sample I) := y (ω,g ω)
  have hw : Measurable w := hy.comp (measurable_id.prodMk hg)
  have hx : Γ ≤ x ∈ᴮ markedCircleInputCarrier I := le_top.trans (namedCircleDatum_mem g hg)
  have hW : Γ ≤ fullCircleLabelName t x =ᴮ namedCircleDatum w hw := by
    have hQ := bSet.mem_congr hRepr bSet.bv_refl ht
    have hG := markedCircleLabelGraph_measured_value (circleParamSpace I) (emptyCircleTraining I) ∅ q g hq hg hQ
      (bSet.mem_singleton_of_eq bSet.bv_refl)
    exact bSet.eq_of_is_func_of_eq (le_top.trans (markedCircleLabelGraph_is_func (circleParamSpace I) (emptyCircleTraining I)))
      (bSet.pair_congr hRepr (bSet.pair_congr bSet.bv_refl bSet.bv_refl))
      ((fullCircleLabelName_value t x ht hx).trans inf_le_right) hG
  apply guarded_cases (e := available)
  · have hCase : (ofSet A hA : B I) ≤ namedCircleDatum w hw =ᴮ
        namedCircleDatum (fun ω => f (ω,g ω)) (hf.comp (measurable_id.prodMk hg)) :=
      namedCircleDatum_eq_of_ae _ _ _ _ hA (ae_of_all _ (fun ω hω => by
        change y (ω,g ω) = (if ω ∈ A then y (ω,g ω) else zeroLabel)
        rw [if_pos hω]))
    exact bSet.bv_trans (inf_le_right.trans (chooseCircleName_true _ _ _))
      (bSet.bv_trans (inf_le_left.trans hW) (inf_le_right.trans (hAvailable.ge.trans hCase)))
  · have hComplement : (ofSet Aᶜ hA.compl : B I) = availableᶜ := (ofSet_compl hA).trans (congrArg Compl.compl hAvailable)
    have hCase : (ofSet Aᶜ hA.compl : B I) ≤ namedCircleDatum (fun _ => zeroLabel) measurable_const =ᴮ
        namedCircleDatum (fun ω => f (ω,g ω)) (hf.comp (measurable_id.prodMk hg)) :=
      namedCircleDatum_eq_of_ae _ _ _ _ hA.compl (ae_of_all _ (fun ω hω => by
        change zeroLabel = (if ω ∈ A then y (ω,g ω) else zeroLabel)
        rw [if_neg hω]))
    have hZero : (⊤ : B I) ≤ prefixDefaultLabel I =ᴮ namedCircleDatum (fun _ => zeroLabel) measurable_const :=
      bSet.bv_symm (namedCircleDatum_constantTag (I := I) (0 : Fin 4) (fun _ => (0 : G)) measurable_const)
    exact bSet.bv_trans (inf_le_right.trans (chooseCircleName_false _ _ _))
      (bSet.bv_trans (le_top.trans hZero) (inf_le_right.trans (hComplement.ge.trans hCase)))

#print axioms prefixPredictionName_congr
#print axioms prefixPredictionName_mem
#print axioms prefixPredictionName_eq_trueLabel
#print axioms prefixPredictionName_measured

open scoped Classical Cardinal

private abbrev Coordinates := (PSet.card_ex (Cardinal.aleph 2)).Type

/-- On fitted records the shared prefix is the union of true constant rows
whose columns have been recognized by the actual search. -/
theorem sharedPrefixHit_fitted {I : Type} {Γ : B I} {r : ℕ}
    (orderRel : Name I) (o : Fin r → NamedCircleSignal I) (kind : Fin r → Bool)
    (target : Fin r → Name I) (p : Name I) (hFit : ∀ i, (o i).Fits Γ (kind i) (target i)) :
    GuardAgreement Γ (sharedPrefixHit orderRel o p)
      (⨆ i : Fin r, if kind i then (o i).recognized ⊓ (bSet.pair (target i) p ∈ᴮ orderRel) else ⊥) := by
  apply GuardAgreement.iSup
  intro i
  cases hk : kind i with
  | true =>
    simp only [if_true]
    have h := namedCircleSignal_recognized_constant (show (o i).Fits Γ true (target i) by simpa only [hk] using hFit i)
    apply GuardAgreement.intro_le
    · let Δ := Γ ⊓ (((o i).recognized ⊓ (o i).recognizedConstant) ⊓
        (bSet.pair (o i).recognizedPoint p ∈ᴮ orderRel))
      have hR : Δ ≤ (o i).recognized := inf_le_right.trans (inf_le_left.trans inf_le_left)
      have hE := (le_inf (inf_le_left : Δ ≤ Γ) hR).trans (h.trans inf_le_right)
      exact le_inf hR (bSet.mem_congr (bSet.pair_congr hE bSet.bv_refl) bSet.bv_refl (inf_le_right.trans inf_le_right))
    · let Δ := Γ ⊓ ((o i).recognized ⊓ (bSet.pair (target i) p ∈ᴮ orderRel))
      have hR : Δ ≤ (o i).recognized := inf_le_right.trans inf_le_left
      have hE := (le_inf (inf_le_left : Δ ≤ Γ) hR).trans h
      exact le_inf (le_inf hR (hE.trans inf_le_left))
        (bSet.mem_congr (bSet.pair_congr (bSet.bv_symm (hE.trans inf_le_right)) bSet.bv_refl)
          bSet.bv_refl (inf_le_right.trans inf_le_right))
  | false =>
    simp only [Bool.false_eq_true,if_false]
    apply GuardAgreement.intro_le _ (by simp)
    let Δ := Γ ⊓ (((o i).recognized ⊓ (o i).recognizedConstant) ⊓
      (bSet.pair (o i).recognizedPoint p ∈ᴮ orderRel))
    have hC : Δ ≤ (o i).recognizedConstant := inf_le_right.trans (inf_le_left.trans inf_le_right)
    have hKnown : Δ ≤ (o i).knownTarget =ᴮ circleTargetName false (target i) := by
      rw [← hk]
      exact (le_inf (inf_le_left : Δ ≤ Γ) (inf_le_right.trans (inf_le_left.trans inf_le_left))).trans (hFit i).known
    have hTags : Δ ≤ (bSet.of_nat 0 : Name I) =ᴮ bSet.of_nat 1 :=
      (bSet.pair_eq_pair_iff.mp (show Δ ≤ tagged 0 (o i).recognizedPoint =ᴮ tagged 1 (target i) from
        bSet.bv_trans (bSet.bv_symm (hC.trans (chooseCircleName_true _ _ _))) hKnown)).1
    exact hTags.trans_eq (bSet.of_nat_inj' (by decide))

private def CircleMeasuredGuard.select {Ω α : Type} [MeasurableSpace Ω] (a : CircleMeasuredGuard Ω)
    (u v : Ω → α) (z : Ω) : α := if z ∈ a.event then u z else v z

private theorem CircleMeasuredGuard.select_measurable {Ω α : Type} [MeasurableSpace Ω] [MeasurableSpace α]
    (a : CircleMeasuredGuard Ω) {u v : Ω → α} (hu : Measurable u) (hv : Measurable v) :
    Measurable (a.select u v) := Measurable.ite a.measurableSet_event hu hv

private theorem CircleMeasuredGuard.read_datum_select {I Ω : Type} [MeasurableSpace Ω] {k : ℕ}
    (a : CircleMeasuredGuard Ω) (f : Sample I → Ω) (hf : Measurable f) (u v : Ω → Fin k × G)
    (hu : Measurable u) (hv : Measurable v) :
    (⊤ : B I) ≤ chooseCircleName (a.read f hf) (namedCircleDatum (u ∘ f) (hu.comp hf))
      (namedCircleDatum (v ∘ f) (hv.comp hf)) =ᴮ
      namedCircleDatum (a.select u v ∘ f) ((a.select_measurable hu hv).comp hf) := by
  apply guarded_cases (e := a.read f hf)
  · exact bSet.bv_trans (inf_le_right.trans (chooseCircleName_true _ _ _)) (inf_le_right.trans
      (namedCircleDatum_eq_of_ae _ _ _ _ (a.measurableSet_event.preimage hf)
        (ae_of_all _ (fun _ h => (if_pos h).symm))))
  · exact bSet.bv_trans (inf_le_right.trans (chooseCircleName_false _ _ _)) (inf_le_right.trans
      ((a.read_compl f hf).ge.trans (namedCircleDatum_eq_of_ae _ _ _ _ (a.measurableSet_event.compl.preimage hf)
        (ae_of_all _ (fun _ h => (if_neg h).symm)))))

private theorem fullCircleLabelName_reading {I : Type} {Γ : B I} (t : Name I) (u : Sample I → Fin 2 × G)
    (x : Sample I → Input) (hu : Measurable u) (hx : Measurable x)
    (ht : Γ ≤ t ∈ᴮ fullCircleTargetCarrier I) (he : Γ ≤ t =ᴮ namedCircleDatum u hu) :
    Γ ≤ fullCircleLabelName t (namedCircleDatum x hx) =ᴮ namedCircleDatum (fun ω => nativeCircleLabel (u ω,x ω))
      (nativeCircleLabel_measurable.comp (hu.prodMk hx)) := by
  have hG := markedCircleLabelGraph_measured_value (circleParamSpace I) (emptyCircleTraining I) ∅ u x hu hx
    (bSet.mem_congr he bSet.bv_refl ht) (bSet.mem_singleton_of_eq bSet.bv_refl)
  exact bSet.eq_of_is_func_of_eq (le_top.trans (markedCircleLabelGraph_is_func (circleParamSpace I) (emptyCircleTraining I)))
    (bSet.pair_congr he (bSet.pair_congr bSet.bv_refl bSet.bv_refl))
    ((fullCircleLabelName_value t _ ht (le_top.trans (namedCircleDatum_mem x hx))).trans inf_le_right) hG

set_option maxHeartbeats 3000000 in
/-- With fixed true targets, the actual learner admits one jointly measurable
readout for varying physical training data and varying test data. -/
theorem prefixPredictionName_joint_measured {X : Type} [MeasurableSpace X] {Γ : B Coordinates} {r n : ℕ}
    (kind : Fin r → Bool) (point : Fin r → Sample Coordinates → G) (hPoint : ∀ i, Measurable (point i))
    (d : Fin r → Fin n → Sample Coordinates × X → CircleTrainingRecord)
    (hd : ∀ i j, Measurable (d i j)) (i : Fin r)
    (hFit : ∀ (f : Sample Coordinates → X) (hf : Measurable f),
      let eval (ω : Sample Coordinates) := (ω,f ω)
      let D (i : Fin r) (j : Fin n) := measuredCircleRecord (d i j ∘ eval) ((hd i j).comp (measurable_id.prodMk hf))
      ∀ k, NamedRecordsFit (D k) (kind k) (namedCircleParam (point k) (hPoint k)) Γ) :
    ∃ p : (Sample Coordinates × X) × Input → Label, ∃ hp : Measurable p,
      ∀ (f : Sample Coordinates → X) (hf : Measurable f) (x : Sample Coordinates → Input) (hx : Measurable x),
      let eval (ω : Sample Coordinates) := (ω,f ω)
      let D (k : Fin r) (j : Fin n) := measuredCircleRecord (d k j ∘ eval) ((hd k j).comp (measurable_id.prodMk hf))
      Γ ≤ prefixPredictionName smallLebesgueCutPrefixRelation D i (namedCircleDatum x hx) =ᴮ
        namedCircleDatum (fun ω => p (eval ω,x ω)) (hp.comp ((measurable_id.prodMk hf).prodMk hx)) := by
  let Ω := Sample Coordinates × X
  let t (k : Fin r) := namedCircleParam (point k) (hPoint k)
  let R (k : Fin r) := nativeCircleRecognized (d k) (hd k)
  let S := nativeCircleRecorded (d i) (hd i)
  let out := nativeCircleFirst (d i) (hd i) false
  let inp := nativeCircleFirst (d i) (hd i) true
  have hOut : Measurable out := nativeCircleFirst_measurable _ _ _
  have hInp : Measurable inp := nativeCircleFirst_measurable _ _ _
  choose E mE hRead using fun k : Fin r => smallCirclePrefix_measured (t k)
  let row (k : Fin r) : CircleMeasuredGuard Ω := if kind k then
    (R k).inter ⟨(fun z : Ω => (z.1,out z)) ⁻¹' E k,(mE k).preimage (measurable_fst.prodMk hOut)⟩
    else CircleMeasuredGuard.empty
  let hit := CircleMeasuredGuard.indexedUnion row
  let known (z : Ω) : Fin 2 × G := (if kind i then 0 else 1,point i z.1)
  let const (z : Ω) : Fin 2 × G := (0,out z)
  let trans (z : Ω) : Fin 2 × G := (1,out z - inp z)
  let fallback (_ : Ω) : Fin 2 × G := (1,0)
  have mKnown : Measurable known := measurable_const.prodMk ((hPoint i).comp measurable_fst)
  have mConst : Measurable const := measurable_const.prodMk hOut
  have mTrans : Measurable trans := measurable_const.prodMk (hOut.sub hInp)
  let amb := hit.select const trans
  let pending := S.select amb fallback
  let recovered := (R i).select known pending
  have mAmb : Measurable amb := hit.select_measurable mConst mTrans
  have mPending : Measurable pending := S.select_measurable mAmb measurable_const
  have mRec : Measurable recovered := (R i).select_measurable mKnown mPending
  let predict (z : Ω × Input) : Label := nativeCircleLabel (recovered z.1,z.2)
  have mPredict : Measurable predict := nativeCircleLabel_measurable.comp ((mRec.comp measurable_fst).prodMk measurable_snd)
  let available := (R i).union S
  let lifted : CircleMeasuredGuard (Ω × Input) :=
    ⟨Prod.fst ⁻¹' available.event,available.measurableSet_event.preimage measurable_fst⟩
  let zeroLabel : Label := (0,0)
  refine ⟨lifted.select predict (fun _ => zeroLabel),lifted.select_measurable mPredict measurable_const,?_⟩
  intro f hf x hx
  let eval (ω : Sample Coordinates) : Ω := (ω,f ω)
  let mEval : Measurable eval := measurable_id.prodMk hf
  let D (k : Fin r) (j : Fin n) := measuredCircleRecord (d k j ∘ eval) ((hd k j).comp mEval)
  let o := prefixSignals D
  have hF (k : Fin r) : (o k).Fits Γ (kind k) (t k) := namedCircleSignalOfRecords_fits (hFit f hf k) _
  have hR (k : Fin r) : (R k).read eval mEval = (o k).recognized := nativeCircleRecognized_exact eval mEval _ _ _
  have hS : S.read eval mEval = (o i).recorded := nativeCircleRecorded_exact eval mEval _ _ _
  have hO : (⊤ : B Coordinates) ≤ (o i).outputPoint =ᴮ namedCircleParam (out ∘ eval) (hOut.comp mEval) :=
    nativeCircleFirst_exact eval mEval _ _ false
  have hI : (⊤ : B Coordinates) ≤ (o i).inputPoint =ᴮ namedCircleParam (inp ∘ eval) (hInp.comp mEval) :=
    nativeCircleFirst_exact eval mEval _ _ true
  have hHit : GuardAgreement Γ (sharedPrefixHit smallLebesgueCutPrefixRelation o (o i).outputPoint) (hit.read eval mEval) := by
    rw [CircleMeasuredGuard.read_indexedUnion]
    refine (sharedPrefixHit_fitted smallLebesgueCutPrefixRelation o kind t _ hF).trans ?_
    apply GuardAgreement.iSup
    intro k
    cases hk : kind k with
    | false => simp only [hk,row,if_false,Bool.false_eq_true,CircleMeasuredGuard.read_empty,GuardAgreement]
    | true =>
      simp only [hk,row,if_true,CircleMeasuredGuard.read_inter,hR]
      refine (show GuardAgreement Γ (o k).recognized (o k).recognized from rfl).inf ?_
      have hp : GuardAgreement Γ (bSet.pair (t k) (o i).outputPoint ∈ᴮ smallLebesgueCutPrefixRelation)
          (bSet.pair (t k) (namedCircleParam (out ∘ eval) (hOut.comp mEval)) ∈ᴮ smallLebesgueCutPrefixRelation) :=
        GuardAgreement.of_ext (bSet.pair_congr bSet.bv_refl (le_top.trans hO))
        (bSet.B_ext_mem_left (y := smallLebesgueCutPrefixRelation))
      exact hp.trans (congrArg (Γ ⊓ ·) (hRead k (out ∘ eval) (hOut.comp mEval)))
  have hConst : (⊤ : B Coordinates) ≤ circleTargetName true (o i).outputPoint =ᴮ
      namedCircleDatum (const ∘ eval) (mConst.comp mEval) :=
    bSet.bv_trans (circleTargetName_congr true hO)
      (bSet.bv_symm (namedCircleDatum_constantTag 0 (out ∘ eval) (hOut.comp mEval)))
  have hTrans : (⊤ : B Coordinates) ≤ circleTargetName false (circleSubName (o i).outputPoint (o i).inputPoint) =ᴮ
      namedCircleDatum (trans ∘ eval) (mTrans.comp mEval) := by
    exact bSet.bv_trans (circleTargetName_congr false (circleSubName_exact _ _ _ _ (hOut.comp mEval) (hInp.comp mEval) hO hI))
      (bSet.bv_symm (namedCircleDatum_constantTag 1 (fun ω => out (eval ω) - inp (eval ω))
        ((hOut.sub hInp).comp mEval)))
  have hFallback : (⊤ : B Coordinates) ≤ prefixDefaultTarget Coordinates =ᴮ
      namedCircleDatum (fallback ∘ eval) (measurable_const : Measurable (fallback ∘ eval)) :=
    bSet.bv_symm (namedCircleDatum_constantTag 1 (fun _ => (0 : G)) measurable_const)
  have hKnown : Γ ⊓ (o i).recognized ≤ (o i).knownTarget =ᴮ namedCircleDatum (known ∘ eval) (mKnown.comp mEval) := by
    refine bSet.bv_trans (hF i).known (le_top.trans ?_)
    have hTag : (⊤ : B Coordinates) ≤ circleTargetName (kind i) (t i) =ᴮ
        tagged (if kind i then 0 else 1) (t i) := bSet.bv_refl
    refine bSet.bv_trans hTag (bSet.bv_symm ?_)
    cases hk : kind i
    · simpa only [known,hk,Bool.false_eq_true,if_false] using
        namedCircleDatum_constantTag (I := Coordinates) (1 : Fin 2) (point i) (hPoint i)
    · simpa only [known,hk,if_true] using
        namedCircleDatum_constantTag (I := Coordinates) (0 : Fin 2) (point i) (hPoint i)
  let recoveredName := prefixRecoveredTarget smallLebesgueCutPrefixRelation o i (prefixDefaultTarget Coordinates)
  have hRec : Γ ≤ recoveredName =ᴮ namedCircleDatum (recovered ∘ eval) (mRec.comp mEval) := by
    have hAmb : Γ ≤ chooseCircleName (sharedPrefixHit smallLebesgueCutPrefixRelation o (o i).outputPoint)
        (circleTargetName true (o i).outputPoint) (circleTargetName false (circleSubName (o i).outputPoint (o i).inputPoint)) =ᴮ
        namedCircleDatum (amb ∘ eval) (mAmb.comp mEval) := bSet.bv_trans
      (chooseCircleName_congr hHit (le_top.trans hConst) (le_top.trans hTrans))
      (le_top.trans (hit.read_datum_select eval mEval const trans mConst mTrans))
    have hPend : Γ ≤ chooseCircleName (o i).recorded
        (chooseCircleName (sharedPrefixHit smallLebesgueCutPrefixRelation o (o i).outputPoint)
          (circleTargetName true (o i).outputPoint) (circleTargetName false (circleSubName (o i).outputPoint (o i).inputPoint)))
        (prefixDefaultTarget Coordinates) =ᴮ namedCircleDatum (pending ∘ eval) (mPending.comp mEval) := bSet.bv_trans
      (chooseCircleName_congr (congrArg (Γ ⊓ ·) hS.symm) hAmb (le_top.trans hFallback))
      (le_top.trans (S.read_datum_select eval mEval amb fallback mAmb measurable_const))
    have hSelect := (R i).read_datum_select eval mEval known pending mKnown mPending
    let nameChoice := chooseCircleName ((R i).read eval mEval) (namedCircleDatum (known ∘ eval) (mKnown.comp mEval))
      (namedCircleDatum (pending ∘ eval) (mPending.comp mEval))
    apply guarded_cases (e := (o i).recognized)
    · have hChoose : Γ ⊓ (o i).recognized ≤ nameChoice =ᴮ namedCircleDatum (known ∘ eval) (mKnown.comp mEval) :=
        (inf_le_right.trans_eq (hR i).symm).trans (chooseCircleName_true _ _ _)
      exact bSet.bv_trans (inf_le_right.trans (chooseCircleName_true _ _ _))
        (bSet.bv_trans hKnown (bSet.bv_trans (bSet.bv_symm hChoose) (le_top.trans hSelect)))
    · have hChoose : Γ ⊓ (o i).recognizedᶜ ≤ nameChoice =ᴮ namedCircleDatum (pending ∘ eval) (mPending.comp mEval) :=
        (inf_le_right.trans_eq (congrArg Compl.compl (hR i).symm)).trans (chooseCircleName_false _ _ _)
      exact bSet.bv_trans (inf_le_right.trans (chooseCircleName_false _ _ _))
        (bSet.bv_trans (inf_le_left.trans hPend) (bSet.bv_trans (bSet.bv_symm hChoose) (le_top.trans hSelect)))
  have hD (j : Fin n) : (D i j).PointsTyped Γ :=
    ⟨le_top.trans (namedCircleParam_mem _ (measurable_snd.comp (measurable_fst.comp ((hd i j).comp mEval)))),
      le_top.trans (namedCircleParam_mem _ (measurable_snd.comp (measurable_snd.comp ((hd i j).comp mEval))))⟩
  have ht : Γ ≤ recoveredName ∈ᴮ fullCircleTargetCarrier Coordinates := prefixRecoveredTarget_mem_full _ _ _ _
    (namedCircleSignalOfRecords_typed hD (le_top.trans (prefixZeroParam_mem Coordinates)))
    (circleTargetName_mem_full false (le_top.trans (prefixZeroParam_mem Coordinates)))
  have hp := fullCircleLabelName_reading recoveredName (recovered ∘ eval) x (mRec.comp mEval) hx ht hRec
  have hz : (⊤ : B Coordinates) ≤ prefixDefaultLabel Coordinates =ᴮ namedCircleDatum (fun _ => zeroLabel) measurable_const :=
    bSet.bv_symm (namedCircleDatum_constantTag 0 (fun _ => (0 : G)) measurable_const)
  have hAvail : lifted.read (fun ω => (eval ω,x ω)) (mEval.prodMk hx) = (o i).recognized ⊔ (o i).recorded :=
    (CircleMeasuredGuard.read_union (R i) S eval mEval).trans (congrArg₂ (· ⊔ ·) (hR i) hS)
  exact bSet.bv_trans (chooseCircleName_congr (congrArg (Γ ⊓ ·) hAvail.symm) hp (le_top.trans hz))
    (le_top.trans (lifted.read_datum_select (fun ω => (eval ω,x ω)) (mEval.prodMk hx) predict (fun _ => zeroLabel)
      mPredict measurable_const))

#print axioms sharedPrefixHit_fitted
#print axioms prefixPredictionName_joint_measured

end A4MarkedCircle
