import A4NamedBinaryCompletedNull

/-! The positive-mass part of the product failure event has an actual
probability value in the rectangular training graph. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle A4Probability
open LeanPapers.DirectSums.Risk.MeasurableEventGerm
open Set MeasureTheory Lattice
open scoped ENNReal bSet Flypitch Classical

noncomputable section

namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I
private abbrev Sample (I : Type) := I → ℕ → Bool

def anchorName (I : Type) : Name I :=
  tagged 0 (namedCircleParam (fun _ : Sample I => (0 : G)) measurable_const)

def namedAnchorInputEvent (I : Type) : Name I :=
  let X := markedCircleInputCarrier I
  bSet.subset.mk (u := X) (fun i => X.func i =ᴮ anchorName I)

private def hasOrdinaryTag {I : Type} (x : Name I) : B I := ⨆ y : Name I, x =ᴮ tagged 2 y

private theorem hasOrdinaryTag_ext {I : Type} : bSet.B_ext (@hasOrdinaryTag I) :=
  bSet.B_ext_iSup (h := fun _ => bSet.B_ext_bv_eq_left)

def namedOrdinaryInputEvent (I : Type) : Name I :=
  let X := markedCircleInputCarrier I
  bSet.subset.mk (u := X) (fun i => hasOrdinaryTag (X.func i))

theorem namedAnchorInputEvent_mem {I : Type} (x : Name I) :
    (x ∈ᴮ namedAnchorInputEvent I) = (x ∈ᴮ markedCircleInputCarrier I) ⊓ (x =ᴮ anchorName I) :=
  A4Borel.comprehension_mem_value _ _ bSet.B_ext_bv_eq_left x

theorem namedOrdinaryInputEvent_mem {I : Type} (x : Name I) :
    (x ∈ᴮ namedOrdinaryInputEvent I) = (x ∈ᴮ markedCircleInputCarrier I) ⊓ (⨆ y : Name I, x =ᴮ tagged 2 y) :=
  A4Borel.comprehension_mem_value _ _ hasOrdinaryTag_ext x

theorem anchorInputEvent_mem_reading {I : Type} (g : Sample I → Input) (hg : Measurable g) :
    (namedMarkedCircleInput g hg ∈ᴮ namedAnchorInputEvent I) =
      (ofSet (g ⁻¹' {anchor}) (hg (measurableSet_singleton anchor)) : B I) := by
  unfold namedAnchorInputEvent
  rw [A4Borel.comprehension_mem_value _ _ bSet.B_ext_bv_eq_left,
    top_le_iff.mp (namedMarkedCircleInput_mem g hg),top_inf_eq]
  let u := fun ω => (g ω).1.val
  let v := fun ω => (g ω).2
  have hu : Measurable u := (measurable_of_countable Fin.val).comp (measurable_fst.comp hg)
  have hv : Measurable v := measurable_snd.comp hg
  let hzero : Measurable (fun _ : Sample I => (0 : G)) := measurable_const
  let tag := (tagName u hu =ᴮ bSet.of_nat 0)
  let point := (namedCircleParam v hv =ᴮ namedCircleParam (fun _ => 0) hzero)
  have hpair : (namedMarkedCircleInput g hg =ᴮ anchorName I) = tag ⊓ point := by
    apply le_antisymm
    · have h : (namedMarkedCircleInput g hg =ᴮ anchorName I) ≤
          bSet.pair (tagName u hu) (namedCircleParam v hv) =ᴮ
          bSet.pair (bSet.of_nat 0) (namedCircleParam (fun _ => 0) hzero) := le_rfl
      exact le_inf (bSet.pair_eq_pair_iff.mp h).1 (bSet.pair_eq_pair_iff.mp h).2
    · exact bSet.pair_congr (show tag ⊓ point ≤ tag from inf_le_left)
        (show tag ⊓ point ≤ point from inf_le_right)
  have hTag : tag = (ofSet {ω | u ω = 0} (hu (measurableSet_singleton 0)) : B I) :=
    tagName_eq_checked_nat u hu 0
  have hPoint : point = (ofSet {ω | v ω = 0} (measurableSet_eq_fun hv hzero) : B I) := by
    apply le_antisymm
    · obtain ⟨A,hA,hRep⟩ := point.property
      have h : (ofSet A hA : B I) = point := Subtype.ext hRep
      rw [← h]
      exact (ofSet_le_iff _ _).mpr (namedCircleParam_eq_ae v _ hv hzero hA h.le)
    · exact namedCircleParam_congr v _ hv hzero _ (ae_of_all _ (fun _ h => h))
  rw [hpair,hTag,hPoint,← ofSet_inter]
  apply ofSet_congr _ _ _
  ext ω
  change ((g ω).1.val = 0 ∧ (g ω).2 = 0) ↔ g ω = anchor
  exact ⟨fun h => Prod.ext (Fin.ext h.1) h.2,
    fun h => ⟨congrArg (fun t : Input => t.1.val) h, congrArg Prod.snd h⟩⟩

theorem ordinaryInputEvent_mem_reading {I : Type} (g : Sample I → Input) (hg : Measurable g) :
    (namedMarkedCircleInput g hg ∈ᴮ namedOrdinaryInputEvent I) =
      (ofSet {ω | (g ω).1 = 2} (measurableSet_eq_fun (measurable_fst.comp hg) measurable_const) : B I) := by
  unfold namedOrdinaryInputEvent
  rw [A4Borel.comprehension_mem_value _ _ hasOrdinaryTag_ext,top_le_iff.mp (namedMarkedCircleInput_mem g hg),top_inf_eq]
  let k := fun ω => (g ω).1.val
  let p := namedCircleParam (fun ω => (g ω).2) (measurable_snd.comp hg)
  have hk : Measurable k := (measurable_of_countable Fin.val).comp (measurable_fst.comp hg)
  have hEq : hasOrdinaryTag (namedMarkedCircleInput g hg) = (tagName k hk =ᴮ bSet.of_nat 2) := by
    unfold hasOrdinaryTag
    apply le_antisymm
    · apply iSup_le
      intro y
      exact (bSet.pair_eq_pair_iff.mp (le_rfl : (namedMarkedCircleInput g hg =ᴮ tagged 2 y) ≤ _)).1
    · exact le_iSup_of_le p (bSet.pair_congr le_rfl bSet.bv_refl)
  rw [hEq,tagName_eq_checked_nat]
  apply ofSet_congr _ _ _
  ext ω
  change (g ω).1.val = 2 ↔ (g ω).1 = 2
  exact ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩

private def badTrainingBranch {r : ℕ} (n : ℕ) (largest : Fin r) (a : Option (Fin r)) : Set (ProductTrain r n) :=
  match a with
  | some i => Function.eval i ⁻¹' allAnchors n
  | none => Function.eval largest ⁻¹' exactlyOneCircle n

private theorem badTrainingBranch_measurable {r : ℕ} (n : ℕ) (largest : Fin r) (a : Option (Fin r)) :
    MeasurableSet (badTrainingBranch n largest a) := by
  cases a with
  | none => exact (exactlyOneCircle_measurable n).preimage (measurable_pi_apply largest)
  | some i => exact (MeasurableSet.univ_pi fun _ => measurableSet_singleton anchor).preimage (measurable_pi_apply i)

/-- Some row is all anchors, or the selected largest-constant row records
exactly one ordinary input and otherwise only anchors. -/
def markedCircleBadTrainingSet {r : ℕ} (n : ℕ) (largest : Fin r) : Set (ProductTrain r n) :=
  ⋃ a, badTrainingBranch n largest a

theorem markedCircleBadTrainingSet_measurable {r : ℕ} (n : ℕ) (largest : Fin r) :
    MeasurableSet (markedCircleBadTrainingSet n largest) :=
  MeasurableSet.iUnion (badTrainingBranch_measurable n largest)

theorem markedCircleBadTrainingSet_mass_le {r : ℕ} (n : ℕ) (largest : Fin r) :
    productTrainLaw dyadicWeights r n (markedCircleBadTrainingSet n largest) ≤
      ((n+1 : ℕ) : ℝ≥0∞)*(dyadicWeights.v*dyadicWeights.w^n) + (r : ℝ≥0∞)*dyadicWeights.w^(n+1) := by
  let S := ⋃ i : Fin r, (Function.eval i) ⁻¹' allAnchors n
  have he : markedCircleBadTrainingSet n largest = (Function.eval largest) ⁻¹' exactlyOneCircle n ∪ S := by
    ext x
    constructor
    · rintro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      cases i with
      | none => exact Or.inl hi
      | some i => exact Or.inr (mem_iUnion.mpr ⟨i,hi⟩)
    · rintro (hx | hx)
      · exact mem_iUnion.mpr ⟨none,hx⟩
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨some i,hi⟩
  have hA : ∀ i : Fin r, productTrainLaw dyadicWeights r n ((Function.eval i) ⁻¹' allAnchors n) = dyadicWeights.w^(n+1) := by
    intro i
    have h := measurePreserving_eval (fun _ : Fin r => Measure.pi (fun _ : Fin (n+1) => inputLaw dyadicWeights)) i
    have hMeas : MeasurableSet (allAnchors n) := MeasurableSet.univ_pi fun _ => measurableSet_singleton anchor
    exact (h.measure_preimage hMeas.nullMeasurableSet).trans (allAnchors_probability dyadicWeights n)
  have hOne : productTrainLaw dyadicWeights r n ((Function.eval largest) ⁻¹' exactlyOneCircle n) =
      ((n+1 : ℕ) : ℝ≥0∞)*(dyadicWeights.v*dyadicWeights.w^n) := by
    have h := measurePreserving_eval (fun _ : Fin r => Measure.pi (fun _ : Fin (n+1) => inputLaw dyadicWeights)) largest
    rw [h.measure_preimage (exactlyOneCircle_measurable n).nullMeasurableSet,exactlyOneCircle_probability]
  rw [he]
  refine (measure_union_le _ _).trans (add_le_add hOne.le ?_)
  refine (measure_iUnion_le _).trans_eq ?_
  simp only [hA,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

def badTrainingValue {I : Type} {r : ℕ} (n : ℕ) (largest : Fin r) (z : Name I) : B I :=
  ⨆ a : Option (Fin r), match a with
    | some i => ⨅ k : Fin (n+1), z ∈ᴮ markedCircleProductTrainCellEvent i k (namedAnchorInputEvent I)
    | none => ⨆ k : Fin (n+1), (z ∈ᴮ markedCircleProductTrainCellEvent largest k (namedOrdinaryInputEvent I)) ⊓
        ⨅ l : {l : Fin (n+1) // l ≠ k}, z ∈ᴮ markedCircleProductTrainCellEvent largest l.val (namedAnchorInputEvent I)

private theorem badTrainingValue_ext {I : Type} {r : ℕ} (n : ℕ) (largest : Fin r) :
    bSet.B_ext (badTrainingValue (I := I) n largest) := by
  apply bSet.B_ext_iSup
  intro a
  cases a with
  | some i => exact bSet.B_ext_iInf (h := fun _ => bSet.B_ext_mem_left)
  | none => exact bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_mem_left
      (bSet.B_ext_iInf (h := fun _ => bSet.B_ext_mem_left)))

/-- The actual named bad-training event on the rectangular carrier. -/
def markedCircleBadTrainingEvent (I : Type) {r : ℕ} (n : ℕ) (largest : Fin r) : Name I :=
  let X := markedCircleProductTrainCarrier I r (n+1)
  bSet.subset.mk (u := X) (fun i => badTrainingValue n largest (X.func i))

theorem markedCircleBadTrainingEvent_mem {I : Type} {r : ℕ} (n : ℕ) (largest : Fin r) (z : Name I) :
    (z ∈ᴮ markedCircleBadTrainingEvent I n largest) =
      (z ∈ᴮ markedCircleProductTrainCarrier I r (n+1)) ⊓ badTrainingValue n largest z :=
  A4Borel.comprehension_mem_value _ _ (badTrainingValue_ext n largest) z

set_option maxHeartbeats 1000000 in
theorem badTrainingEvent_mem_reading {I : Type} {r : ℕ} (n : ℕ) (largest : Fin r)
    (g : Sample I → ProductTrain r n) (hg : Measurable g) :
    let x (i : Fin r) (k : Fin (n+1)) := namedMarkedCircleInput (fun ω => g ω i k)
      ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hg))
    (circleTupleName r (fun i => circleTupleName (n+1) (x i)) ∈ᴮ markedCircleBadTrainingEvent I n largest) =
      ofSet (g ⁻¹' markedCircleBadTrainingSet n largest) ((markedCircleBadTrainingSet_measurable n largest).preimage hg) := by
  dsimp only
  let read (i : Fin r) (k : Fin (n+1)) := fun ω => g ω i k
  have hm (i : Fin r) (k : Fin (n+1)) : Measurable (read i k) :=
    (measurable_pi_apply k).comp ((measurable_pi_apply i).comp hg)
  let x (i : Fin r) (k : Fin (n+1)) := namedMarkedCircleInput (read i k) (hm i k)
  let u := circleTupleName r (fun i => circleTupleName (n+1) (x i))
  have hX (i k) : (⊤ : B I) ≤ x i k ∈ᴮ markedCircleInputCarrier I := namedMarkedCircleInput_mem _ _
  have hU : (⊤ : B I) ≤ u ∈ᴮ markedCircleProductTrainCarrier I r (n+1) :=
    circleTupleName_mem _ _ _ (fun i => circleTupleName_mem _ _ _ (hX i))
  let B₀ (i : Fin r) (k : Fin (n+1)) := read i k ⁻¹' ({anchor} : Set Input)
  let B₂ (i : Fin r) (k : Fin (n+1)) := {ω | (read i k ω).1 = 2}
  have h₀ (i k) : MeasurableSet (B₀ i k) := (hm i k) (measurableSet_singleton anchor)
  have h₂ (i k) : MeasurableSet (B₂ i k) := measurableSet_eq_fun (measurable_fst.comp (hm i k)) measurable_const
  have he₀ (i k) : (u ∈ᴮ markedCircleProductTrainCellEvent i k (namedAnchorInputEvent I)) = ofSet (B₀ i k) (h₀ i k) :=
    (markedCircleProductTrainCellEvent_mem_tuple i k _ x hX).trans (anchorInputEvent_mem_reading (read i k) (hm i k))
  have he₂ (i k) : (u ∈ᴮ markedCircleProductTrainCellEvent i k (namedOrdinaryInputEvent I)) = ofSet (B₂ i k) (h₂ i k) :=
    (markedCircleProductTrainCellEvent_mem_tuple i k _ x hX).trans (ordinaryInputEvent_mem_reading (read i k) (hm i k))
  change (u ∈ᴮ markedCircleBadTrainingEvent I n largest) = _
  unfold markedCircleBadTrainingEvent
  rw [A4Borel.comprehension_mem_value _ _ (badTrainingValue_ext n largest),top_le_iff.mp hU,top_inf_eq]
  unfold badTrainingValue markedCircleBadTrainingSet
  let A (a : Option (Fin r)) := g ⁻¹' badTrainingBranch n largest a
  have hA (a : Option (Fin r)) : MeasurableSet (A a) := (badTrainingBranch_measurable n largest a).preimage hg
  have hU' : (ofSet (g ⁻¹' ⋃ a, badTrainingBranch n largest a)
      ((markedCircleBadTrainingSet_measurable n largest).preimage hg) : B I) =
      ⨆ a, ofSet (A a) (hA a) :=
    (ofSet_congr preimage_iUnion _ _).trans (ofSet_iUnion A hA)
  rw [hU']
  apply iSup_congr
  intro a
  cases a with
  | some i =>
    change (⨅ k : Fin (n+1), u ∈ᴮ markedCircleProductTrainCellEvent i k (namedAnchorInputEvent I)) =
      ofSet (A (some i)) (hA (some i))
    refine (iInf_congr (he₀ i)).trans ((ofSet_iInter (B₀ i) (h₀ i)).symm.trans ?_)
    apply ofSet_congr _ _ _
    ext ω
    simp only [A,badTrainingBranch,mem_iInter,B₀,mem_preimage,mem_singleton_iff,allAnchors_mem,Function.eval,read]
  | none =>
    let Other (k : Fin (n+1)) := {l : Fin (n+1) // l ≠ k}
    let F (k : Fin (n+1)) (l : Other k) := B₀ largest l.val
    let hF (k : Fin (n+1)) (l : Other k) : MeasurableSet (F k l) := h₀ largest l.val
    let V (k : Fin (n+1)) := B₂ largest k ∩ ⋂ l, F k l
    have hV (k : Fin (n+1)) : MeasurableSet (V k) :=
      (h₂ largest k).inter (MeasurableSet.iInter (hF k))
    have he (k : Fin (n+1)) : ((u ∈ᴮ markedCircleProductTrainCellEvent largest k (namedOrdinaryInputEvent I)) ⊓
        (⨅ l : Other k, u ∈ᴮ markedCircleProductTrainCellEvent largest l.val (namedAnchorInputEvent I))) =
        ofSet (V k) (hV k) := by
      have hEach (l : Other k) :
          (u ∈ᴮ markedCircleProductTrainCellEvent largest l.val (namedAnchorInputEvent I)) =
          (ofSet (F k l) (hF k l) : B I) := he₀ largest l.val
      have hInter : (⨅ l : Other k, u ∈ᴮ markedCircleProductTrainCellEvent largest l.val (namedAnchorInputEvent I)) =
          (ofSet (⋂ l, F k l) (MeasurableSet.iInter (hF k)) : B I) :=
        (iInf_congr hEach).trans (ofSet_iInter (F k) (hF k)).symm
      rw [he₂,hInter]
      exact (ofSet_inter (h₂ largest k) (MeasurableSet.iInter (hF k))).symm
    change (⨆ k : Fin (n+1), (u ∈ᴮ markedCircleProductTrainCellEvent largest k (namedOrdinaryInputEvent I)) ⊓
        ⨅ l : {l : Fin (n+1) // l ≠ k}, u ∈ᴮ markedCircleProductTrainCellEvent largest l.val (namedAnchorInputEvent I)) =
      ofSet (A none) (hA none)
    refine (iSup_congr he).trans ((ofSet_iUnion V hV).symm.trans ?_)
    apply ofSet_congr _ _ _
    ext ω
    simp only [A,badTrainingBranch,V,F,Other,B₀,B₂,mem_iUnion,mem_inter_iff,mem_iInter,mem_setOf_eq,
      mem_preimage,exactlyOneCircle,singleCircleEvent_mem,Function.eval,mem_singleton_iff,Subtype.forall,read]

/-- The named bad event has the exact native mass in the actual rectangular
probability graph. Its numerical upper bound is `markedCircleBadTrainingSet_mass_le`. -/
theorem markedCircleBadTrainingEvent_probability {I : Type} {r : ℕ} (n : ℕ) (largest : Fin r) :
    (⊤ : B I) ≤ bSet.pair (markedCircleBadTrainingEvent I n largest)
      (measurableRationalCutName (fun _ : Sample I => (productTrainLaw dyadicWeights r n).real
        (markedCircleBadTrainingSet n largest)) measurable_const) ∈ᴮ markedCircleProductTrainProbabilityGraph I r (n+1) := by
  let S := markedCircleBadTrainingEvent I n largest
  let E : Set (Sample I × ProductTrain r n) := Prod.snd ⁻¹' markedCircleBadTrainingSet n largest
  have hE : MeasurableSet E := (markedCircleBadTrainingSet_measurable n largest).preimage measurable_snd
  let d := fairMarkedCircleProductTrain r (n+1)
  have hd := fairMarkedCircleProductTrain_measurePreserving_paper r n
  have hSub : (⊤ : B I) ≤ S ⊆ᴮ markedCircleProductTrainCarrier I r (n+1) := bSet.subset.mk_subset
  have hVal := binaryPushforwardProbabilityGraph_of_native_section (markedCircleProductTrainCarrier I r (n+1))
    (markedCircleProductTrainDecodeGraph I r (n+1)) S (productTrainLaw dyadicWeights r n) d hd E hE hSub (fun f hf => by
      let F : BinaryReading I := ⟨f,hf⟩
      rw [show (measurableBinaryName f hf ∈ᴮ binaryDecoderPreimage (markedCircleProductTrainDecodeGraph I r (n+1)) S) =
        (namedMarkedCircleProductTrainReading r (n+1) F ∈ᴮ S)
        from markedCircleProductTrainPreimage_mem_reading r (n+1) S F]
      exact congrArg (fun a : B I => ⊤ ⊓ a) (badTrainingEvent_mem_reading n largest (d ∘ f) (hd.measurable.comp hf)))
  exact hVal

#print axioms markedCircleBadTrainingSet_mass_le
#print axioms markedCircleBadTrainingEvent_probability

end A4MarkedCircle
