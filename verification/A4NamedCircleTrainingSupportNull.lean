import A4NamedCircleProductUpperMass

/-! Null training exceptions for inputs outside the marked support. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle A4Probability
open LeanPapers.DirectSums.Risk.MeasurableEventGerm
open Set MeasureTheory Lattice
open scoped ENNReal bSet Flypitch Classical

noncomputable section

namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I
private abbrev Sample (I : Type) := I → ℕ → Bool

/-- Transfer the nullity of a native measurable training event to the
actual coded training null family, using its named membership on every
measurable binary reading. -/
theorem markedCircleTrainNullFamily_of_native_event {I : Type} {r n : ℕ} (S : Name I)
    (E : Set (Fin r → Fin n → Input)) (hE : MeasurableSet E) (hNull : markedCircleProductTrainLaw r n E = 0)
    (hSub : (⊤ : B I) ≤ S ⊆ᴮ markedCircleProductTrainCarrier I r n)
    (hRead : ∀ F : BinaryReading I, (namedMarkedCircleProductTrainReading r n F ∈ᴮ S) =
      ofSet ((fairMarkedCircleProductTrain r n ∘ F.val) ⁻¹' E)
        (hE.preimage ((fairMarkedCircleProductTrain_measurePreserving r n).measurable.comp F.property))) :
    (⊤ : B I) ≤ S ∈ᴮ binaryPushforwardNullFamily (markedCircleProductTrainCarrier I r n)
      (markedCircleProductTrainDecodeGraph I r n) := by
  let Z : Set (Sample I × (Fin r → Fin n → Input)) := Prod.snd ⁻¹' E
  have hZ : MeasurableSet Z := hE.preimage measurable_snd
  let d := fairMarkedCircleProductTrain r n
  let μ := markedCircleProductTrainLaw r n
  have hPush := binaryPushforwardProbabilityGraph_of_native_section (markedCircleProductTrainCarrier I r n)
    (markedCircleProductTrainDecodeGraph I r n) S μ d (fairMarkedCircleProductTrain_measurePreserving r n)
    Z hZ hSub (fun f hf => by
      let F : BinaryReading I := ⟨f,hf⟩
      rw [show (measurableBinaryName f hf ∈ᴮ binaryDecoderPreimage (markedCircleProductTrainDecodeGraph I r n) S) =
        (namedMarkedCircleProductTrainReading r n F ∈ᴮ S) from markedCircleProductTrainPreimage_mem_reading r n S F]
      exact congrArg (fun a : B I => ⊤ ⊓ a) (hRead F))
  have hReal : (fun ω : Sample I => μ.real (Prod.mk ω ⁻¹' Z)) = fun _ => (0 : ℝ) := by
    funext ω
    change μ.real E = 0
    simp only [measureReal_def,μ,hNull,ENNReal.toReal_zero]
  have hCut : measurableRationalCutName (fun ω : Sample I => μ.real (Prod.mk ω ⁻¹' Z))
      (measurable_measure_prodMk_left hZ).ennreal_toReal =
        measurableRationalCutName (fun _ : Sample I => (0 : ℝ)) measurable_const := by
    congr 1
  apply binaryPushforwardNullFamily_mem_of_probability_zero
  exact hPush.trans_eq (congrArg (fun p => bSet.pair S p ∈ᴮ markedCircleProductTrainProbabilityGraph I r n) hCut)

private def markerInputValue {I : Type} (x : Name I) : B I :=
  ⨆ y : Name I, x =ᴮ tagged 1 y

private theorem markerInputValue_ext {I : Type} : bSet.B_ext (@markerInputValue I) :=
  bSet.B_ext_iSup (h := fun _ => bSet.B_ext_bv_eq_left)

private theorem markerInputValue_reading {I : Type} (g : Sample I → Input) (hg : Measurable g) :
    markerInputValue (namedMarkedCircleInput g hg) =
      (ofSet {ω | (g ω).1 = 1} (measurableSet_eq_fun (measurable_fst.comp hg) measurable_const) : B I) := by
  let k := fun ω => (g ω).1.val
  let p := namedCircleParam (fun ω => (g ω).2) (measurable_snd.comp hg)
  have hk : Measurable k := (measurable_of_countable Fin.val).comp (measurable_fst.comp hg)
  have hEq : markerInputValue (namedMarkedCircleInput g hg) = (tagName k hk =ᴮ bSet.of_nat 1) := by
    unfold markerInputValue
    apply le_antisymm
    · apply iSup_le
      intro y
      exact (bSet.pair_eq_pair_iff.mp (le_rfl : (namedMarkedCircleInput g hg =ᴮ tagged 1 y) ≤ _)).1
    · exact le_iSup_of_le p (bSet.pair_congr le_rfl bSet.bv_refl)
  rw [hEq, tagName_eq_checked_nat]
  apply ofSet_congr _ _ _
  ext ω
  change (g ω).1.val = 1 ↔ (g ω).1 = 1
  exact ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩

private def unsupportedInputValue {I : Type} (x : Name I) : B I :=
  ((x ∈ᴮ namedAnchorInputEvent I)ᶜ ⊓ (markerInputValue x)ᶜ) ⊓ (x ∈ᴮ namedOrdinaryInputEvent I)ᶜ

private theorem unsupportedInputValue_ext {I : Type} : bSet.B_ext (@unsupportedInputValue I) :=
  bSet.B_ext_inf (bSet.B_ext_inf (bSet.B_ext_neg (h := bSet.B_ext_mem_left))
    (bSet.B_ext_neg (h := markerInputValue_ext))) (bSet.B_ext_neg (h := bSet.B_ext_mem_left))

/-- A single input is exceptional if it is neither the anchor nor marked
as a marker or ordinary input. -/
def namedUnsupportedInputEvent (I : Type) : Name I :=
  let X := markedCircleInputCarrier I
  bSet.subset.mk (u := X) (fun i => unsupportedInputValue (X.func i))

theorem namedUnsupportedInputEvent_mem {I : Type} (x : Name I) :
    (x ∈ᴮ namedUnsupportedInputEvent I) = (x ∈ᴮ markedCircleInputCarrier I) ⊓
      (((x ∈ᴮ namedAnchorInputEvent I)ᶜ ⊓ (⨆ y : Name I, x =ᴮ tagged 1 y)ᶜ) ⊓
        (x ∈ᴮ namedOrdinaryInputEvent I)ᶜ) :=
  A4Borel.comprehension_mem_value _ _ unsupportedInputValue_ext x

private def unsupportedInputSet : Set Input := (({anchor} : Set Input)ᶜ ∩ {x | x.1 = 1}ᶜ) ∩ {x | x.1 = 2}ᶜ

private theorem unsupportedInputSet_measurable : MeasurableSet unsupportedInputSet :=
  ((measurableSet_singleton anchor).compl.inter
    (measurableSet_eq_fun measurable_fst measurable_const).compl).inter
    (measurableSet_eq_fun measurable_fst measurable_const).compl

private theorem unsupportedInputSet_null : inputLaw dyadicWeights unsupportedInputSet = 0 := by
  have h : unsupportedInputSet = {x | ¬ (x = anchor ∨ x.1 = 1 ∨ x.1 = 2)} := by
    ext x
    simp only [unsupportedInputSet,mem_inter_iff,mem_compl_iff,mem_singleton_iff,mem_setOf_eq,not_or,and_assoc]
  rw [h]
  exact ae_iff.mp (inputLaw_cases_ae dyadicWeights)

private theorem namedUnsupportedInputEvent_mem_reading {I : Type} (g : Sample I → Input) (hg : Measurable g) :
    (namedMarkedCircleInput g hg ∈ᴮ namedUnsupportedInputEvent I) =
      ofSet (g ⁻¹' unsupportedInputSet) (unsupportedInputSet_measurable.preimage hg) := by
  rw [namedUnsupportedInputEvent_mem, top_le_iff.mp (namedMarkedCircleInput_mem g hg),top_inf_eq]
  change ((((namedMarkedCircleInput g hg ∈ᴮ namedAnchorInputEvent I)ᶜ) ⊓
    (markerInputValue (namedMarkedCircleInput g hg))ᶜ) ⊓
      (namedMarkedCircleInput g hg ∈ᴮ namedOrdinaryInputEvent I)ᶜ) = _
  rw [anchorInputEvent_mem_reading g hg, markerInputValue_reading g hg, ordinaryInputEvent_mem_reading g hg]
  simp only [← ofSet_compl, ← ofSet_inter]
  rfl

/-- The actual input tag/support exception in any training cell is in the
completed train graph's coded exceptional family. -/
theorem unsupportedInputTrainCell_mem_nullFamily {I : Type} {r n : ℕ} (i : Fin r) (k : Fin n) :
    (⊤ : B I) ≤ markedCircleProductTrainCellEvent i k (namedUnsupportedInputEvent I) ∈ᴮ
      binaryPushforwardNullFamily (markedCircleProductTrainCarrier I r n)
        (markedCircleProductTrainDecodeGraph I r n) := by
  let cell (x : Fin r → Fin n → Input) := x i k
  have hCell : MeasurePreserving cell (markedCircleProductTrainLaw r n) (inputLaw dyadicWeights) :=
    (measurePreserving_eval (fun _ : Fin n => inputLaw dyadicWeights) k).comp
      (measurePreserving_eval (fun _ : Fin r => Measure.pi (fun _ : Fin n => inputLaw dyadicWeights)) i)
  refine markedCircleTrainNullFamily_of_native_event _ (cell ⁻¹' unsupportedInputSet)
    (unsupportedInputSet_measurable.preimage hCell.measurable)
    ((hCell.measure_preimage unsupportedInputSet_measurable.nullMeasurableSet).trans unsupportedInputSet_null)
    bSet.subset.mk_subset ?_
  intro F
  let g (j : Fin r) (l : Fin n) := fun ω => fairMarkedCircleProductTrain r n (F.val ω) j l
  have hg (j l) : Measurable (g j l) :=
    (measurable_pi_apply l).comp ((measurable_pi_apply j).comp
      ((fairMarkedCircleProductTrain_measurePreserving r n).measurable.comp F.property))
  let a (j l) := namedMarkedCircleInput (g j l) (hg j l)
  have ha (j l) := namedMarkedCircleInput_mem (g j l) (hg j l)
  exact (markedCircleProductTrainCellEvent_mem_tuple i k _ a ha).trans
    (namedUnsupportedInputEvent_mem_reading (g i k) (hg i k))

#print axioms markedCircleTrainNullFamily_of_native_event
#print axioms unsupportedInputTrainCell_mem_nullFamily

end A4MarkedCircle
