import A4NamedCircleProductProbabilityPrefixNull

/-! The translated-prefix null event pulled back to an actual coordinate of
the rectangular training probability law. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle A4Probability A4RationalCovers
open MeasureTheory Set Lattice
open scoped bSet Flypitch Classical Cardinal

noncomputable section

namespace A4MarkedCircle

private abbrev Algebra (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I
private abbrev Coordinates := (PSet.card_ex (Cardinal.aleph 2)).Type
private abbrev Sample := Coordinates → ℕ → Bool
private abbrev Index := smallLebesgueCutFamily.type

private def trainCellValue {I : Type} {r n : ℕ} (i : Fin r) (k : Fin n) (S z : Name I) : Algebra I :=
  ⨆ rows : Fin r → Name I, ⨆ entries : Fin n → Name I,
    ((z =ᴮ circleTupleName r rows) ⊓ (rows i =ᴮ circleTupleName n entries)) ⊓ (entries k ∈ᴮ S)

private theorem trainCellValue_ext {I : Type} {r n : ℕ} (i : Fin r) (k : Fin n) (S : Name I) :
    bSet.B_ext (trainCellValue i k S) :=
  bSet.B_ext_iSup (h := fun _ => bSet.B_ext_iSup (h := fun _ =>
    bSet.B_ext_inf (bSet.B_ext_inf bSet.B_ext_bv_eq_left bSet.B_ext_const) bSet.B_ext_const))

/-- The named inverse image of an input event at one task and training draw. -/
def markedCircleProductTrainCellEvent {I : Type} {r n : ℕ} (i : Fin r) (k : Fin n) (S : Name I) : Name I :=
  let X := markedCircleProductTrainCarrier I r n
  bSet.subset.mk (u := X) (fun j => trainCellValue i k S (X.func j))

theorem markedCircleProductTrainCellEvent_mem_tuple {I : Type} {r n : ℕ} (i : Fin r) (k : Fin n) (S : Name I)
    (a : Fin r → Fin n → Name I) (ha : ∀ i j, (⊤ : Algebra I) ≤ a i j ∈ᴮ markedCircleInputCarrier I) :
    (circleTupleName r (fun j => circleTupleName n (a j)) ∈ᴮ markedCircleProductTrainCellEvent i k S) =
      (a i k ∈ᴮ S) := by
  let rows := fun j => circleTupleName n (a j)
  let u := circleTupleName r rows
  have hU : (⊤ : Algebra I) ≤ u ∈ᴮ markedCircleProductTrainCarrier I r n :=
    circleTupleName_mem _ _ _ (fun j => circleTupleName_mem _ _ _ (ha j))
  change (u ∈ᴮ markedCircleProductTrainCellEvent i k S) = _
  unfold markedCircleProductTrainCellEvent
  rw [A4Borel.comprehension_mem_value _ _ (trainCellValue_ext i k S),top_le_iff.mp hU,top_inf_eq]
  unfold trainCellValue
  apply le_antisymm
  · apply iSup_le
    intro ts
    apply iSup_le
    intro xs
    let Δ := ((u =ᴮ circleTupleName r ts) ⊓ (ts i =ᴮ circleTupleName n xs)) ⊓ (xs k ∈ᴮ S)
    have hRow : Δ ≤ rows i =ᴮ ts i :=
      namedCircleTuple_entry_eq r rows ts (inf_le_left.trans inf_le_left) i
    have hCol : Δ ≤ a i k =ᴮ xs k := namedCircleTuple_entry_eq n (a i) xs
      (bSet.bv_trans hRow (inf_le_left.trans inf_le_right)) k
    exact bSet.mem_congr (bSet.bv_symm hCol) bSet.bv_refl inf_le_right
  · exact le_iSup_of_le rows (le_iSup_of_le (a i) (le_inf (le_inf bSet.bv_refl bSet.bv_refl) le_rfl))

/-- Under the given shift condition, the ordinary-label hit at any task and
training coordinate has zero probability in the actual rectangular graph. -/
theorem translatedPrefixHitTrainCell_probability_zero {r n : ℕ} (i : Fin r) (k : Fin n)
    (j : Index) (shift : Name Coordinates) {Γ : Algebra Coordinates}
    (hShift : Γ ≤ shift ∈ᴮ circleParamSpace Coordinates) :
    Γ ≤ bSet.pair (markedCircleProductTrainCellEvent i k (translatedPrefixHitEvent j shift))
      (measurableRationalCutName (fun _ : Sample => (0 : ℝ)) measurable_const) ∈ᴮ
        markedCircleProductTrainProbabilityGraph Coordinates r n := by
  obtain ⟨E,hE,hNull,hRead⟩ := exists_translatedPrefixHit_representation j shift hShift
  let cell (x : Fin r → Fin n → Input) := x i k
  let D := markedCircleProductTrainLaw r n
  have hCell : MeasurePreserving cell D (inputLaw dyadicWeights) :=
    (measurePreserving_eval (fun _ : Fin n => inputLaw dyadicWeights) k).comp
      (measurePreserving_eval (fun _ : Fin r => Measure.pi (fun _ : Fin n => inputLaw dyadicWeights)) i)
  let E' := (fun p : Sample × (Fin r → Fin n → Input) => (p.1,cell p.2)) ⁻¹' E
  have hE' : MeasurableSet E' := hE.preimage (measurable_fst.prodMk (hCell.measurable.comp measurable_snd))
  have hNull' (ω : Sample) : D (Prod.mk ω ⁻¹' E') = 0 := by
    have hSec : MeasurableSet (Prod.mk ω ⁻¹' E) := hE.preimage (measurable_const.prodMk measurable_id)
    change D (cell ⁻¹' (Prod.mk ω ⁻¹' E)) = 0
    rw [← Measure.map_apply hCell.measurable hSec,hCell.map_eq,hNull]
  let S := markedCircleProductTrainCellEvent i k (translatedPrefixHitEvent j shift)
  let out := fairMarkedCircleProductTrain r n
  have hOut := fairMarkedCircleProductTrain_measurePreserving r n
  have hSub : Γ ≤ S ⊆ᴮ markedCircleProductTrainCarrier Coordinates r n := bSet.subset.mk_subset
  have hVal := binaryPushforwardProbabilityGraph_of_native_section (markedCircleProductTrainCarrier Coordinates r n)
    (markedCircleProductTrainDecodeGraph Coordinates r n) S D out hOut E' hE' hSub (fun f hf => by
      let F : BinaryReading Coordinates := ⟨f,hf⟩
      rw [show (measurableBinaryName f hf ∈ᴮ binaryDecoderPreimage (markedCircleProductTrainDecodeGraph Coordinates r n) S) =
        (namedMarkedCircleProductTrainReading r n F ∈ᴮ S) from markedCircleProductTrainPreimage_mem_reading r n S F]
      let step (p : Fin r) (q : Fin n) := fun ω => out (f ω) p q
      have hm (p : Fin r) (q : Fin n) : Measurable (step p q) :=
        (measurable_pi_apply q).comp ((measurable_pi_apply p).comp (hOut.measurable.comp hf))
      let a (p : Fin r) (q : Fin n) := namedMarkedCircleInput (step p q) (hm p q)
      have ha (p : Fin r) (q : Fin n) : (⊤ : Algebra Coordinates) ≤ a p q ∈ᴮ markedCircleInputCarrier Coordinates :=
        namedMarkedCircleInput_mem _ _
      rw [show (namedMarkedCircleProductTrainReading r n F ∈ᴮ S) = (a i k ∈ᴮ translatedPrefixHitEvent j shift)
        from markedCircleProductTrainCellEvent_mem_tuple i k _ a ha]
      exact hRead (step i k) (hm i k))
  have hZero : (fun ω : Sample => D.real (Prod.mk ω ⁻¹' E')) = fun _ => (0 : ℝ) := by
    funext ω
    simp only [measureReal_def,hNull',ENNReal.toReal_zero]
  have hCut : measurableRationalCutName (fun ω : Sample => D.real (Prod.mk ω ⁻¹' E'))
      (measurable_measure_prodMk_left hE').ennreal_toReal = measurableRationalCutName
        (fun _ : Sample => (0 : ℝ)) measurable_const := by
    congr 1
  exact hVal.trans_eq (congrArg (fun p => bSet.pair S p ∈ᴮ markedCircleProductTrainProbabilityGraph Coordinates r n) hCut)

#print axioms markedCircleProductTrainCellEvent_mem_tuple
#print axioms translatedPrefixHitTrainCell_probability_zero

end A4MarkedCircle
