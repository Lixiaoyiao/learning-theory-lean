import A4NamedCircleTrainingCollisionNull
import A4NamedBinaryNullUnions
import A4NamedBooleanChoices
import A4NamedCircleTupleReadings

/-! Local access to the exceptional training cells and their single coded
null union. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle A4Probability A4RationalCovers
open MeasureTheory Lattice
open scoped bSet Flypitch Classical Cardinal

noncomputable section

namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I
private abbrev Sample (I : Type) := I → ℕ → Bool
private abbrev Coordinates := (PSet.card_ex (Cardinal.aleph 2)).Type
private abbrev Index := smallLebesgueCutFamily.type

private theorem anchorName_mem {I : Type} : (⊤ : B I) ≤ anchorName I ∈ᴮ markedCircleInputCarrier I := by
  have hf : Measurable (fun _ : Sample I => (0 : G)) := measurable_const
  exact bSet.mem_congr (namedMarkedCircleInput_constTag (0 : Fin 3) (fun _ => 0) hf) bSet.bv_refl
    (namedMarkedCircleInput_mem (fun _ => ((0 : Fin 3),(0 : G))) (measurable_const.prodMk hf))

private def completeCells {I : Type} {r n : ℕ} (Γ : B I) (a : Fin r → Fin n → Name I) :
    Fin r → Fin n → Name I := fun i j => chooseCircleName Γ (a i j) (anchorName I)

private theorem completeCells_mem {I : Type} {r n : ℕ} {Γ : B I} {a : Fin r → Fin n → Name I}
    (ha : ∀ i j, Γ ≤ a i j ∈ᴮ markedCircleInputCarrier I) (i : Fin r) (j : Fin n) :
    (⊤ : B I) ≤ completeCells Γ a i j ∈ᴮ markedCircleInputCarrier I := by
  refine guarded_cases (e := Γ) ?_ ?_
  · rw [top_inf_eq]
    exact bSet.mem_congr (bSet.bv_symm (chooseCircleName_true _ _ _)) bSet.bv_refl (ha i j)
  · rw [top_inf_eq]
    exact bSet.mem_congr (bSet.bv_symm (chooseCircleName_false _ _ _)) bSet.bv_refl (le_top.trans anchorName_mem)

private theorem completeCells_agree {I : Type} {r n : ℕ} (Γ : B I) (a : Fin r → Fin n → Name I)
    (i : Fin r) (j : Fin n) : Γ ≤ completeCells Γ a i j =ᴮ a i j := chooseCircleName_true _ _ _

theorem markedCircleProductTrainCellEvent_mem_tuple_on {I : Type} {r n : ℕ} {Γ : B I}
    (i : Fin r) (j : Fin n) (S : Name I) (a : Fin r → Fin n → Name I)
    (ha : ∀ i j, Γ ≤ a i j ∈ᴮ markedCircleInputCarrier I) :
    GuardAgreement Γ (circleTupleName r (fun k => circleTupleName n (a k)) ∈ᴮ markedCircleProductTrainCellEvent i j S)
      (a i j ∈ᴮ S) := by
  let a' := completeCells Γ a
  have hq : Γ ≤ circleTupleName r (fun k => circleTupleName n (a' k)) =ᴮ
      circleTupleName r (fun k => circleTupleName n (a k)) :=
    circleTupleName_congr r _ _ (fun k => circleTupleName_congr n _ _ (completeCells_agree Γ a k))
  have hA := GuardAgreement.of_ext (bSet.bv_symm hq)
    (bSet.B_ext_mem_left (y := markedCircleProductTrainCellEvent i j S))
  have hB := markedCircleProductTrainCellEvent_mem_tuple i j S a' (completeCells_mem ha)
  have hC := GuardAgreement.of_ext (completeCells_agree Γ a i j) (bSet.B_ext_mem_left (y := S))
  exact hA.trans ((congrArg (fun v : B I => Γ ⊓ v) hB).trans hC)

theorem markedCircleSameOrdinaryTrainEvent_mem_tuple_on {I : Type} {r n : ℕ} {Γ : B I}
    (i : Fin r) (j k : Fin n) (a : Fin r → Fin n → Name I)
    (ha : ∀ i j, Γ ≤ a i j ∈ᴮ markedCircleInputCarrier I) :
    GuardAgreement Γ (circleTupleName r (fun l => circleTupleName n (a l)) ∈ᴮ markedCircleSameOrdinaryTrainEvent i j k)
      (⨆ p : Name I, (a i j =ᴮ tagged 2 p) ⊓ (a i k =ᴮ tagged 2 p)) := by
  let a' := completeCells Γ a
  have hq : Γ ≤ circleTupleName r (fun l => circleTupleName n (a' l)) =ᴮ
      circleTupleName r (fun l => circleTupleName n (a l)) :=
    circleTupleName_congr r _ _ (fun l => circleTupleName_congr n _ _ (completeCells_agree Γ a l))
  have hA := GuardAgreement.of_ext (bSet.bv_symm hq)
    (bSet.B_ext_mem_left (y := markedCircleSameOrdinaryTrainEvent i j k))
  have hB := markedCircleSameOrdinaryTrainEvent_mem_tuple i j k a' (completeCells_mem ha)
  have hC : GuardAgreement Γ (⨆ p : Name I, (a' i j =ᴮ tagged 2 p) ⊓ (a' i k =ᴮ tagged 2 p))
      (⨆ p : Name I, (a i j =ᴮ tagged 2 p) ⊓ (a i k =ᴮ tagged 2 p)) := by
    unfold GuardAgreement
    simp only [inf_iSup_eq']
    apply iSup_congr
    intro p
    exact (GuardAgreement.name_eq (completeCells_agree Γ a i j) (bSet.bv_refl (x := tagged 2 p))).inf
      (GuardAgreement.name_eq (completeCells_agree Γ a i k) (bSet.bv_refl (x := tagged 2 p)))
  exact hA.trans ((congrArg (fun v : B I => Γ ⊓ v) hB).trans hC)

abbrev TrainCell (r n : ℕ) := Fin r × Fin (n+1)
abbrev TrainPair (r n : ℕ) := Fin r × {jk : Fin (n+1) × Fin (n+1) // jk.1 ≠ jk.2}

def basicTrainException {I : Type} {r n : ℕ} : TrainCell r n ⊕ TrainPair r n → Name I
  | .inl p => markedCircleProductTrainCellEvent p.1 p.2 (namedUnsupportedInputEvent I)
  | .inr p => markedCircleSameOrdinaryTrainEvent p.1 p.2.val.1 p.2.val.2

/-- One coded training null set handles all unsupported cells and
coincident ordinary observations in distinct slots of any row. -/
theorem basicTrainException_union_mem_nullFamily {I : Type} (r n : ℕ) :
    (⊤ : B I) ≤ namedFamilyUnion (basicTrainException (I := I) (r := r) (n := n)) ∈ᴮ
      binaryPushforwardNullFamily (markedCircleProductTrainCarrier I r (n+1))
        (markedCircleProductTrainDecodeGraph I r (n+1)) := by
  apply binaryPushforwardNullFamily_countableUnion
  rintro (p | p)
  · exact unsupportedInputTrainCell_mem_nullFamily p.1 p.2
  · exact sameOrdinaryTrainEvent_mem_nullFamily p.1 p.2.val.1 p.2.val.2 p.2.property

/-- The finite union of the support and coincidence exceptions and every
translated-label hit into the specified small prefix. -/
def prefixTrainException {r n : ℕ} (j : Index) (shift : Fin r → Name Coordinates) :
    (TrainCell r n ⊕ TrainPair r n) ⊕ TrainCell r n → Name Coordinates
  | .inl p => basicTrainException p
  | .inr p => markedCircleProductTrainCellEvent p.1 p.2 (translatedPrefixHitEvent j (shift p.1))

theorem prefixTrainException_union_mem_nullFamily {r n : ℕ} (j : Index) (shift : Fin r → Name Coordinates)
    {Γ : B Coordinates} (hShift : ∀ i, Γ ≤ shift i ∈ᴮ circleParamSpace Coordinates) :
    Γ ≤ namedFamilyUnion (prefixTrainException (n := n) j shift) ∈ᴮ
      binaryPushforwardNullFamily (markedCircleProductTrainCarrier Coordinates r (n+1))
        (markedCircleProductTrainDecodeGraph Coordinates r (n+1)) := by
  apply binaryPushforwardNullFamily_countableUnion
  rintro ((p | p) | p)
  · exact le_top.trans (unsupportedInputTrainCell_mem_nullFamily p.1 p.2)
  · exact le_top.trans (sameOrdinaryTrainEvent_mem_nullFamily p.1 p.2.val.1 p.2.val.2 p.2.property)
  · exact translatedPrefixHitTrainCell_mem_nullFamily p.1 p.2 j (shift p.1) (hShift p.1)

#print axioms markedCircleProductTrainCellEvent_mem_tuple_on
#print axioms markedCircleSameOrdinaryTrainEvent_mem_tuple_on
#print axioms prefixTrainException_union_mem_nullFamily

end A4MarkedCircle
