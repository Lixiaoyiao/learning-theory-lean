import A4CodedNullSigmaIdeal

/-! The all-precisions cylinder-cover definition of outer nullity, interpreted internally. -/

open LeanPapers.DirectSums.Risk Lattice
open scoped bSet Flypitch ENNReal

noncomputable section

namespace A4CodedNull

private abbrev Algebra (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := bSet (Algebra I)

private def nameOfBits {I : Type} (bits : ℕ → Algebra I) : Name I :=
  bSet.set_of_indicator (u := bSet.omega) (fun j => bits j.down)

private theorem nameOfBits_bit {I : Type} (bits : ℕ → Algebra I) (n : ℕ) :
    (bSet.of_nat n ∈ᴮ nameOfBits bits) = bits n := by
  rw [bSet.mem_unfold]
  change (⨆ j : ULift ℕ, bits j.down ⊓ (bSet.of_nat n =ᴮ (bSet.of_nat j.down : Name I))) = _
  apply le_antisymm
  · apply iSup_le
    intro j
    by_cases h : j.down = n
    · rw [h]
      exact inf_le_left
    · rw [bSet.check_bv_eq_bot_of_not_equiv (PSet.ofNat_inj (Ne.symm h)),inf_bot_eq]
      exact bot_le
  · exact le_iSup_of_le (ULift.up n) (le_inf le_rfl bSet.bv_refl)

private def budgetValue {I : Type} (k : ℕ) (row : Name I) : Algebra I :=
  ⨅ F : Finset (List Bool), if (1/2:ℝ≥0∞)^k < binaryCoverCost F then
    (⨅ p : F, bSet.of_nat (binaryCoverBitIndex k p.val) ∈ᴮ row)ᶜ else ⊤

private def rowCoverValue {I : Type} (k : ℕ) (row z : Name I) : Algebra I :=
  ⨆ p : List Bool, (bSet.of_nat (binaryCoverBitIndex k p) ∈ᴮ row) ⊓
    binaryWordValue (fun n => bSet.of_nat n ∈ᴮ z) p

private def smallRowValue {I : Type} (k : ℕ) (T row : Name I) : Algebra I :=
  budgetValue k row ⊓ ⨅ z : Name I, (z ∈ᴮ T) ⟹ rowCoverValue k row z

private theorem smallRowValue_ext {I : Type} (k : ℕ) (T : Name I) : bSet.B_ext (smallRowValue k T) := by
  have hBudget : bSet.B_ext (budgetValue (I := I) k) := by
    unfold budgetValue
    apply bSet.B_ext_iInf
    intro F
    by_cases he : (1/2:ℝ≥0∞)^k < binaryCoverCost F
    · simp only [he,if_true]
      exact bSet.B_ext_neg (h := bSet.B_ext_iInf (h := fun _ => bSet.B_ext_mem_right))
    · simp only [he,if_false]
      exact bSet.B_ext_const
  have hCover (z : Name I) : bSet.B_ext (fun c => rowCoverValue k c z) :=
    bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_mem_right bSet.B_ext_const)
  exact bSet.B_ext_inf hBudget (bSet.B_ext_iInf (h := fun z =>
    bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := hCover z)))

private def combineRows {I : Type} (rows : ℕ → Name I) : Name I :=
  nameOfBits (fun j => match Encodable.decode (α := ℕ × List Bool) j with
    | none => ⊥
    | some (k,_) => bSet.of_nat j ∈ᴮ rows k)

private theorem combineRows_bit {I : Type} (rows : ℕ → Name I) (k : ℕ) (p : List Bool) :
    (bSet.of_nat (binaryCoverBitIndex k p) ∈ᴮ combineRows rows) =
      (bSet.of_nat (binaryCoverBitIndex k p) ∈ᴮ rows k) := by
  simp only [combineRows,nameOfBits_bit,binaryCoverBitIndex,Encodable.encodek]

private theorem combineRows_budget {I : Type} (rows : ℕ → Name I) (k : ℕ) :
    budgetValue k (combineRows rows) = budgetValue k (rows k) := by
  unfold budgetValue
  simp only [combineRows_bit]

private theorem combineRows_coverage {I : Type} (rows : ℕ → Name I) (k : ℕ) (z : Name I) :
    rowCoverValue k (combineRows rows) z = rowCoverValue k (rows k) z := by
  unfold rowCoverValue
  simp only [combineRows_bit]

private theorem le_all_ground_precisions {I : Type} {Γ : Algebra I} (T : Name I) :
    Γ ≤ randomCodedNull T ↔ Γ ≤ ⨅ k : ℕ, ⨆ row : Name I, smallRowValue k T row := by
  constructor
  · intro h
    apply h.trans
    apply iSup_le
    intro c
    apply le_iInf
    intro k
    apply le_iSup_of_le c
    apply le_inf
    · exact inf_le_left.trans (iInf_le _ k)
    · apply le_iInf
      intro z
      rw [← deduction]
      have hT := (show (randomNullCodeValid c ⊓ (⨅ z : Name I, (z ∈ᴮ T) ⟹ randomNullCodeCovers c z)) ≤
        (z ∈ᴮ T) ⟹ randomNullCodeCovers c z from inf_le_right.trans (iInf_le _ z))
      exact ((le_inf (inf_le_left.trans hT) inf_le_right).trans bv_imp_elim).trans (iInf_le _ k)
  · intro h
    choose rows hRow using fun k => bSet.exists_convert (h.trans (iInf_le _ k)) (smallRowValue_ext k T)
    let c := combineRows rows
    refine le_iSup_of_le c (le_inf ?_ ?_)
    · change Γ ≤ ⨅ k : ℕ, budgetValue k c
      apply le_iInf
      intro k
      rw [show budgetValue k c = budgetValue k (rows k) from combineRows_budget rows k]
      exact (hRow k).trans inf_le_left
    · apply le_iInf
      intro z
      rw [← deduction]
      change Γ ⊓ (z ∈ᴮ T) ≤ ⨅ k : ℕ, rowCoverValue k c z
      apply le_iInf
      intro k
      rw [show rowCoverValue k c z = rowCoverValue k (rows k) z from combineRows_coverage rows k z]
      exact (le_inf (inf_le_left.trans (((hRow k).trans inf_le_right).trans (iInf_le _ z))) inf_le_right).trans bv_imp_elim

/-- For a named precision, truth is assembled along all the numeral values
this name can take. -/
def cylinderCoverAtPrecision {I : Type} (T n : Name I) : Algebra I :=
  ⨆ k : ℕ, (n =ᴮ bSet.of_nat k) ⊓ ⨆ row : Name I, smallRowValue k T row

private theorem cylinderCoverAtPrecision_ext {I : Type} (T : Name I) : bSet.B_ext (cylinderCoverAtPrecision T) :=
  bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_bv_eq_left bSet.B_ext_const)

private theorem cylinderCoverAtPrecision_nat {I : Type} (T : Name I) (n : ℕ) :
    cylinderCoverAtPrecision T (bSet.of_nat n) = ⨆ row : Name I, smallRowValue n T row := by
  unfold cylinderCoverAtPrecision
  apply le_antisymm
  · apply iSup_le
    intro k
    by_cases h : n = k
    · rw [← h]
      exact inf_le_right
    · rw [bSet.check_bv_eq_bot_of_not_equiv (PSet.ofNat_inj h),bot_inf_eq]
      exact bot_le
  · apply le_iSup_of_le n
    exact le_inf (le_top.trans bSet.bv_refl) le_rfl

/-- A named set is coded null exactly when it has a cylinder cover of
arbitrarily small dyadic budget, with a freshly quantified cover at each
precision. The precisions here range over the model's own natural numbers. -/
theorem randomCodedNull_eq_internal_outer_cover {I : Type} (T : Name I) :
    randomCodedNull T = ⨅ n : Name I, (n ∈ᴮ bSet.omega) ⟹ cylinderCoverAtPrecision T n := by
  refine Eq.trans ?_ (bSet.bounded_forall (v := (bSet.omega : Name I))
    (ϕ := cylinderCoverAtPrecision T) (h_congr := cylinderCoverAtPrecision_ext T))
  simp only [bSet.omega_bval,bSet.omega_func,top_imp,cylinderCoverAtPrecision_nat]
  have he : (⨅ n : (bSet.omega : Name I).type, ⨆ row : Name I, smallRowValue n.down T row) =
      (⨅ n : ℕ, ⨆ row : Name I, smallRowValue n T row) := by
    exact le_antisymm (le_iInf fun n => iInf_le _ (ULift.up n)) (le_iInf fun n => iInf_le _ n.down)
  exact (le_antisymm ((le_all_ground_precisions T).mp le_rfl) ((le_all_ground_precisions T).mpr le_rfl)).trans he.symm

#print axioms randomCodedNull_eq_internal_outer_cover

end A4CodedNull
