import A4NamedCircleRiskData
import A4NamedGridArithmetic

/-! A trace for the actual finite grid, built from the measured cell masses. -/

open LeanPapers.DirectSums.Risk
open LeanPapers.DirectSums.Risk.MeasurableEventGerm
open A4RationalCovers A4SectionRisk A4GridNaturalGraphs
open MeasureTheory Set Lattice
open scoped bSet Flypitch BigOperators

noncomputable section

namespace A4MarkedCircle

private abbrev Sample (I : Type) := I → ℕ → Bool
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

private abbrev cellMassValue {I : Type} (T : Name I) (n : ℕ) (rule t : Name I) (m : ℕ)
    (j p : Name I) : B I :=
  let d := markedCircleRiskNames T n
  gridCellProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t d.training d.testing
    d.testMeasure d.reals d.floor (bSet.of_nat m) j d.trainMeasure p

private theorem cellMassValue_ext_index {I : Type} (T : Name I) (n : ℕ) (rule t : Name I) (m : ℕ) (p : Name I) :
    bSet.B_ext (fun j => cellMassValue T n rule t m j p) := by
  let d := markedCircleRiskNames T n
  unfold cellMassValue gridCellProbabilityValue
  apply bSet.B_ext_iSup
  intro cell
  apply bSet.B_ext_inf _ bSet.B_ext_const
  unfold gridCellValue
  apply bSet.B_ext_iInf
  intro s
  let P (j : Name I) := (s ∈ᴮ d.training) ⊓ ⨆ a : Name I, (a ∈ᴮ d.reals) ⊓
    (sectionProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s d.testing d.testMeasure a ⊓
      (bSet.pair (bSet.pair (bSet.of_nat m) a) j ∈ᴮ d.floor))
  have hP : bSet.B_ext P := bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_iSup (h := fun _ =>
    bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_right)))
  change bSet.B_ext (fun j => ((s ∈ᴮ cell) ⟹ P j) ⊓ (P j ⟹ (s ∈ᴮ cell)))
  exact bSet.B_ext_inf (bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := hP))
    (bSet.B_ext_imp (h₁ := hP) (h₂ := bSet.B_ext_const))

private def partialGrid {I : Type} (m : ℕ) (mass : ℕ → Sample I → ℝ) (j : ℕ) (ω : Sample I) : ℝ :=
  ∑ k ∈ Finset.range j, ((k:ℝ)/(m:ℝ)) * mass k ω

private theorem partialGrid_measurable {I : Type} (m : ℕ) (mass : ℕ → Sample I → ℝ)
    (hMass : ∀ j, Measurable (mass j)) (j : ℕ) : Measurable (partialGrid m mass j) := by
  unfold partialGrid
  exact Finset.measurable_sum _ (fun k _ => measurable_const.mul (hMass k))

/-- The actual named finite grid and its strict risk comparator evaluate
the exact weighted sum of the named cell probability readings. -/
theorem markedCircleGridBelow_of_cellMasses {I : Type} (T : Name I) (n : ℕ) (rule t : Name I) (m : ℕ)
    (mass : ℕ → Sample I → ℝ) (hMass : ∀ j, Measurable (mass j)) (q : ℚ) {Γ : B I}
    (hCell : ∀ j ≤ m, Γ ≤ cellMassValue T n rule t m (bSet.of_nat j) (measurableRationalCutName (mass j) (hMass j))) :
    let d := markedCircleRiskNames T n
    Γ ⊓ ofSet {ω | partialGrid m mass (m+1) ω + 1/(m:ℝ) < 1-(q:ℝ)}
      (measurableSet_lt ((partialGrid_measurable m mass hMass (m+1)).add measurable_const) measurable_const) ≤
      d.below rule t (bSet.of_nat m) (rationalNameTag q) := by
  let d := markedCircleRiskNames T n
  let value (j : ℕ) := measurableRationalCutName (partialGrid m mass j) (partialGrid_measurable m mass hMass j)
  let massValue (j : ℕ) := measurableRationalCutName (mass j) (hMass j)
  let key (i : (bSet.omega : Name I).type) : Name I := value i.down
  have hKey (i j : (bSet.omega : Name I).type) :
      ((bSet.omega : Name I).func i =ᴮ (bSet.omega : Name I).func j) ≤ key i =ᴮ key j := by
    change (bSet.of_nat i.down =ᴮ bSet.of_nat j.down) ≤ _
    by_cases h : i.down = j.down
    · simp only [key,h]
      exact le_top.trans bSet.bv_refl
    · exact (bSet.of_nat_inj' h).le.trans bot_le
  let trace : Name I := bSet.functionMk key hKey
  have hFn : (⊤ : B I) ≤ bSet.is_func trace := bSet.functionMk_is_func key hKey
  have hAt (j : ℕ) : (⊤ : B I) ≤ bSet.pair (bSet.of_nat j) (value j) ∈ᴮ trace :=
    bSet.functionMk_self (u := (bSet.omega : Name I)) (F := key) (h_congr := hKey) (i := ULift.up j)
  have hReal (f : Sample I → ℝ) (hf : Measurable f) : (⊤ : B I) ≤ measurableRationalCutName f hf ∈ᴮ d.reals := by
    change _ ≤ _ ∈ᴮ dedekindCutSpace I
    rw [dedekindCutSpace_mem,measurableRationalCut_isDedekind]
  have hZero : value 0 = d.realZero := by
    unfold value partialGrid
    simp only [Finset.range_zero,Finset.sum_empty,d,markedCircleRiskNames,realZero]
  have hStep (j : ℕ) : (⊤ : B I) ≤
      bSet.pair (bSet.pair (bSet.of_nat m) (bSet.pair (bSet.of_nat j) (bSet.pair (massValue j) (value j))))
        (value (j+1)) ∈ᴮ d.addWeight := by
    have h := gridWeightedAdditionGraph_mem m j (mass j) (partialGrid m mass j) (hMass j)
      (partialGrid_measurable m mass hMass j)
    have hEq : partialGrid m mass (j+1) = fun ω => partialGrid m mass j ω + ((j:ℝ)/(m:ℝ)) * mass j ω := by
      funext ω
      exact Finset.sum_range_succ _ j
    change (⊤ : B I) ≤ _ ∈ᴮ gridWeightedAdditionGraph I
    convert h using 3
    unfold value
    congr
  let premise (j : Name I) := (bSet.pair j (bSet.of_nat m) ∈ᴮ d.natOrder)
  let step (j k p u w : Name I) :=
    ((bSet.pair j k ∈ᴮ d.succ) ⊓ ((bSet.pair j u ∈ᴮ trace) ⊓ (bSet.pair k w ∈ᴮ trace))) ⊓
      (cellMassValue T n rule t m j p ⊓
        (bSet.pair (bSet.pair (bSet.of_nat m) (bSet.pair j (bSet.pair p u))) w ∈ᴮ d.addWeight))
  let conclusion (j : Name I) := ⨆ k : Name I, (k ∈ᴮ bSet.omega) ⊓ (⨆ p : Name I, (p ∈ᴮ d.reals) ⊓
    (⨆ u : Name I, (u ∈ᴮ d.reals) ⊓ (⨆ w : Name I, (w ∈ᴮ d.reals) ⊓ step j k p u w)))
  have hExt : bSet.B_ext (fun j => premise j ⟹ conclusion j) := by
    apply bSet.B_ext_imp (h₁ := bSet.B_ext_pair_mem_left)
    unfold conclusion
    apply bSet.B_ext_iSup; intro k
    apply bSet.B_ext_inf bSet.B_ext_const
    apply bSet.B_ext_iSup; intro p
    apply bSet.B_ext_inf bSet.B_ext_const
    apply bSet.B_ext_iSup; intro u
    apply bSet.B_ext_inf bSet.B_ext_const
    apply bSet.B_ext_iSup; intro w
    apply bSet.B_ext_inf bSet.B_ext_const
    refine bSet.B_ext_inf (bSet.B_ext_inf bSet.B_ext_pair_mem_left
      (bSet.B_ext_inf bSet.B_ext_pair_mem_left bSet.B_ext_const)) ?_
    apply bSet.B_ext_inf (cellMassValue_ext_index T n rule t m p)
    exact bSet.B_ext_term _ _ bSet.B_ext_pair_mem_left (fun h =>
      bSet.pair_congr bSet.bv_refl (bSet.pair_congr h bSet.bv_refl))
  have hRec : Γ ≤ gridRecurrenceValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t d.training d.testing
      d.testMeasure d.reals d.floor (bSet.of_nat m) d.trainMeasure d.natOrder d.succ d.addWeight trace := by
    change Γ ≤ ⨅ j : Name I, (j ∈ᴮ bSet.omega) ⟹ (premise j ⟹ conclusion j)
    refine (le_iInf fun i => ?_).trans (bSet.bounded_forall (v := (bSet.omega : Name I)) (h_congr := hExt)).le
    let j : ℕ := i.down
    change Γ ≤ (⊤ : B I) ⟹ (premise (bSet.of_nat j) ⟹ conclusion (bSet.of_nat j))
    rw [top_imp,← deduction]
    by_cases hj : j ≤ m
    · let Δ := Γ ⊓ premise (bSet.of_nat j)
      change Δ ≤ conclusion (bSet.of_nat j)
      refine le_iSup_of_le (bSet.of_nat (j+1)) (le_inf (le_top.trans bSet.of_nat_mem_omega) ?_)
      refine le_iSup_of_le (massValue j) (le_inf (le_top.trans (hReal _ _)) ?_)
      refine le_iSup_of_le (value j) (le_inf (le_top.trans (hReal _ _)) ?_)
      refine le_iSup_of_le (value (j+1)) (le_inf (le_top.trans (hReal _ _)) ?_)
      refine le_inf (le_inf ?_ (le_inf (le_top.trans (hAt j)) (le_top.trans (hAt (j+1)))))
        (le_inf (inf_le_left.trans (hCell j hj)) (le_top.trans (hStep j)))
      rw [show d.succ = natSuccessorGraph I from rfl,natSuccessorGraph_mem,if_pos rfl]
      exact le_top
    · rw [show premise (bSet.of_nat j) = (⊥ : B I) by
          change (bSet.pair (bSet.of_nat j) (bSet.of_nat m) ∈ᴮ natOrderGraph I) = _
          rw [natOrderGraph_mem,if_neg hj],inf_bot_eq]
      exact bot_le
  let G := value (m+1)
  have hGrid : Γ ≤ probabilityGridValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t d.training d.testing
      d.testMeasure d.reals d.floor (bSet.of_nat m) d.trainMeasure d.natOrder d.succ d.addWeight d.natZero d.realZero G := by
    refine le_iSup_of_le trace (le_iSup_of_le (bSet.of_nat (m+1))
      (le_inf (le_top.trans bSet.of_nat_mem_omega) (le_inf (le_inf (le_top.trans hFn) ?_)
       (le_inf (le_inf ?_ (le_top.trans (hAt (m+1)))) hRec))))
    · rw [← hZero]
      exact le_top.trans (hAt 0)
    · rw [show d.succ = natSuccessorGraph I from rfl,natSuccessorGraph_mem,if_pos rfl]
      exact le_top
  let F := partialGrid m mass (m+1)
  let hF := partialGrid_measurable m mass hMass (m+1)
  let below : B I := ofSet {ω | F ω + 1/(m:ℝ) < 1-(q:ℝ)}
    (measurableSet_lt (hF.add measurable_const) measurable_const)
  change Γ ⊓ below ≤ _
  refine le_iSup_of_le G (le_inf (le_top.trans (hReal _ _)) (le_inf (inf_le_left.trans hGrid) ?_))
  exact inf_le_right.trans_eq (gridLessGraph_mem m q F hF).symm

#print axioms markedCircleGridBelow_of_cellMasses

end A4MarkedCircle
