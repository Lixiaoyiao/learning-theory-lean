import A4CHAtomicGridCell

/-! An exact finite sum trace for the internal strict risk grid at a
checked mesh and checked rational cell masses. -/

open A4SectionRisk Lattice
open scoped bSet Flypitch Classical BigOperators

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def atomicGridPartial (m : ℕ) (mass : ℕ → ℚ) (j : ℕ) : ℚ :=
  ∑ k ∈ Finset.range j, ((k:ℚ)/(m:ℚ))*mass k

private theorem atomicModelCellMass_ext (d : ModelRiskCutNames B) (rule t : bSet B) (m : ℕ) (p : bSet B) :
    bSet.B_ext (fun j => gridCellProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t d.training d.testing
      d.testMeasure d.reals d.floor (bSet.of_nat m) j d.trainMeasure p) := by
  unfold gridCellProbabilityValue
  apply bSet.B_ext_iSup
  intro cell
  apply bSet.B_ext_inf _ bSet.B_ext_const
  unfold gridCellValue
  apply bSet.B_ext_iInf
  intro s
  let P (j : bSet B) := (s ∈ᴮ d.training) ⊓ ⨆ a : bSet B, (a ∈ᴮ d.reals) ⊓
    (sectionProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s d.testing d.testMeasure a ⊓
      (bSet.pair (bSet.pair (bSet.of_nat m) a) j ∈ᴮ d.floor))
  have hP : bSet.B_ext P := bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_iSup (h := fun _ =>
    bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_right)))
  change bSet.B_ext (fun j => ((s ∈ᴮ cell) ⟹ P j) ⊓ (P j ⟹ (s ∈ᴮ cell)))
  exact bSet.B_ext_inf (bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := hP))
    (bSet.B_ext_imp (h₁ := hP) (h₂ := bSet.B_ext_const))

set_option maxHeartbeats 1600000 in
/-- The actual strict grid holds whenever the checked cell masses and
arithmetic steps witness its finite lower sum. -/
theorem atomicModel_gridBelow_of_cellMasses {Γ : B} (d : ModelRiskCutNames B) (rule t : bSet B)
    (m : ℕ) (mass : ℕ → ℚ) (q : ℚ)
    (hNatZero : d.natZero = bSet.of_nat 0) (hRealZero : d.realZero = groundRealCut B 0)
    (hR : ∀ a : ℚ, (⊤ : B) ≤ groundRealCut B (a:ℝ) ∈ᴮ d.reals)
    (hOrder : ∀ j : ℕ, (bSet.pair (bSet.of_nat j) (bSet.of_nat m) ∈ᴮ d.natOrder) =
      if j ≤ m then ⊤ else ⊥)
    (hSucc : ∀ j : ℕ, (⊤ : B) ≤ bSet.pair (bSet.of_nat j) (bSet.of_nat (j+1)) ∈ᴮ d.succ)
    (hAdd : ∀ (j : ℕ) (p u : ℚ), (⊤ : B) ≤
      bSet.pair (bSet.pair (bSet.of_nat m) (bSet.pair (bSet.of_nat j)
        (bSet.pair (groundRealCut B (p:ℝ)) (groundRealCut B (u:ℝ)))))
        (groundRealCut B ((u+((j:ℚ)/(m:ℚ))*p : ℚ):ℝ)) ∈ᴮ d.addWeight)
    (hCmp : ∀ a : ℚ, a + 1/(m:ℚ) < 1-q → (⊤ : B) ≤
      bSet.pair (bSet.pair (bSet.of_nat m) (groundRealCut B (a:ℝ))) (groundRatTag B q) ∈ᴮ d.gridLess)
    (hCell : ∀ j ≤ m, Γ ≤ atomicModelCellMass d rule t m j (groundRealCut B (mass j:ℝ)))
    (hLess : atomicGridPartial m mass (m+1) + 1/(m:ℚ) < 1-q) :
    Γ ≤ d.below rule t (bSet.of_nat m) (groundRatTag B q) := by
  let value (j : ℕ) := groundRealCut B (atomicGridPartial m mass j : ℝ)
  let massValue (j : ℕ) := groundRealCut B (mass j:ℝ)
  let key (i : (bSet.omega : bSet B).type) : bSet B := value i.down
  have hKey (i j : (bSet.omega : bSet B).type) :
      ((bSet.omega : bSet B).func i =ᴮ (bSet.omega : bSet B).func j) ≤ key i =ᴮ key j := by
    change (bSet.of_nat i.down =ᴮ bSet.of_nat j.down) ≤ _
    by_cases h : i.down = j.down
    · simp only [key,h]
      exact le_top.trans bSet.bv_refl
    · exact (bSet.of_nat_inj' h).le.trans bot_le
  let trace : bSet B := bSet.functionMk key hKey
  have hFn : (⊤ : B) ≤ bSet.is_func trace := bSet.functionMk_is_func key hKey
  have hAt (j : ℕ) : (⊤ : B) ≤ bSet.pair (bSet.of_nat j) (value j) ∈ᴮ trace :=
    bSet.functionMk_self (u := (bSet.omega : bSet B)) (F := key) (h_congr := hKey) (i := ULift.up j)
  have hZero : value 0 = d.realZero := by
    rw [hRealZero]
    simp [value,atomicGridPartial]
  have hStep (j : ℕ) : (⊤ : B) ≤
      bSet.pair (bSet.pair (bSet.of_nat m) (bSet.pair (bSet.of_nat j) (bSet.pair (massValue j) (value j))))
        (value (j+1)) ∈ᴮ d.addWeight := by
    unfold value massValue
    rw [show atomicGridPartial m mass (j+1) = atomicGridPartial m mass j + ((j:ℚ)/(m:ℚ))*mass j
      from Finset.sum_range_succ _ j]
    exact hAdd j _ _
  let cellMass (j p : bSet B) := gridCellProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t
    d.training d.testing d.testMeasure d.reals d.floor (bSet.of_nat m) j d.trainMeasure p
  let premise (j : bSet B) := (bSet.pair j (bSet.of_nat m) ∈ᴮ d.natOrder)
  let step (j k p u w : bSet B) :=
    ((bSet.pair j k ∈ᴮ d.succ) ⊓ ((bSet.pair j u ∈ᴮ trace) ⊓ (bSet.pair k w ∈ᴮ trace))) ⊓
      (cellMass j p ⊓ (bSet.pair (bSet.pair (bSet.of_nat m) (bSet.pair j (bSet.pair p u))) w ∈ᴮ d.addWeight))
  let conclusion (j : bSet B) := ⨆ k : bSet B, (k ∈ᴮ bSet.omega) ⊓ (⨆ p : bSet B, (p ∈ᴮ d.reals) ⊓
    (⨆ u : bSet B, (u ∈ᴮ d.reals) ⊓ (⨆ w : bSet B, (w ∈ᴮ d.reals) ⊓ step j k p u w)))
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
    apply bSet.B_ext_inf (atomicModelCellMass_ext d rule t m p)
    exact bSet.B_ext_term _ _ bSet.B_ext_pair_mem_left (fun h =>
      bSet.pair_congr bSet.bv_refl (bSet.pair_congr h bSet.bv_refl))
  have hRec : Γ ≤ gridRecurrenceValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t d.training d.testing
      d.testMeasure d.reals d.floor (bSet.of_nat m) d.trainMeasure d.natOrder d.succ d.addWeight trace := by
    change Γ ≤ ⨅ j : bSet B, (j ∈ᴮ bSet.omega) ⟹ (premise j ⟹ conclusion j)
    refine (le_iInf fun i => ?_).trans (bSet.bounded_forall (v := (bSet.omega : bSet B)) (h_congr := hExt)).le
    let j : ℕ := i.down
    change Γ ≤ (⊤ : B) ⟹ (premise (bSet.of_nat j) ⟹ conclusion (bSet.of_nat j))
    rw [top_imp,← deduction]
    by_cases hj : j ≤ m
    · let Δ := Γ ⊓ premise (bSet.of_nat j)
      change Δ ≤ conclusion (bSet.of_nat j)
      refine le_iSup_of_le (bSet.of_nat (j+1)) (le_inf (le_top.trans bSet.of_nat_mem_omega) ?_)
      refine le_iSup_of_le (massValue j) (le_inf (le_top.trans (hR _)) ?_)
      refine le_iSup_of_le (value j) (le_inf (le_top.trans (hR _)) ?_)
      refine le_iSup_of_le (value (j+1)) (le_inf (le_top.trans (hR _)) ?_)
      exact le_inf (le_inf (le_top.trans (hSucc j)) (le_inf (le_top.trans (hAt j)) (le_top.trans (hAt (j+1)))))
        (le_inf (inf_le_left.trans (hCell j hj)) (le_top.trans (hStep j)))
    · unfold premise
      rw [hOrder,if_neg hj,inf_bot_eq]
      exact bot_le
  let G := value (m+1)
  have hGrid : Γ ≤ probabilityGridValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t d.training d.testing
      d.testMeasure d.reals d.floor (bSet.of_nat m) d.trainMeasure d.natOrder d.succ d.addWeight d.natZero d.realZero G := by
    refine le_iSup_of_le trace (le_iSup_of_le (bSet.of_nat (m+1))
      (le_inf (le_top.trans bSet.of_nat_mem_omega) (le_inf (le_inf (le_top.trans hFn) ?_)
       (le_inf (le_inf (le_top.trans (hSucc m)) (le_top.trans (hAt (m+1)))) hRec))))
    rw [hNatZero,← hZero]
    exact le_top.trans (hAt 0)
  unfold ModelRiskCutNames.below gridBelowValue
  exact le_iSup_of_le G (le_inf (le_top.trans (hR _)) (le_inf hGrid (le_top.trans (hCmp _ hLess))))

#print axioms atomicModel_gridBelow_of_cellMasses

end A4CH
