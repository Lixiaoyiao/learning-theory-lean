import A4CHNamedLiteralGridCell
import A4BooleanGridAddition

/-! The literal probability-grid recurrence can use arbitrary rounded
named cuts as its cell masses. This uses the actual model addition graph. -/

open A4BooleanReal A4SectionRisk Lattice
open scoped bSet Flypitch Classical BigOperators

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def namedGridPrefix (m : ℕ) (p : ℕ → bSet B) : ℕ → bSet B
  | 0 => checkedCut 0
  | j+1 => addCut (namedGridPrefix m p j) (scaleCut (cutMeshValue m j) (p j))

theorem namedGridPrefix_typed {Γ : B} (m : ℕ) (p : ℕ → bSet B) (j : ℕ)
    (hp : ∀ k < j, Γ ≤ p k ∈ᴮ roundedCutCarrier B) :
    Γ ≤ namedGridPrefix m p j ∈ᴮ roundedCutCarrier B := by
  induction j with
  | zero => exact le_top.trans (checkedCut_typed 0)
  | succ j ih =>
    exact addCut_typed (ih (fun k hk => hp k (Nat.lt_succ_of_lt hk)))
      (scaleCut_typed _ (hp j (Nat.lt_succ_self _)))

private theorem namedModelCellMass_ext (d : ModelRiskCutNames B) (rule t : bSet B) (m : ℕ) (p : bSet B) :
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

set_option maxHeartbeats 1900000 in
/-- Replay the literal grid recurrence on arbitrary named real cell masses. -/
theorem namedGridPrefix_implies_below {Γ : B} (d : ModelRiskCutNames B) (rule t : bSet B)
    (m : ℕ) (mass : ℕ → bSet B) (q : ℚ)
    (hNatZero : d.natZero = bSet.of_nat 0) (hRealZero : Γ ≤ d.realZero =ᴮ checkedCut 0)
    (hR : d.reals = roundedCutCarrier B) (hAdd : d.addWeight = modelWeightedAddGraph B)
    (hCmp : d.gridLess = modelGridLessGraph B)
    (hOrder : ∀ j : ℕ, (bSet.pair (bSet.of_nat j) (bSet.of_nat m) ∈ᴮ d.natOrder) =
      if j ≤ m then ⊤ else ⊥)
    (hSucc : ∀ j : ℕ, (⊤ : B) ≤ bSet.pair (bSet.of_nat j) (bSet.of_nat (j+1)) ∈ᴮ d.succ)
    (hMass : ∀ j ≤ m, Γ ≤ mass j ∈ᴮ roundedCutCarrier B)
    (hCell : ∀ j ≤ m, Γ ≤ namedModelGridCellMass d rule t m j (mass j))
    (hLess : Γ ≤ (checkedCut (1-q-1/(m:ℚ)) ⊆ᴮ namedGridPrefix m mass (m+1))ᶜ) :
    Γ ≤ d.below rule t (bSet.of_nat m) (rationalTag q) := by
  let value := namedGridPrefix m mass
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
  have hTyped (j : ℕ) (hj : j ≤ m+1) : Γ ≤ value j ∈ᴮ d.reals := hR.symm ▸
    namedGridPrefix_typed m mass j (fun k hk => hMass k (by omega))
  have hStep (j : ℕ) (hj : j ≤ m) : Γ ≤
      bSet.pair (bSet.pair (bSet.of_nat m) (bSet.pair (bSet.of_nat j) (bSet.pair (mass j) (value j))))
        (value (j+1)) ∈ᴮ d.addWeight := by
    rw [hAdd]
    exact (modelWeightedAddGraph_eval m j (mass j) (value j) (hMass j hj)
      ((hTyped j (by omega)).trans_eq (congrArg (fun C : bSet B => value j ∈ᴮ C) hR))).trans inf_le_right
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
    apply bSet.B_ext_inf (namedModelCellMass_ext d rule t m p)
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
      have hp : Γ ≤ mass j ∈ᴮ d.reals := hR.symm ▸ hMass j hj
      refine le_iSup_of_le (bSet.of_nat (j+1)) (le_inf (le_top.trans bSet.of_nat_mem_omega) ?_)
      refine le_iSup_of_le (mass j) (le_inf (inf_le_left.trans hp) ?_)
      refine le_iSup_of_le (value j) (le_inf (inf_le_left.trans (hTyped j (by omega))) ?_)
      refine le_iSup_of_le (value (j+1)) (le_inf (inf_le_left.trans (hTyped (j+1) (by omega))) ?_)
      exact le_inf (le_inf (le_top.trans (hSucc j)) (le_inf (le_top.trans (hAt j)) (le_top.trans (hAt (j+1)))))
        (le_inf (inf_le_left.trans (hCell j hj)) (inf_le_left.trans (hStep j hj)))
    · unfold premise
      rw [hOrder,if_neg hj,inf_bot_eq]
      exact bot_le
  let G := value (m+1)
  have hGrid : Γ ≤ probabilityGridValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t d.training d.testing
      d.testMeasure d.reals d.floor (bSet.of_nat m) d.trainMeasure d.natOrder d.succ d.addWeight d.natZero d.realZero G := by
    refine le_iSup_of_le trace (le_iSup_of_le (bSet.of_nat (m+1))
      (le_inf (le_top.trans bSet.of_nat_mem_omega) (le_inf (le_inf (le_top.trans hFn) ?_)
       (le_inf (le_inf (le_top.trans (hSucc m)) (le_top.trans (hAt (m+1)))) hRec))))
    rw [hNatZero]
    exact bSet.bv_rw'' (bSet.pair_congr bSet.bv_refl (bSet.bv_symm hRealZero))
      (le_top.trans (hAt 0)) bSet.B_ext_mem_left
  have hTypeG := hTyped (m+1) le_rfl
  have hlt : Γ ≤ bSet.pair (bSet.pair (bSet.of_nat m) G) (rationalTag q) ∈ᴮ d.gridLess := by
    rw [hCmp, modelGridLessGraph_mem]
    exact le_inf (hTypeG.trans_eq (congrArg (fun C : bSet B => G ∈ᴮ C) hR)) hLess
  unfold ModelRiskCutNames.below gridBelowValue
  exact le_iSup_of_le G (le_inf hTypeG (le_inf hGrid hlt))

#print axioms namedGridPrefix_implies_below

end A4CH
