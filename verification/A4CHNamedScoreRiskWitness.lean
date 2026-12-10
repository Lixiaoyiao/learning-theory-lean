import A4CHNamedScoreGridTrace
import A4CHNamedBayesOuterMesh
import A4CHRationalFiniteGame

/-! Replay the finite-prior training comparison through the actual strict
risk-grid formula. All event masses can be arbitrary named rounded cuts. -/

open A4BooleanReal A4SectionRisk Lattice
open scoped bSet Flypitch Classical BigOperators

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]
variable {Γ : B}

private theorem finiteCutSum_single (n : ℕ) (t : Fin n) (C : bSet B)
    (hC : Γ ≤ C ∈ᴮ roundedCutCarrier B) :
    Γ ≤ finiteCutSum n (fun i => if i = t then C else checkedCut 0) =ᴮ C := by
  induction n with
  | zero => exact Fin.elim0 t
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) t
    · rw [finiteCutSum]
      have h0 := finiteCutSum_checked (B := B) n (fun _ => 0)
      simp only [Finset.sum_const_zero] at h0
      exact bSet.bv_trans (addCut_congr bSet.bv_refl (le_top.trans h0)) (addCut_zero_right hC)
    · rw [finiteCutSum]
      change Γ ≤ addCut (checkedCut 0) (finiteCutSum n
        (fun i => if i.succ = j.succ then C else checkedCut 0)) =ᴮ C
      simp only [Fin.succ_inj]
      exact bSet.bv_trans (addCut_congr bSet.bv_refl (ih j)) (addCut_zero_left hC)

theorem finiteWeightedCut_single {F : Type} [Fintype F] [DecidableEq F] (t : F) (a : ℚ) (C : F → bSet B)
    (hC : Γ ≤ C t ∈ᴮ roundedCutCarrier B) :
    Γ ≤ finiteWeightedCut (fun i => if i = t then a else 0) C =ᴮ scaleCut a (C t) := by
  let e := Fintype.equivFin F
  unfold finiteWeightedCut
  refine bSet.bv_trans (finiteCutSum_congr _ _ (fun i => if i = e t then scaleCut a (C t) else checkedCut 0) ?_)
    (finiteCutSum_single _ _ _ (scaleCut_typed _ hC))
  intro i
  by_cases hi : i = e t
  · subst i
    simp only [e, Equiv.symm_apply_apply]
    exact bSet.bv_refl
  · have he : e.symm i ≠ t := fun ht => hi (by rw [← ht, Equiv.apply_symm_apply])
    change Γ ≤ scaleCut (if e.symm i = t then a else 0) (C (e.symm i)) =ᴮ
      (if i = e t then scaleCut a (C t) else checkedCut 0)
    simp only [if_neg he, if_neg hi, scaleCut, lt_irrefl, if_false]
    exact bSet.bv_refl

/-- The weighted sum over the disjoint literal mesh equals the terminal
value of the recurrence in increasing order of the natural cell index. -/
theorem namedGridPrefix_eq_finiteWeightedCut (m : ℕ) (p : ℕ → bSet B)
    (hp : ∀ j ≤ m, Γ ≤ p j ∈ᴮ roundedCutCarrier B) :
    Γ ≤ namedGridPrefix m p (m+1) =ᴮ
      finiteWeightedCut (fun j : Fin (m+1) => cutMeshValue m j.val) (fun j => p j.val) := by
  let W (k : ℕ) (i : Fin (m+1)) := if i.val < k then cutMeshValue m i.val else 0
  let M (i : Fin (m+1)) := p i.val
  have hW (k : ℕ) (i : Fin (m+1)) : 0 ≤ W k i := by
    unfold W cutMeshValue
    split <;> positivity
  have hM (i : Fin (m+1)) : Γ ≤ M i ∈ᴮ roundedCutCarrier B :=
    hp i.val (Nat.le_of_lt_succ i.isLt)
  have hPrefix (k : ℕ) (hk : k ≤ m+1) : Γ ≤ namedGridPrefix m p k =ᴮ finiteWeightedCut (W k) M := by
    induction k with
    | zero =>
      have hz : W 0 = fun _ => 0 := by funext i; simp [W]
      rw [hz]
      have hEq : Γ ≤ finiteWeightedCut (fun _ : Fin (m+1) => 0) M =ᴮ checkedCut 0 := by
        unfold finiteWeightedCut
        simp only [scaleCut, lt_irrefl, if_false]
        simpa only [Finset.sum_const_zero] using
          ((show Γ ≤ (⊤ : B) from le_top).trans (finiteCutSum_checked (Fintype.card (Fin (m+1))) (fun _ => 0)))
      exact bSet.bv_symm hEq
    | succ k ih =>
      let t : Fin (m+1) := ⟨k, by omega⟩
      let U (i : Fin (m+1)) : ℚ := if i = t then cutMeshValue m k else 0
      have hU (i : Fin (m+1)) : 0 ≤ U i := by
        unfold U cutMeshValue
        split <;> positivity
      have he : W (k+1) = fun i => W k i + U i := by
        funext i
        by_cases hi : i.val = k
        · have hit : i = t := Fin.ext hi
          subst i
          simp [W,U,t]
        · have hit : i ≠ t := fun ht => hi (congrArg Fin.val ht)
          have hlt : i.val < k+1 ↔ i.val < k := by omega
          simp [W,U,hit,hlt]
      have hAdd := finiteWeightedCut_add_coefficients (W k) U M (hW k) hU hM
      have hSingle : Γ ≤ finiteWeightedCut U M =ᴮ scaleCut (cutMeshValue m k) (M t) :=
        finiteWeightedCut_single t (cutMeshValue m k) M (hM t)
      rw [he, namedGridPrefix]
      exact bSet.bv_trans (addCut_congr (ih (by omega)) (bSet.bv_symm hSingle)) (bSet.bv_symm hAdd)
  have hAll : W (m+1) = fun i => cutMeshValue m i.val := by funext i; simp [W,i.isLt]
  exact (hPrefix (m+1) le_rfl).trans_eq (by rw [hAll])

theorem namedScoreGridSum_implies_below (d : ModelRiskCutNames B) (rule t : bSet B)
    (m : ℕ) (mass : ℕ → bSet B) (q : ℚ)
    (hNatZero : d.natZero = bSet.of_nat 0) (hRealZero : Γ ≤ d.realZero =ᴮ checkedCut 0)
    (hR : d.reals = roundedCutCarrier B) (hAdd : d.addWeight = modelWeightedAddGraph B)
    (hCmp : d.gridLess = modelGridLessGraph B)
    (hOrder : ∀ j : ℕ, (bSet.pair (bSet.of_nat j) (bSet.of_nat m) ∈ᴮ d.natOrder) =
      if j ≤ m then ⊤ else ⊥)
    (hSucc : ∀ j : ℕ, (⊤ : B) ≤ bSet.pair (bSet.of_nat j) (bSet.of_nat (j+1)) ∈ᴮ d.succ)
    (hMass : ∀ j ≤ m, Γ ≤ mass j ∈ᴮ roundedCutCarrier B)
    (hCell : ∀ j ≤ m, Γ ≤ namedModelGridCellMass d rule t m j (mass j))
    (hLess : Γ ≤ (checkedCut (1-q-1/(m:ℚ)) ⊆ᴮ
      finiteWeightedCut (fun j : Fin (m+1) => cutMeshValue m j.val) (fun j => mass j.val))ᶜ) :
    Γ ≤ d.below rule t (bSet.of_nat m) (rationalTag q) :=
  namedGridPrefix_implies_below d rule t m mass q hNatZero hRealZero hR hAdd hCmp hOrder hSucc hMass hCell
    (bSet.bv_rw'' (bSet.bv_symm (namedGridPrefix_eq_finiteWeightedCut m mass hMass)) hLess
      (bSet.B_ext_neg (h := bSet.B_ext_subset_right)))

/-- A strict cap on a normalized prior-weighted score forces at least one
target score strictly below any larger checked rational threshold. -/
theorem priorAverage_le_checked_implies_some_strict {I : Type} [Fintype I]
    (w : I → ℚ) (hw : ∀ i, 0 ≤ w i) (hOne : ∑ i, w i = 1)
    (C : I → bSet B) {a b : ℚ} (hab : a < b)
    (hAvg : Γ ≤ finiteWeightedCut w C ⊆ᴮ checkedCut a) :
    Γ ≤ ⨆ i, (checkedCut b ⊆ᴮ C i)ᶜ := by
  rw [← compl_iInf, le_compl_iff_disjoint_right, disjoint_iff_inf_le]
  let Δ := Γ ⊓ ⨅ i, checkedCut b ⊆ᴮ C i
  have hL : Δ ≤ finiteWeightedCut w (fun _ => checkedCut b) ⊆ᴮ finiteWeightedCut w C :=
    finiteWeightedCut_mono w _ _ (fun i => inf_le_right.trans (iInf_le _ i))
  have he : Δ ≤ finiteWeightedCut w (fun _ => checkedCut b) =ᴮ checkedCut b :=
    finiteWeightedCut_const w _ hw hOne (le_top.trans (checkedCut_typed _))
  have hLow : Δ ≤ checkedCut b ⊆ᴮ finiteWeightedCut w C :=
    bSet.bv_rw'' he hL bSet.B_ext_subset_left
  have h : Δ ≤ checkedCut b ⊆ᴮ checkedCut a :=
    bSet.subset_trans' hLow (inf_le_left.trans hAvg)
  have hz : (checkedCut b ⊆ᴮ checkedCut a) = (⊥ : B) := by
    rw [checkedCut_subset_checked]
    simp [not_le_of_gt hab]
  exact h.trans_eq hz

set_option maxHeartbeats 1200000 in
/-- A cap on the prior average yields a literal risk-grid witness for
some target in the finite prior. -/
theorem namedFinitePrior_exists_literal_below {I : Type} [Fintype I]
    (d : ModelRiskCutNames B) (rule : bSet B) (target : I → bSet B)
    (m : ℕ) (mass : I → ℕ → bSet B) (q : ℚ) (π : RationalPrior I)
    (hNatZero : d.natZero = bSet.of_nat 0) (hRealZero : Γ ≤ d.realZero =ᴮ checkedCut 0)
    (hR : d.reals = roundedCutCarrier B) (hAdd : d.addWeight = modelWeightedAddGraph B)
    (hCmp : d.gridLess = modelGridLessGraph B)
    (hOrder : ∀ j : ℕ, (bSet.pair (bSet.of_nat j) (bSet.of_nat m) ∈ᴮ d.natOrder) =
      if j ≤ m then ⊤ else ⊥)
    (hSucc : ∀ j : ℕ, (⊤ : B) ≤ bSet.pair (bSet.of_nat j) (bSet.of_nat (j+1)) ∈ᴮ d.succ)
    (hMass : ∀ i j, j ≤ m → Γ ≤ mass i j ∈ᴮ roundedCutCarrier B)
    (hCell : ∀ i j, j ≤ m → Γ ≤ namedModelGridCellMass d rule (target i) m j (mass i j))
    {cap : ℚ} (hStrict : cap < 1-q-1/(m:ℚ))
    (hAverage : Γ ≤ finiteWeightedCut π.mass (fun i =>
      finiteWeightedCut (fun j : Fin (m+1) => cutMeshValue m j.val) (fun j => mass i j.val)) ⊆ᴮ checkedCut cap) :
    Γ ≤ ⨆ i, d.below rule (target i) (bSet.of_nat m) (rationalTag q) := by
  let L (i : I) := finiteWeightedCut (fun j : Fin (m+1) => cutMeshValue m j.val) (fun j => mass i j.val)
  have he := priorAverage_le_checked_implies_some_strict π.mass π.nonneg π.total L hStrict hAverage
  refine (le_inf le_rfl he).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro i
  apply le_iSup_of_le i
  exact namedScoreGridSum_implies_below d rule (target i) m (mass i) q hNatZero
    (inf_le_left.trans hRealZero) hR hAdd hCmp hOrder hSucc
    (fun j hj => inf_le_left.trans (hMass i j hj))
    (fun j hj => inf_le_left.trans (hCell i j hj)) inf_le_right

#print axioms namedGridPrefix_eq_finiteWeightedCut
#print axioms namedScoreGridSum_implies_below
#print axioms priorAverage_le_checked_implies_some_strict
#print axioms namedFinitePrior_exists_literal_below

end A4CH
