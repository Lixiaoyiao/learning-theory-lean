import A4CHMixedAdmissibility
import A4CHFiniteWeightedCuts

/-! Soundness of an arbitrary actual probability-grid witness on named
cells and checked indices, with no atomicity assumption on either law. -/

open Lattice A4SectionRisk A4BooleanReal
open scoped Flypitch bSet

noncomputable section

namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def modelCellMassValue (d : ModelRiskCutNames B) (rule t : bSet B) (m j : ℕ) (p : bSet B) : B :=
  gridCellProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t d.training d.testing
    d.testMeasure d.reals d.floor (bSet.of_nat m) (bSet.of_nat j) d.trainMeasure p

def modelGridTraceValue (d : ModelRiskCutNames B) (rule t : bSet B) (m : ℕ) (u : bSet B) : B :=
  probabilityGridValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t d.training d.testing
    d.testMeasure d.reals d.floor (bSet.of_nat m) d.trainMeasure d.natOrder d.succ d.addWeight d.natZero d.realZero u

def modelGridPartialCut (m : ℕ) (mass : ℕ → bSet B) : ℕ → bSet B
  | 0 => checkedCut 0
  | j+1 => addCut (modelGridPartialCut m mass j) (scaleCut ((j:ℚ)/(m:ℚ)) (mass j))

private theorem modelGridCell_eq {Γ : B} {d : ModelRiskCutNames B} {rule t E F : bSet B} {m j : ℕ}
    (hE : Γ ≤ gridCellValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t d.training d.testing
      d.testMeasure d.reals d.floor (bSet.of_nat m) (bSet.of_nat j) E)
    (hF : Γ ≤ gridCellValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t d.training d.testing
      d.testMeasure d.reals d.floor (bSet.of_nat m) (bSet.of_nat j) F) :
    Γ ≤ E =ᴮ F := by
  have step (E F : bSet B)
      (hE : Γ ≤ gridCellValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t d.training d.testing
        d.testMeasure d.reals d.floor (bSet.of_nat m) (bSet.of_nat j) E)
      (hF : Γ ≤ gridCellValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t d.training d.testing
        d.testMeasure d.reals d.floor (bSet.of_nat m) (bSet.of_nat j) F) : Γ ≤ E ⊆ᴮ F := by
    rw [bSet.subset_unfold']
    apply le_iInf
    intro s
    rw [← deduction]
    let P := (s ∈ᴮ d.training) ⊓ ⨆ p : bSet B, (p ∈ᴮ d.reals) ⊓
      (sectionProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s d.testing d.testMeasure p ⊓
        (bSet.pair (bSet.pair (bSet.of_nat m) p) (bSet.of_nat j) ∈ᴮ d.floor))
    have hEp : Γ ≤ biimp (s ∈ᴮ E) P := hE.trans (iInf_le _ s)
    have hFp : Γ ≤ biimp (s ∈ᴮ F) P := hF.trans (iInf_le _ s)
    have hs : Γ ⊓ (s ∈ᴮ E) ≤ P :=
      (le_inf (inf_le_left.trans (hEp.trans biimp_mp)) inf_le_right).trans bv_imp_elim
    exact (le_inf (inf_le_left.trans (hFp.trans biimp_mpr)) hs).trans bv_imp_elim
  exact bSet.subset_ext (step E F hE hF) (step F E hF hE)

theorem modelCellMassValue_unique {Γ : B} {d : ModelRiskCutNames B} {rule t p q : bSet B} {m j : ℕ}
    (hMass : Γ ≤ bSet.is_func d.trainMeasure)
    (hp : Γ ≤ modelCellMassValue d rule t m j p) (hq : Γ ≤ modelCellMassValue d rule t m j q) :
    Γ ≤ p =ᴮ q := by
  refine (le_inf le_rfl (le_inf hp hq)).trans ?_
  unfold modelCellMassValue gridCellProbabilityValue
  simp only [inf_iSup_eq',iSup_inf_eq']
  apply iSup_le
  intro F
  apply iSup_le
  intro E
  exact bSet.eq_of_is_func_of_eq (inf_le_left.trans hMass)
    (modelGridCell_eq (inf_le_right.trans (inf_le_left.trans inf_le_left))
      (inf_le_right.trans (inf_le_right.trans inf_le_left)))
    (inf_le_right.trans (inf_le_left.trans inf_le_right))
    (inf_le_right.trans (inf_le_right.trans inf_le_right))

abbrev modelGridWeightKey (m j : ℕ) (p u : bSet B) : bSet B :=
  bSet.pair (bSet.of_nat m) (bSet.pair (bSet.of_nat j) (bSet.pair p u))

/-- Every actual grid witness equals the finite sum of measured named
training cells. Cell masses and partial sums may be mixed real names. -/
theorem modelGridTrace_sound {Γ : B} (d : ModelRiskCutNames B) (rule t total : bSet B)
    (m : ℕ) (mass : ℕ → bSet B)
    (hZero : d.natZero = bSet.of_nat 0) (hRealZero : Γ ≤ d.realZero =ᴮ checkedCut 0)
    (hSuccF : Γ ≤ bSet.is_func d.succ) (hAddF : Γ ≤ bSet.is_func d.addWeight)
    (hMassF : Γ ≤ bSet.is_func d.trainMeasure)
    (hOrder : ∀ j ≤ m, Γ ≤ bSet.pair (bSet.of_nat j) (bSet.of_nat m) ∈ᴮ d.natOrder)
    (hSucc : ∀ j ≤ m, Γ ≤ bSet.pair (bSet.of_nat j) (bSet.of_nat (j+1)) ∈ᴮ d.succ)
    (hCell : ∀ j ≤ m, Γ ≤ modelCellMassValue d rule t m j (mass j))
    (hAdd : ∀ j ≤ m, Γ ≤ bSet.pair (modelGridWeightKey m j (mass j) (modelGridPartialCut m mass j))
      (modelGridPartialCut m mass (j+1)) ∈ᴮ d.addWeight)
    (hTrace : Γ ≤ modelGridTraceValue d rule t m total) :
    Γ ≤ total =ᴮ modelGridPartialCut m mass (m+1) := by
  refine (le_inf le_rfl hTrace).trans ?_
  unfold modelGridTraceValue probabilityGridValue at *
  simp only [inf_iSup_eq']
  apply iSup_le
  intro trace
  apply iSup_le
  intro endpoint
  let recurrence := gridRecurrenceValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t d.training d.testing
    d.testMeasure d.reals d.floor (bSet.of_nat m) d.trainMeasure d.natOrder d.succ d.addWeight trace
  let Δ := Γ ⊓ ((endpoint ∈ᴮ bSet.omega) ⊓ ((bSet.is_func trace ⊓ (bSet.pair d.natZero d.realZero ∈ᴮ trace)) ⊓
    (((bSet.pair (bSet.of_nat m) endpoint ∈ᴮ d.succ) ⊓ (bSet.pair endpoint total ∈ᴮ trace)) ⊓ recurrence)))
  change Δ ≤ _
  have hΓ : Δ ≤ Γ := inf_le_left
  have hFn : Δ ≤ bSet.is_func trace := inf_le_right.trans (inf_le_right.trans (inf_le_left.trans inf_le_left))
  have hRec : Δ ≤ recurrence := inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_right))
  have hent : Δ ≤ endpoint =ᴮ bSet.of_nat (m+1) := bSet.eq_of_is_func_of_eq (hΓ.trans hSuccF) bSet.bv_refl
    (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans (inf_le_left.trans inf_le_left)))) (hΓ.trans (hSucc m le_rfl))
  have hTotal : Δ ≤ bSet.pair (bSet.of_nat (m+1)) total ∈ᴮ trace := (le_inf hent
    (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans (inf_le_left.trans inf_le_right))))).trans
      (bSet.B_ext_pair_mem_left endpoint (bSet.of_nat (m+1)))
  have hAt (j : ℕ) (hj : j ≤ m+1) :
      Δ ≤ bSet.pair (bSet.of_nat j) (modelGridPartialCut m mass j) ∈ᴮ trace := by
    induction j with
    | zero =>
      apply (le_inf (hΓ.trans hRealZero) (inf_le_right.trans (inf_le_right.trans
        (inf_le_left.trans inf_le_right)))).trans
      simp only [hZero,modelGridPartialCut]
      exact bSet.B_ext_pair_mem_right _ _
    | succ j ih =>
      have hJ : j ≤ m := by omega
      have hPrev := ih (by omega)
      have hk := ((le_inf ((hRec.trans (iInf_le _ (bSet.of_nat j)))) bSet.of_nat_mem_omega).trans
        bv_imp_elim)
      have hStep := (le_inf hk (hΓ.trans (hOrder j hJ))).trans bv_imp_elim
      refine (le_inf le_rfl hStep).trans ?_
      simp only [inf_iSup_eq']
      apply iSup_le
      intro k
      apply iSup_le
      intro p
      apply iSup_le
      intro u
      apply iSup_le
      intro w
      let A := (bSet.pair (bSet.of_nat j) k ∈ᴮ d.succ)
      let B₁ := bSet.pair (bSet.of_nat j) u ∈ᴮ trace
      let C := bSet.pair k w ∈ᴮ trace
      let D := modelCellMassValue d rule t m j p
      let F := bSet.pair (modelGridWeightKey m j p u) w ∈ᴮ d.addWeight
      let Θ := Δ ⊓ ((k ∈ᴮ bSet.omega) ⊓ ((p ∈ᴮ d.reals) ⊓ ((u ∈ᴮ d.reals) ⊓
        ((w ∈ᴮ d.reals) ⊓ ((A ⊓ (B₁ ⊓ C)) ⊓ (D ⊓ F))))))
      change Θ ≤ _
      have hΘ : Θ ≤ Δ := inf_le_left
      have hG : Θ ≤ Γ := hΘ.trans hΓ
      have hInfo : Θ ≤ (A ⊓ (B₁ ⊓ C)) ⊓ (D ⊓ F) :=
        inf_le_right.trans (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_right)))
      have hK : Θ ≤ k =ᴮ bSet.of_nat (j+1) := bSet.eq_of_is_func_of_eq (hG.trans hSuccF) bSet.bv_refl
        (hInfo.trans (inf_le_left.trans inf_le_left)) (hG.trans (hSucc j hJ))
      have hp : Θ ≤ p =ᴮ mass j := modelCellMassValue_unique (hG.trans hMassF)
        (hInfo.trans (inf_le_right.trans inf_le_left)) (hG.trans (hCell j hJ))
      have hu : Θ ≤ u =ᴮ modelGridPartialCut m mass j := bSet.eq_of_is_func_of_eq (hΘ.trans hFn)
        bSet.bv_refl (hInfo.trans (inf_le_left.trans (inf_le_right.trans inf_le_left))) (hΘ.trans hPrev)
      have hWeightKey : Θ ≤ modelGridWeightKey m j p u =ᴮ modelGridWeightKey m j (mass j) (modelGridPartialCut m mass j) :=
        bSet.pair_congr bSet.bv_refl (bSet.pair_congr bSet.bv_refl (bSet.pair_congr hp hu))
      have hw : Θ ≤ w =ᴮ modelGridPartialCut m mass (j+1) :=
        bSet.eq_of_is_func_of_eq (hG.trans hAddF) hWeightKey
          (hInfo.trans (inf_le_right.trans inf_le_right)) (hG.trans (hAdd j hJ))
      exact bSet.mem_congr (bSet.pair_congr hK hw) bSet.bv_refl
        (hInfo.trans (inf_le_left.trans (inf_le_right.trans inf_le_right)))
  exact bSet.eq_of_is_func_of_eq hFn bSet.bv_refl hTotal (hAt (m+1) le_rfl)

/-- A certified strict upper test supplies a missed lower rational
strictly below the comparison threshold. -/
def namedStrictCutBelowChecked (u : bSet B) (r : ℚ) : B :=
  ⨆ p : {p : ℚ // p < r}, (rationalTag p.val ∈ᴮ u)ᶜ

private theorem cut_with_grid_slack_cannot_be_strictly_below {Γ : B} {C : bSet B} {r slack : ℚ}
    (hC : Γ ≤ C ∈ᴮ roundedCutCarrier B)
    (hAcc : Γ ≤ checkedCut r ⊆ᴮ addCut C (checkedCut slack)) :
    Γ ≤ (namedStrictCutBelowChecked C (r-slack))ᶜ := by
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff_inf_le.mpr
  unfold namedStrictCutBelowChecked
  rw [inf_iSup_eq']
  apply iSup_le
  intro p
  let Δ := Γ ⊓ (rationalTag p.val ∈ᴮ C)ᶜ
  have hp : p.val + slack < r := by linarith [p.property]
  have hq : Δ ≤ rationalTag (p.val+slack) ∈ᴮ addCut C (checkedCut slack) :=
    bSet.mem_of_mem_subset (inf_le_left.trans hAcc) (by rw [checkedCut_mem,if_pos hp]; exact le_top)
  refine (le_inf le_rfl hq).trans ?_
  rw [addCut_mem,inf_iSup_eq']
  apply iSup_le
  intro ab
  obtain ⟨⟨a,b⟩,hab⟩ := ab
  by_cases hb : b < slack
  · have ha : p.val < a := by linarith
    have hc : Δ ⊓ ((rationalTag a ∈ᴮ C) ⊓ (rationalTag b ∈ᴮ checkedCut slack)) ≤ rationalTag p.val ∈ᴮ C :=
      (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)).trans (cut_down hC ha)
    exact (le_inf hc (inf_le_left.trans inf_le_right)).trans_eq inf_compl_eq_bot
  · rw [checkedCut_mem,if_neg hb,inf_bot_eq,inf_bot_eq]

/-- A uniform lower accuracy cut plus the mesh allowance excludes every
literal strict below witness, including one using a mixed real total. -/
theorem modelGrid_noBelow_of_accuracyLower {Γ : B} (d : ModelRiskCutNames B) (rule t : bSet B)
    (m : ℕ) (mass : ℕ → bSet B) (q : ℚ)
    (hZero : d.natZero = bSet.of_nat 0) (hRealZero : Γ ≤ d.realZero =ᴮ checkedCut 0)
    (hSuccF : Γ ≤ bSet.is_func d.succ) (hAddF : Γ ≤ bSet.is_func d.addWeight)
    (hMassF : Γ ≤ bSet.is_func d.trainMeasure)
    (hOrder : ∀ j ≤ m, Γ ≤ bSet.pair (bSet.of_nat j) (bSet.of_nat m) ∈ᴮ d.natOrder)
    (hSucc : ∀ j ≤ m, Γ ≤ bSet.pair (bSet.of_nat j) (bSet.of_nat (j+1)) ∈ᴮ d.succ)
    (hCell : ∀ j ≤ m, Γ ≤ modelCellMassValue d rule t m j (mass j))
    (hAdd : ∀ j ≤ m, Γ ≤ bSet.pair (modelGridWeightKey m j (mass j) (modelGridPartialCut m mass j))
      (modelGridPartialCut m mass (j+1)) ∈ᴮ d.addWeight)
    (hMassTyped : ∀ j ≤ m, Γ ≤ mass j ∈ᴮ roundedCutCarrier B)
    (hStrict : Γ ≤ ⨅ u : bSet B, (bSet.pair (bSet.pair (bSet.of_nat m) u) (rationalTag q) ∈ᴮ d.gridLess) ⟹
      namedStrictCutBelowChecked u (1-q-1/(m:ℚ)))
    (hAcc : Γ ≤ checkedCut (1-q) ⊆ᴮ addCut (modelGridPartialCut m mass (m+1)) (checkedCut (1/(m:ℚ)))) :
    Γ ≤ (d.below rule t (bSet.of_nat m) (rationalTag q))ᶜ := by
  have hTyped (j : ℕ) (hj : j ≤ m+1) : Γ ≤ modelGridPartialCut m mass j ∈ᴮ roundedCutCarrier B := by
    induction j with
    | zero => exact le_top.trans (checkedCut_typed 0)
    | succ j ih =>
      exact addCut_typed (ih (by omega)) (scaleCut_typed _ (hMassTyped j (by omega)))
  let C := modelGridPartialCut m mass (m+1)
  have hNot : Γ ≤ (namedStrictCutBelowChecked C (1-q-1/(m:ℚ)))ᶜ :=
    cut_with_grid_slack_cannot_be_strictly_below (hTyped (m+1) le_rfl) hAcc
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff_inf_le.mpr
  unfold ModelRiskCutNames.below gridBelowValue
  rw [inf_iSup_eq']
  apply iSup_le
  intro total
  let Δ := Γ ⊓ ((total ∈ᴮ d.reals) ⊓ (modelGridTraceValue d rule t m total ⊓
    (bSet.pair (bSet.pair (bSet.of_nat m) total) (rationalTag q) ∈ᴮ d.gridLess)))
  change Δ ≤ _
  have hΓ : Δ ≤ Γ := inf_le_left
  have hEq : Δ ≤ total =ᴮ C := modelGridTrace_sound d rule t total m mass hZero (hΓ.trans hRealZero)
    (hΓ.trans hSuccF) (hΓ.trans hAddF) (hΓ.trans hMassF) (fun j hj => hΓ.trans (hOrder j hj))
    (fun j hj => hΓ.trans (hSucc j hj)) (fun j hj => hΓ.trans (hCell j hj))
    (fun j hj => hΓ.trans (hAdd j hj)) (inf_le_right.trans (inf_le_right.trans inf_le_left))
  have hS : Δ ≤ namedStrictCutBelowChecked total (1-q-1/(m:ℚ)) :=
    (le_inf (hΓ.trans (hStrict.trans (iInf_le _ total))) (inf_le_right.trans
      (inf_le_right.trans inf_le_right))).trans bv_imp_elim
  have hExt : bSet.B_ext (fun u : bSet B => namedStrictCutBelowChecked u (1-q-1/(m:ℚ))) :=
    bSet.B_ext_iSup (h := fun _ => bSet.B_ext_neg (h := bSet.B_ext_mem_right))
  exact (le_inf ((le_inf hEq hS).trans (hExt total C)) (hΓ.trans hNot)).trans_eq inf_compl_eq_bot


set_option maxHeartbeats 1500000 in
open Fol in
private theorem modelBelow_mesh_ext (d : ModelRiskCutNames B) (rule t q : bSet B) :
    bSet.B_ext (fun m => d.below rule t m q) := by
  let args (m : bSet B) : DVec (bSet B) 20 :=
    DVec.cons rule (DVec.cons d.obsGraph (DVec.cons d.labelGraph (DVec.cons d.obsCarrier
      (DVec.cons d.labelCarrier (DVec.cons t (DVec.cons d.training (DVec.cons d.testing
      (DVec.cons d.testMeasure (DVec.cons d.reals (DVec.cons d.floor (DVec.cons m
      (DVec.cons d.trainMeasure (DVec.cons d.natOrder (DVec.cons d.succ (DVec.cons d.addWeight
      (DVec.cons d.natZero (DVec.cons d.realZero (DVec.cons d.gridLess (DVec.cons q DVec.nil)))))))))))))))))))
  have he (m : bSet B) : d.below rule t m q = boolean_realize_bounded_formula (S := V B)
      (args m) gridBelowFormula DVec.nil :=
    (gridBelowFormula_realize rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t d.training d.testing
      d.testMeasure d.reals d.floor m d.trainMeasure d.natOrder d.succ d.addWeight d.natZero d.realZero d.gridLess q).symm
  intro m n
  change (m =ᴮ n) ⊓ d.below rule t m q ≤ d.below rule t n q
  rw [he m,he n]
  have hArgs : (m =ᴮ n) ≤ ⨅ j : Fin 20, (V B).eq
      ((args m).nth j.val j.isLt) ((args n).nth j.val j.isLt) := by
    apply le_iInf
    intro j
    fin_cases j <;> first | exact le_rfl | exact bSet.bv_refl
  exact (inf_le_inf_right _ hArgs).trans
    (boolean_realize_bounded_formula_congr (inferInstance : Nonempty (V B)) _ _ gridBelowFormula DVec.nil)

/-- A checked uniform mesh comparison proves the actual upper cut.
This quantifies over all internal positive meshes and admits mixed
target and natural names. -/
theorem modelRiskUpper_of_checked_noBelow {Γ : B} (d : ModelRiskCutNames B)
    (rule threshold : bSet B) (q : ℚ)
    (hZero : d.natZero = bSet.of_nat 0)
    (hQ : Γ ≤ rationalTag q ∈ᴮ d.rationals)
    (hLt : Γ ≤ bSet.pair (rationalTag q) threshold ∈ᴮ d.ratLess)
    (hRule : Γ ≤ d.admissible rule)
    (hAll : ∀ (t : bSet B) (m : ℕ), 0 < m →
      Γ ⊓ (t ∈ᴮ d.targets) ≤ (d.below rule t (bSet.of_nat m) (rationalTag q))ᶜ) :
    Γ ≤ riskUpperValue d threshold := by
  refine le_iSup_of_le (rationalTag q) (le_inf hQ (le_inf hLt (le_iSup_of_le rule (le_inf hRule ?_))))
  apply le_iInf
  intro t
  rw [← deduction]
  let P (m : bSet B) := ((m =ᴮ d.natZero)ᶜ) ⟹ (d.below rule t m (rationalTag q))ᶜ
  have hP : bSet.B_ext P := bSet.B_ext_imp (h₁ := bSet.B_ext_neg (h := bSet.B_ext_bv_eq_left))
    (h₂ := bSet.B_ext_neg (h := modelBelow_mesh_ext d rule t (rationalTag q)))
  change Γ ⊓ (t ∈ᴮ d.targets) ≤ ⨅ m : bSet B, (m ∈ᴮ bSet.omega) ⟹ P m
  rw [omega_indexed_forall P hP]
  apply le_iInf
  intro m
  cases m with
  | zero =>
    unfold P
    rw [hZero,show ((bSet.of_nat 0 : bSet B) =ᴮ bSet.of_nat 0) = ⊤ from top_unique bSet.bv_refl,compl_top]
    rw [← deduction,inf_bot_eq]
    exact bot_le
  | succ m =>
    unfold P
    rw [← deduction]
    exact inf_le_left.trans (hAll t (m+1) (by omega))

/-- The actual rounded-cut arithmetic comparator provides the strict
certificate used by the witness discriminator. -/
theorem modelGridLessGraph_certifies_strict {Γ : B} (m : ℕ) (q : ℚ) (u : bSet B)
    (h : Γ ≤ bSet.pair (bSet.pair (bSet.of_nat m) u) (rationalTag q) ∈ᴮ modelGridLessGraph B) :
    Γ ≤ namedStrictCutBelowChecked u (1-q-1/(m:ℚ)) := by
  rw [modelGridLessGraph_mem] at h
  let r := 1-q-1/(m:ℚ)
  have hContra : (namedStrictCutBelowChecked u r)ᶜ ≤ checkedCut r ⊆ᴮ u := by
    apply cutSubset_of_checked (le_top.trans (cutName_subset _))
    intro p
    change (namedStrictCutBelowChecked u r)ᶜ ⊓ (rationalTag p ∈ᴮ (checkedCut r : bSet B)) ≤ rationalTag p ∈ᴮ u
    rw [checkedCut_mem]
    by_cases hp : p < r
    · rw [if_pos hp,inf_top_eq,namedStrictCutBelowChecked,compl_iSup]
      simpa only [compl_compl] using iInf_le
        (fun a : {a : ℚ // a < r} => ((rationalTag a.val ∈ᴮ u)ᶜ)ᶜ) ⟨p,hp⟩
    · rw [if_neg hp,inf_bot_eq]
      exact bot_le
  have hc := (h.trans inf_le_right).trans (compl_le_compl hContra)
  simpa only [compl_compl] using hc

#print axioms modelGridLessGraph_certifies_strict

#print axioms modelRiskUpper_of_checked_noBelow

#print axioms modelGrid_noBelow_of_accuracyLower

#print axioms modelCellMassValue_unique
#print axioms modelGridTrace_sound

end A4CH





