import A4NamedCircleProductProbabilityData
import A4NamedGridArithmetic
import A4CompletedProbabilityMonotonicity

/-! The last cell of each probability grid controls the actual named product risk. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open A4RationalCovers A4SectionRisk A4GridNaturalGraphs A4Probability
open MeasureTheory Filter Set Lattice
open scoped ENNReal bSet Flypitch Classical

noncomputable section

namespace A4MarkedCircle

private abbrev Sample (I : Type) := I → ℕ → Bool
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

def scalarRiskCut (I : Type) (a : ℝ) : Name I :=
  measurableRationalCutName (fun _ : Sample I => a) measurable_const

theorem scalarRiskCut_subset_reading_iff {I : Type} (a : ℝ) (f : Sample I → ℝ) (hf : Measurable f)
    (A : Set (Sample I)) (hA : MeasurableSet A) :
    ((ofSet A hA : B I) ≤ scalarRiskCut I a ⊆ᴮ measurableRationalCutName f hf) ↔
      (∀ᵐ ω ∂randomRealProductMeasure I, ω ∈ A → a ≤ f ω) := by
  rw [scalarRiskCut,measurableRationalCutName_subset_eq,ofSet_le_iff]
  rfl

private theorem natSuccessor_value {I : Type} {Γ : B I} (j : ℕ) {k : Name I}
    (h : Γ ≤ bSet.pair (bSet.of_nat j) k ∈ᴮ natSuccessorGraph I) :
    Γ ≤ k =ᴮ bSet.of_nat (j+1) := by
  apply h.trans
  rw [bSet.mem_unfold]
  change (⨆ a : {p : ℕ × ℕ // p.2 = p.1+1}, (⊤ : B I) ⊓
    (bSet.pair (bSet.of_nat j) k =ᴮ bSet.pair (bSet.of_nat a.val.1) (bSet.of_nat a.val.2))) ≤ _
  simp only [top_inf_eq]
  apply iSup_le
  intro a
  have he := bSet.pair_eq_pair_iff.mp (show
    (bSet.pair (bSet.of_nat j : Name I) k =ᴮ bSet.pair (bSet.of_nat a.val.1) (bSet.of_nat a.val.2)) ≤ _ from le_rfl)
  by_cases ha : j = a.val.1
  · simpa only [a.property,ha] using he.2
  · exact (he.1.trans_eq (bSet.of_nat_inj' ha)).trans bot_le

private theorem trainProbability_nonnegative {I : Type} {Γ : B I} (r n : ℕ) {cell p : Name I}
    (hp : Γ ≤ bSet.pair cell p ∈ᴮ markedCircleProductTrainProbabilityGraph I r n) :
    Γ ≤ scalarRiskCut I 0 ⊆ᴮ p := by
  change Γ ≤ bSet.pair cell p ∈ᴮ binaryPushforwardCompletedProbabilityGraph _ _ at hp
  have h := (hp.trans ((binaryPushforwardCompletedProbabilityGraph_pair _ _ cell p).le)).trans inf_le_right
  obtain ⟨E,N,_,_,hRead⟩ := completedBinaryProbabilityGraph_represents h
  let f (ω : Sample I) := fairBinaryRealMeasure.real (Prod.mk ω ⁻¹' E.val)
  have hf : Measurable f := (measurable_measure_prodMk_left E.property).ennreal_toReal
  have hNonneg : Γ ≤ scalarRiskCut I 0 ⊆ᴮ namedBinarySectionProbability E.val E.property := by
    change Γ ≤ scalarRiskCut I 0 ⊆ᴮ measurableRationalCutName f hf
    rw [scalarRiskCut,measurableRationalCutName_subset_eq]
    have hUniv : {x | 0 ≤ f x} = Set.univ := eq_univ_of_forall (fun _ => measureReal_nonneg)
    exact le_top.trans ((ofSet_congr hUniv (measurableSet_le measurable_const hf)
      MeasurableSet.univ).trans ofSet_univ).ge
  exact bSet.bv_rw'' (bSet.bv_symm hRead) hNonneg bSet.B_ext_subset_right

private theorem gridAddition_lower {I : Type} {Γ : B I} (m j : ℕ) (p u w : Name I) (a c : ℝ)
    (hp : Γ ≤ p ∈ᴮ dedekindCutSpace I) (hu : Γ ≤ u ∈ᴮ dedekindCutSpace I)
    (hP : Γ ≤ scalarRiskCut I a ⊆ᴮ p) (hU : Γ ≤ scalarRiskCut I c ⊆ᴮ u)
    (hStep : Γ ≤ bSet.pair (bSet.pair (bSet.of_nat m) (bSet.pair (bSet.of_nat j) (bSet.pair p u))) w
      ∈ᴮ gridWeightedAdditionGraph I) :
    Γ ≤ scalarRiskCut I (c + ((j:ℝ)/(m:ℝ))*a) ⊆ᴮ w := by
  obtain ⟨fp,hfp,hEqP⟩ := exists_dedekindSpaceReading hp
  obtain ⟨fu,hfu,hEqU⟩ := exists_dedekindSpaceReading hu
  let v := fun ω => fu ω + ((j:ℝ)/(m:ℝ)) * fp ω
  have hv : Measurable v := hfu.add (measurable_const.mul hfp)
  have hw : Γ ≤ w =ᴮ measurableRationalCutName v hv :=
    bSet.eq_of_is_func_of_eq (le_top.trans (gridWeightedAdditionGraph_is_func I))
      (bSet.pair_congr bSet.bv_refl (bSet.pair_congr bSet.bv_refl (bSet.pair_congr hEqP hEqU))) hStep
      (le_top.trans (gridWeightedAdditionGraph_mem m j fp fu hfp hfu))
  have hp' := bSet.bv_rw'' hEqP hP bSet.B_ext_subset_right
  have hu' := bSet.bv_rw'' hEqU hU bSet.B_ext_subset_right
  have hLower : Γ ≤ scalarRiskCut I (c + ((j:ℝ)/(m:ℝ))*a) ⊆ᴮ measurableRationalCutName v hv := by
    obtain ⟨A,hA,hRep⟩ := Γ.property
    have hΓ : (ofSet A hA : B I) = Γ := Subtype.ext hRep
    rw [← hΓ,scalarRiskCut_subset_reading_iff _ _ hv A hA]
    have hpAE := (scalarRiskCut_subset_reading_iff a fp hfp A hA).mp (hΓ.le.trans hp')
    have huAE := (scalarRiskCut_subset_reading_iff c fu hfu A hA).mp (hΓ.le.trans hu')
    filter_upwards [hpAE,huAE] with ω hpa hua hω
    exact add_le_add (hua hω) (mul_le_mul_of_nonneg_left (hpa hω) (by positivity))
  exact bSet.bv_rw'' (bSet.bv_symm hw) hLower bSet.B_ext_subset_right

abbrev prodCellMass {I : Type} (T : Name I) (r n : ℕ) (rule t : Name I) (m j : ℕ) (p : Name I) :=
  let d := markedCircleProductRiskNames T r n
  gridCellProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t d.training d.testing
    d.testMeasure d.reals d.floor (bSet.of_nat m) (bSet.of_nat j) d.trainMeasure p

private theorem prodCellMass_nonnegative {I : Type} {Γ : B I} (T : Name I) (r n : ℕ) (rule t : Name I)
    (m j : ℕ) (p : Name I) (h : Γ ≤ prodCellMass T r n rule t m j p) :
    Γ ≤ scalarRiskCut I 0 ⊆ᴮ p := by
  unfold prodCellMass gridCellProbabilityValue at h
  refine (le_inf le_rfl h).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro cell
  exact trainProbability_nonnegative r n (inf_le_right.trans inf_le_right)

private abbrev prodRecurrence {I : Type} (T : Name I) (r n : ℕ) (rule t : Name I) (m : ℕ) (trace : Name I) :=
  let d := markedCircleProductRiskNames T r n
  gridRecurrenceValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t d.training d.testing
    d.testMeasure d.reals d.floor (bSet.of_nat m) d.trainMeasure d.natOrder d.succ d.addWeight trace

set_option maxHeartbeats 2200000 in
private theorem prodGridStep_elim {I : Type} {Γ goal : B I} (T : Name I) (r n : ℕ) (rule t : Name I)
    (m j : ℕ) (hj : j ≤ m) (trace : Name I) (hRec : Γ ≤ prodRecurrence T r n rule t m trace)
    (hUse : ∀ {Δ : B I} (p u w : Name I), Δ ≤ Γ →
      Δ ≤ p ∈ᴮ dedekindCutSpace I → Δ ≤ u ∈ᴮ dedekindCutSpace I →
      Δ ≤ bSet.pair (bSet.of_nat j) u ∈ᴮ trace → Δ ≤ bSet.pair (bSet.of_nat (j+1)) w ∈ᴮ trace →
      Δ ≤ prodCellMass T r n rule t m j p →
      Δ ≤ bSet.pair (bSet.pair (bSet.of_nat m) (bSet.pair (bSet.of_nat j) (bSet.pair p u))) w
        ∈ᴮ gridWeightedAdditionGraph I → Δ ≤ goal) :
    Γ ≤ goal := by
  let step (k p u w : Name I) :=
    (((bSet.pair (bSet.of_nat j) k ∈ᴮ natSuccessorGraph I) ⊓
      ((bSet.pair (bSet.of_nat j) u ∈ᴮ trace) ⊓ (bSet.pair k w ∈ᴮ trace))) ⊓
      (prodCellMass T r n rule t m j p ⊓
        (bSet.pair (bSet.pair (bSet.of_nat m) (bSet.pair (bSet.of_nat j) (bSet.pair p u))) w
          ∈ᴮ gridWeightedAdditionGraph I)))
  let choices (k : Name I) := ⨆ p : Name I, (p ∈ᴮ dedekindCutSpace I) ⊓
    (⨆ u : Name I, (u ∈ᴮ dedekindCutSpace I) ⊓ (⨆ w : Name I, (w ∈ᴮ dedekindCutSpace I) ⊓ step k p u w))
  have h := hRec.trans (iInf_le _ (bSet.of_nat j))
  change Γ ≤ ((bSet.of_nat j : Name I) ∈ᴮ bSet.omega) ⟹
    ((bSet.pair (bSet.of_nat j) (bSet.of_nat m) ∈ᴮ natOrderGraph I) ⟹
      ⨆ k : Name I, (k ∈ᴮ bSet.omega) ⊓ choices k) at h
  rw [natOrderGraph_mem,if_pos hj,top_imp] at h
  have hh : Γ ≤ ⨆ k : Name I, (k ∈ᴮ bSet.omega) ⊓ choices k :=
    (le_inf h bSet.of_nat_mem_omega).trans bv_imp_elim
  refine (le_inf le_rfl hh).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro k
  unfold choices
  rw [← inf_assoc,inf_iSup_eq']
  apply iSup_le
  intro p
  rw [← inf_assoc,inf_iSup_eq']
  apply iSup_le
  intro u
  rw [← inf_assoc,inf_iSup_eq']
  apply iSup_le
  intro w
  let Δ := (((Γ ⊓ (k ∈ᴮ bSet.omega)) ⊓ (p ∈ᴮ dedekindCutSpace I)) ⊓
    (u ∈ᴮ dedekindCutSpace I)) ⊓ ((w ∈ᴮ dedekindCutSpace I) ⊓ step k p u w)
  change Δ ≤ goal
  have hBase : Δ ≤ ((Γ ⊓ (k ∈ᴮ bSet.omega)) ⊓ (p ∈ᴮ dedekindCutSpace I)) ⊓ (u ∈ᴮ dedekindCutSpace I) := inf_le_left
  have hAtom : Δ ≤ step k p u w := inf_le_right.trans inf_le_right
  have hk : Δ ≤ k =ᴮ bSet.of_nat (j+1) := natSuccessor_value j (hAtom.trans (inf_le_left.trans inf_le_left))
  have hw : Δ ≤ bSet.pair (bSet.of_nat (j+1)) w ∈ᴮ trace :=
    bSet.mem_congr (bSet.pair_congr hk bSet.bv_refl) bSet.bv_refl (hAtom.trans (inf_le_left.trans (inf_le_right.trans inf_le_right)))
  exact hUse p u w (hBase.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))
    (hBase.trans (inf_le_left.trans inf_le_right)) (hBase.trans inf_le_right)
    (hAtom.trans (inf_le_left.trans (inf_le_right.trans inf_le_left))) hw
    (hAtom.trans (inf_le_right.trans inf_le_left)) (hAtom.trans (inf_le_right.trans inf_le_right))

set_option maxHeartbeats 2300000 in
private theorem prodGridTrace_lower {I : Type} {Γ : B I} (T : Name I) (r n : ℕ) (rule t : Name I)
    (m : ℕ) (hm : 0 < m) (trace : Name I)
    (hFn : Γ ≤ bSet.is_func trace) (hZero : Γ ≤ bSet.pair (bSet.of_nat 0) (scalarRiskCut I 0) ∈ᴮ trace)
    (hRec : Γ ≤ prodRecurrence T r n rule t m trace) (a : ℝ)
    (hLast : ∀ p : Name I, Γ ⊓ prodCellMass T r n rule t m m p ≤ scalarRiskCut I a ⊆ᴮ p)
    {v : Name I} (hEnd : Γ ≤ bSet.pair (bSet.of_nat (m+1)) v ∈ᴮ trace) :
    Γ ≤ scalarRiskCut I a ⊆ᴮ v := by
  have hEarly (j : ℕ) (hj : j ≤ m) (u : Name I) :
      Γ ⊓ (bSet.pair (bSet.of_nat j) u ∈ᴮ trace) ≤ scalarRiskCut I 0 ⊆ᴮ u := by
    induction j generalizing u with
    | zero =>
      let Δ := Γ ⊓ (bSet.pair (bSet.of_nat 0) u ∈ᴮ trace)
      have hu : Δ ≤ scalarRiskCut I 0 =ᴮ u :=
        bSet.eq_of_is_func_of_eq (inf_le_left.trans hFn) bSet.bv_refl (inf_le_left.trans hZero) inf_le_right
      have hz : Δ ≤ scalarRiskCut I 0 ⊆ᴮ scalarRiskCut I 0 := by
        rw [bSet.subset_unfold']
        exact le_iInf (fun _ => deduction.mp inf_le_right)
      exact bSet.bv_rw'' hu hz bSet.B_ext_subset_right
    | succ j ih =>
      let Δ := Γ ⊓ (bSet.pair (bSet.of_nat (j+1)) u ∈ᴮ trace)
      change Δ ≤ _
      refine prodGridStep_elim T r n rule t m j (by omega) trace (inf_le_left.trans hRec)
        (fun p v w hΔ hP hV hIn hOut hMass hStep => ?_)
      have hNonneg := prodCellMass_nonnegative T r n rule t m j p hMass
      have hPrev := (le_inf (hΔ.trans inf_le_left) hIn).trans (ih (by omega) v)
      have hNew := gridAddition_lower m j p v w 0 0 hP hV hNonneg hPrev hStep
      simp only [mul_zero,add_zero] at hNew
      have he := bSet.eq_of_is_func_of_eq (hΔ.trans (inf_le_left.trans hFn)) bSet.bv_refl hOut (hΔ.trans inf_le_right)
      exact bSet.bv_rw'' he hNew bSet.B_ext_subset_right
  refine prodGridStep_elim T r n rule t m m le_rfl trace hRec
    (fun p u w hΔ hP hU hIn hOut hMass hStep => ?_)
  have hLower := (le_inf hΔ hMass).trans (hLast p)
  have hPrev := (le_inf hΔ hIn).trans (hEarly m le_rfl u)
  have hNew := gridAddition_lower m m p u w a 0 hP hU hLower hPrev hStep
  have hmR : (m:ℝ) ≠ 0 := by positivity
  simp only [div_self hmR,one_mul,zero_add] at hNew
  have he := bSet.eq_of_is_func_of_eq (hΔ.trans hFn) bSet.bv_refl hOut (hΔ.trans hEnd)
  exact bSet.bv_rw'' he hNew bSet.B_ext_subset_right

private theorem gridLess_impossible {I : Type} {Γ : B I} (m : ℕ) (q : ℚ) (v : Name I)
    (hReal : Γ ≤ v ∈ᴮ dedekindCutSpace I)
    (hLower : Γ ≤ scalarRiskCut I (1-(q:ℝ)) ⊆ᴮ v)
    (hStrict : Γ ≤ bSet.pair (bSet.pair (bSet.of_nat m) v) (rationalNameTag q) ∈ᴮ gridLessGraph I) :
    Γ ≤ ⊥ := by
  obtain ⟨f,hf,hRead⟩ := exists_dedekindSpaceReading hReal
  have hLo := bSet.bv_rw'' hRead hLower bSet.B_ext_subset_right
  have hHi := bSet.mem_congr (bSet.pair_congr (bSet.pair_congr bSet.bv_refl hRead) bSet.bv_refl)
    bSet.bv_refl hStrict
  rw [gridLessGraph_mem] at hHi
  let X : Set (Sample I) := {ω | 1-(q:ℝ) ≤ f ω}
  let Y : Set (Sample I) := {ω | f ω + 1/(m:ℝ) < 1-(q:ℝ)}
  have hX : MeasurableSet X := measurableSet_le measurable_const hf
  have hY : MeasurableSet Y := measurableSet_lt (hf.add measurable_const) measurable_const
  rw [scalarRiskCut,measurableRationalCutName_subset_eq] at hLo
  have hEmpty : X ∩ Y = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ω ⟨hx,hy⟩
    have hinv : 0 ≤ (1/(m:ℝ)) := by positivity
    exact (not_lt_of_ge (hx.trans (le_add_of_nonneg_right hinv))) hy
  have h := le_inf hLo hHi
  change Γ ≤ (ofSet X hX : B I) ⊓ ofSet Y hY at h
  rw [← ofSet_inter] at h
  exact h.trans_eq ((ofSet_congr hEmpty _ MeasurableSet.empty).trans ofSet_empty)

set_option maxHeartbeats 2000000 in
/-- A lower bound on every actual last-cell mass rules out the named strict
grid witness at a positive checked mesh. -/
theorem markedCircleProduct_below_false_of_lastCell {I : Type} {Γ : B I} (T : Name I)
    (r n : ℕ) (rule t : Name I) (m : ℕ) (hm : 0 < m) (q : ℚ)
    (hLast : ∀ p : Name I, Γ ⊓ prodCellMass T r n rule t m m p ≤ scalarRiskCut I (1-(q:ℝ)) ⊆ᴮ p) :
    Γ ≤ ((markedCircleProductRiskNames T r n).below rule t (bSet.of_nat m) (rationalNameTag q))ᶜ := by
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff_inf_le.mpr
  unfold RiskCutNames.below ModelRiskCutNames.below gridBelowValue
  rw [inf_iSup_eq']
  apply iSup_le
  intro total
  let d := markedCircleProductRiskNames T r n
  let grid := probabilityGridValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t d.training d.testing
    d.testMeasure d.reals d.floor (bSet.of_nat m) d.trainMeasure d.natOrder d.succ d.addWeight d.natZero d.realZero total
  let strict := (bSet.pair (bSet.pair (bSet.of_nat m) total) (rationalNameTag q) ∈ᴮ d.gridLess)
  change Γ ⊓ ((total ∈ᴮ d.reals) ⊓ (grid ⊓ strict)) ≤ ⊥
  rw [inf_comm grid strict,← inf_assoc,← inf_assoc]
  unfold grid probabilityGridValue
  rw [inf_iSup_eq']
  apply iSup_le
  intro trace
  rw [inf_iSup_eq']
  apply iSup_le
  intro endpoint
  let Δ := ((Γ ⊓ (total ∈ᴮ d.reals)) ⊓ strict) ⊓ ((endpoint ∈ᴮ bSet.omega) ⊓
    ((bSet.is_func trace ⊓ (bSet.pair d.natZero d.realZero ∈ᴮ trace)) ⊓
      (((bSet.pair (bSet.of_nat m) endpoint ∈ᴮ d.succ) ⊓ (bSet.pair endpoint total ∈ᴮ trace)) ⊓
        prodRecurrence T r n rule t m trace)))
  change Δ ≤ ⊥
  have hL : Δ ≤ (Γ ⊓ (total ∈ᴮ d.reals)) ⊓ strict := inf_le_left
  have hR : Δ ≤ (bSet.is_func trace ⊓ (bSet.pair d.natZero d.realZero ∈ᴮ trace)) ⊓
      (((bSet.pair (bSet.of_nat m) endpoint ∈ᴮ d.succ) ⊓ (bSet.pair endpoint total ∈ᴮ trace)) ⊓
        prodRecurrence T r n rule t m trace) := inf_le_right.trans inf_le_right
  have hEndpoint : Δ ≤ endpoint =ᴮ bSet.of_nat (m+1) :=
    natSuccessor_value m (hR.trans (inf_le_right.trans (inf_le_left.trans inf_le_left)))
  have hAt : Δ ≤ bSet.pair (bSet.of_nat (m+1)) total ∈ᴮ trace :=
    bSet.mem_congr (bSet.pair_congr hEndpoint bSet.bv_refl) bSet.bv_refl
      (hR.trans (inf_le_right.trans (inf_le_left.trans inf_le_right)))
  have hNum := prodGridTrace_lower T r n rule t m hm trace (hR.trans (inf_le_left.trans inf_le_left))
    (hR.trans (inf_le_left.trans inf_le_right)) (hR.trans (inf_le_right.trans inf_le_right)) (1-(q:ℝ))
    (fun p => (inf_le_inf_right _ (hL.trans (inf_le_left.trans inf_le_left))).trans (hLast p)) hAt
  exact gridLess_impossible m q total (hL.trans (inf_le_left.trans inf_le_right)) hNum (hL.trans inf_le_right)

#print axioms markedCircleProduct_below_false_of_lastCell

end A4MarkedCircle
