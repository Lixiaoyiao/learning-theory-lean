import A4CompletedProbabilityCover

/-! A good training draw lies in the final cell at every positive mesh.
This yields the uniform risk upper cut for the actual named experiment. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open A4RationalCovers A4SectionRisk A4GridNaturalGraphs A4Probability Fol
open MeasureTheory Set Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4MarkedCircle

private abbrev Sample (I : Type) := I → ℕ → Bool
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

private def gridBelowInputs {I : Type} (d : RiskCutNames I) (rule t m q : Name I) : DVec (Name I) 20 :=
  DVec.cons rule (DVec.cons d.obsGraph (DVec.cons d.labelGraph (DVec.cons d.obsCarrier (DVec.cons d.labelCarrier (DVec.cons t (DVec.cons d.training (DVec.cons d.testing (DVec.cons d.testMeasure (DVec.cons d.reals (DVec.cons d.floor (DVec.cons m (DVec.cons d.trainMeasure (DVec.cons d.natOrder (DVec.cons d.succ (DVec.cons d.addWeight (DVec.cons d.natZero (DVec.cons d.realZero (DVec.cons d.gridLess (DVec.cons q (DVec.nil))))))))))))))))))))

private theorem gridBelowInputs_realize {I : Type} (d : RiskCutNames I) (rule t m q : Name I) :
    boolean_realize_bounded_formula (S := V (B I)) (gridBelowInputs d rule t m q) gridBelowFormula DVec.nil =
      d.below rule t m q :=
  gridBelowFormula_realize _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

set_option maxHeartbeats 1200000 in
private theorem below_ext_mesh {I : Type} (d : RiskCutNames I) (rule t q : Name I) :
    bSet.B_ext (fun m => d.below rule t m q) := by
  intro x y
  change (x =ᴮ y) ⊓ d.below rule t x q ≤ d.below rule t y q
  rw [← gridBelowInputs_realize,← gridBelowInputs_realize]
  have hVec : (x =ᴮ y) ≤ ⨅ j : Fin 20, (V (B I)).eq
      ((gridBelowInputs d rule t x q).nth j.val j.isLt) ((gridBelowInputs d rule t y q).nth j.val j.isLt) := by
    apply le_iInf
    intro j
    fin_cases j <;> first | exact le_rfl | exact bSet.bv_refl
  exact (inf_le_inf_right _ hVec).trans
    (boolean_realize_bounded_formula_congr (inferInstance : Nonempty (V (B I))) _ _ gridBelowFormula DVec.nil)

private theorem allPositiveMeshes_lookup {I : Type} {Γ : B I} (d : RiskCutNames I) (rule t q : Name I)
    (hNatZero : d.natZero = bSet.of_nat 0)
    (h : ∀ m : ℕ, 0 < m → Γ ≤ (d.below rule t (bSet.of_nat m) q)ᶜ) :
    Γ ≤ ⨅ m : Name I, (m ∈ᴮ bSet.omega) ⟹ (((m =ᴮ d.natZero)ᶜ) ⟹ (d.below rule t m q)ᶜ) := by
  have hExt : bSet.B_ext (fun m => ((m =ᴮ d.natZero)ᶜ) ⟹ (d.below rule t m q)ᶜ) :=
    bSet.B_ext_imp (h₁ := bSet.B_ext_neg (h := bSet.B_ext_bv_eq_left))
      (h₂ := bSet.B_ext_neg (h := below_ext_mesh d rule t q))
  refine (le_iInf fun i : (bSet.omega : Name I).type => ?_).trans
    (bSet.bounded_forall (v := (bSet.omega : Name I)) (h_congr := hExt)).le
  let j : ℕ := i.down
  change Γ ≤ (⊤ : B I) ⟹ ((((bSet.of_nat j : Name I) =ᴮ d.natZero)ᶜ) ⟹ (d.below rule t (bSet.of_nat j) q)ᶜ)
  rw [top_imp,← _root_.deduction]
  by_cases hj : j = 0
  · have he : ((bSet.of_nat j : Name I) =ᴮ d.natZero) = (⊤ : B I) := by
      rw [hNatZero,hj]
      exact top_le_iff.mp bSet.bv_refl
    rw [he,compl_top,inf_bot_eq]
    exact bot_le
  · exact inf_le_left.trans (h j (Nat.pos_of_ne_zero hj))

set_option maxHeartbeats 2100000 in
theorem markedCircleProduct_lastCell_lower_of_probabilityOne {I : Type} {Γ : B I} (T : Name I)
    (r n : ℕ) (rule t : Name I) (bad excluded pBad : Name I) (q : ℚ)
    (hBad : Γ ≤ bSet.pair bad pBad ∈ᴮ markedCircleProductTrainProbabilityGraph I r n)
    (hNull : Γ ≤ excluded ∈ᴮ markedCircleProductTrainNullFamily I r n)
    (hCap : Γ ≤ pBad ⊆ᴮ scalarRiskCut I (q:ℝ))
    (hGood : let d := markedCircleProductRiskNames T r n
      ∀ s : Name I, ((Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ bad)ᶜ) ⊓ (s ∈ᴮ excluded)ᶜ ≤
        sectionProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s d.testing d.testMeasure
          (scalarRiskCut I 1))
    (m : ℕ) (p : Name I) :
    Γ ⊓ prodCellMass T r n rule t m m p ≤ scalarRiskCut I (1-(q:ℝ)) ⊆ᴮ p := by
  let d := markedCircleProductRiskNames T r n
  unfold prodCellMass gridCellProbabilityValue
  rw [inf_iSup_eq']
  apply iSup_le
  intro cell
  let cellSpec := gridCellValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t d.training d.testing
    d.testMeasure d.reals d.floor (bSet.of_nat m) (bSet.of_nat m) cell
  let Δ := Γ ⊓ (cellSpec ⊓ (bSet.pair cell p ∈ᴮ d.trainMeasure))
  change Δ ≤ _
  have hΔ : Δ ≤ Γ := inf_le_left
  have hMass : Δ ≤ bSet.pair cell p ∈ᴮ d.trainMeasure := inf_le_right.trans inf_le_right
  have hSpec : Δ ≤ cellSpec := inf_le_right.trans inf_le_left
  have hTotal : Δ ≤ bSet.is_total (binaryCarrier I) d.training (markedCircleProductTrainDecodeGraph I r n) :=
    le_top.trans ((markedCircleProductTrainDecodeGraph_is_function I r n).trans (inf_le_left.trans inf_le_right))
  have hOne : (⊤ : B I) ≤ scalarRiskCut I 1 ∈ᴮ d.reals := by
    change _ ≤ _ ∈ᴮ dedekindCutSpace I
    rw [scalarRiskCut,dedekindCutSpace_mem,measurableRationalCut_isDedekind]
  have hFloor : (⊤ : B I) ≤ bSet.pair (bSet.pair (bSet.of_nat m) (scalarRiskCut I 1)) (bSet.of_nat m) ∈ᴮ d.floor := by
    change (⊤ : B I) ≤ _ ∈ᴮ floorGraph I
    rw [scalarRiskCut,floorGraph_mem]
    have hTop : {ω : Sample I | ⌊(m:ℝ)*1⌋₊ = m} = Set.univ := by
      ext ω
      simp only [Set.mem_setOf_eq,mul_one,Nat.floor_natCast,Set.mem_univ]
    exact (ofSet_congr (μ := randomRealProductMeasure I) hTop _ MeasurableSet.univ).ge
  refine binaryPushforwardCompletedProbabilityGraph_lower_of_cover d.training
    (markedCircleProductTrainDecodeGraph I r n) (q:ℝ) hTotal hMass (hΔ.trans hBad) (hΔ.trans hNull) ?_ (hΔ.trans hCap)
  intro s
  let Θ := Δ ⊓ (s ∈ᴮ d.training)
  let excludedOr := (s ∈ᴮ bad) ⊔ (s ∈ᴮ excluded)
  change Θ ≤ (s ∈ᴮ cell) ⊔ excludedOr
  refine guarded_cases (e := excludedOr) (inf_le_right.trans le_sup_right) ?_
  let Ξ := Θ ⊓ excludedOrᶜ
  have hΓ : Ξ ≤ Γ := inf_le_left.trans (inf_le_left.trans hΔ)
  have hT : Ξ ≤ s ∈ᴮ d.training := inf_le_left.trans inf_le_right
  have hE : Ξ ≤ (s ∈ᴮ excluded)ᶜ := inf_le_right.trans (compl_le_compl le_sup_right)
  have hB : Ξ ≤ (s ∈ᴮ bad)ᶜ := inf_le_right.trans (compl_le_compl le_sup_left)
  have hScore := (le_inf (le_inf (le_inf hΓ hT) hB) hE).trans (hGood s)
  let P := (s ∈ᴮ d.training) ⊓ ⨆ c : Name I, (c ∈ᴮ d.reals) ⊓
    (sectionProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s d.testing d.testMeasure c ⊓
      (bSet.pair (bSet.pair (bSet.of_nat m) c) (bSet.of_nat m) ∈ᴮ d.floor))
  have hValue : Ξ ≤ P :=
    le_inf hT (le_iSup_of_le (scalarRiskCut I 1) (le_inf (le_top.trans hOne) (le_inf hScore (le_top.trans hFloor))))
  have hImpl : Ξ ≤ P ⟹ (s ∈ᴮ cell) := by
    have he : Ξ ≤ ((s ∈ᴮ cell) ⟹ P) ⊓ (P ⟹ (s ∈ᴮ cell)) :=
      inf_le_left.trans (inf_le_left.trans (hSpec.trans (iInf_le _ s)))
    exact he.trans inf_le_right
  exact ((le_inf hImpl hValue).trans bv_imp_elim).trans le_sup_left

/-- The good-training success bound excludes a strict risk-grid witness
at every positive internal natural mesh. -/
theorem markedCircleProduct_allMeshes_of_probabilityOne {I : Type} {Γ : B I} (T : Name I)
    (r n : ℕ) (rule t : Name I) (bad excluded pBad : Name I) (q : ℚ)
    (hBad : Γ ≤ bSet.pair bad pBad ∈ᴮ markedCircleProductTrainProbabilityGraph I r n)
    (hNull : Γ ≤ excluded ∈ᴮ markedCircleProductTrainNullFamily I r n)
    (hCap : Γ ≤ pBad ⊆ᴮ scalarRiskCut I (q:ℝ))
    (hGood : let d := markedCircleProductRiskNames T r n
      ∀ s : Name I, ((Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ bad)ᶜ) ⊓ (s ∈ᴮ excluded)ᶜ ≤
        sectionProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s d.testing d.testMeasure
          (scalarRiskCut I 1)) :
    let d := markedCircleProductRiskNames T r n
    Γ ≤ ⨅ mesh : Name I, (mesh ∈ᴮ bSet.omega) ⟹ (((mesh =ᴮ d.natZero)ᶜ) ⟹
      (d.below rule t mesh (rationalNameTag q))ᶜ) :=
  allPositiveMeshes_lookup _ rule t _ rfl (fun m hm =>
    markedCircleProduct_below_false_of_lastCell T r n rule t m hm q
      (markedCircleProduct_lastCell_lower_of_probabilityOne T r n rule t bad excluded pBad q hBad hNull hCap hGood m))

/-- The fixed admissible rule and its targetwise grid bound supply the
actual Boolean-valued strict risk upper cut. -/
theorem markedCircleProduct_riskUpper_of_allMeshes {I : Type} {Γ : B I} (T : Name I)
    (r n : ℕ) (rule : Name I) (q bound : ℚ) (hLt : q < bound)
    (hAdm : Γ ≤ (markedCircleProductRiskNames T r n).admissible rule)
    (hAll : let d := markedCircleProductRiskNames T r n
      ∀ t : Name I, Γ ⊓ (t ∈ᴮ d.targets) ≤ ⨅ mesh : Name I,
        (mesh ∈ᴮ bSet.omega) ⟹ (((mesh =ᴮ d.natZero)ᶜ) ⟹ (d.below rule t mesh (rationalNameTag q))ᶜ)) :
    Γ ≤ riskUpperValue (markedCircleProductRiskNames T r n) (rationalNameTag bound) := by
  unfold riskUpperValue
  refine le_iSup_of_le (rationalNameTag q) (le_inf (le_top.trans (bSet.mem_mk' (rationalNameCarrier I) q))
    (le_inf ?_ (le_iSup_of_le rule (le_inf hAdm ?_))))
  · change Γ ≤ bSet.pair (rationalNameTag q) (rationalNameTag bound) ∈ᴮ ratLessGraph I
    rw [ratLessGraph_mem,if_pos hLt]
    exact le_top
  · exact le_iInf (fun t => _root_.deduction.mp (hAll t))

#print axioms markedCircleProduct_lastCell_lower_of_probabilityOne
#print axioms markedCircleProduct_allMeshes_of_probabilityOne
#print axioms markedCircleProduct_riskUpper_of_allMeshes

end A4MarkedCircle
