import A4NamedCircleLowerScore
import A4NamedCircleProductProbabilityBorel
import A4NamedGridArithmetic

/-! Actual named grid cells and their completed probabilities from a
single jointly measurable representation of the learner's success score. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open A4Probability A4RationalCovers A4SectionRisk A4CodedNull A4GridNaturalGraphs
open MeasureTheory Set Filter Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4MarkedCircle

private abbrev Stream := ℕ → Bool
private abbrev Sample (I : Type) := I → Stream
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

private theorem successAt_train_ext {I : Type} (rule obs lab A Y t x : Name I) :
    bSet.B_ext (fun s => successAtValue rule obs lab A Y t s x) := by
  unfold successAtValue
  have hKey (s u : Name I) : (s =ᴮ u) ≤ bSet.pair t (bSet.pair s x) =ᴮ bSet.pair t (bSet.pair u x) :=
    bSet.pair_congr bSet.bv_refl (bSet.pair_congr le_rfl bSet.bv_refl)
  exact bSet.B_ext_iSup (h := fun a => bSet.B_ext_inf bSet.B_ext_const
    (bSet.B_ext_iSup (h := fun y => bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_inf (bSet.B_ext_inf
      (bSet.B_ext_term _ _ bSet.B_ext_pair_mem_left (fun h => h.trans (hKey _ _)))
      (bSet.B_ext_term _ _ bSet.B_ext_pair_mem_left (fun h => h.trans (hKey _ _))))
      (bSet.B_ext_term _ _ bSet.B_ext_pair_mem_left (fun h =>
        bSet.pair_congr (bSet.pair_congr h bSet.bv_refl) bSet.bv_refl))))))

private theorem successSection_train_congr {I : Type} (rule obs lab A Y t X : Name I) {s u : Name I}
    {Γ : B I} (h : Γ ≤ s =ᴮ u) :
    Γ ≤ actualSuccessSection rule obs lab A Y t s X =ᴮ actualSuccessSection rule obs lab A Y t u X := by
  rw [bSet.bv_eq_unfold']
  simp only [actualSuccessSection_mem]
  refine le_inf (le_iInf fun x => ?_) (le_iInf fun x => ?_)
  · rw [← deduction]
    exact le_inf (inf_le_right.trans inf_le_left)
      ((le_inf (inf_le_left.trans h) (inf_le_right.trans inf_le_right)).trans
        (successAt_train_ext rule obs lab A Y t x s u))
  · rw [← deduction]
    exact le_inf (inf_le_right.trans inf_le_left)
      ((le_inf (inf_le_left.trans (bSet.bv_symm h)) (inf_le_right.trans inf_le_right)).trans
        (successAt_train_ext rule obs lab A Y t x u s))

private def scoreCellValue {I : Type} (T : Name I) (n : ℕ) (rule t : Name I) (m j : ℕ) (s : Name I) : B I :=
  let d := markedCircleRiskNames T n
  ⨆ p : Name I, (p ∈ᴮ d.reals) ⊓
    (sectionProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s d.testing d.testMeasure p ⊓
      (bSet.pair (bSet.pair (bSet.of_nat m) p) (bSet.of_nat j) ∈ᴮ d.floor))

private theorem scoreCell_ext {I : Type} (T : Name I) (n : ℕ) (rule t : Name I) (m j : ℕ) :
    bSet.B_ext (scoreCellValue T n rule t m j) := by
  unfold scoreCellValue
  simp only [sectionProbabilityValue_actualLookup]
  exact bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_inf
    (bSet.B_ext_term _ _ bSet.B_ext_pair_mem_left (successSection_train_congr _ _ _ _ _ _ _)) bSet.B_ext_const))

private def scoreGridCell {I : Type} (T : Name I) (n : ℕ) (rule t : Name I) (m j : ℕ) : Name I :=
  bSet.subset.mk (u := (markedCircleRiskNames T n).training)
    (fun i => scoreCellValue T n rule t m j ((markedCircleRiskNames T n).training.func i))

private theorem scoreGridCell_mem {I : Type} (T : Name I) (n : ℕ) (rule t : Name I) (m j : ℕ) (s : Name I) :
    (s ∈ᴮ scoreGridCell T n rule t m j) =
      (s ∈ᴮ (markedCircleRiskNames T n).training) ⊓ scoreCellValue T n rule t m j s :=
  A4Borel.comprehension_mem_value _ _ (scoreCell_ext T n rule t m j) s

private def coveredBinaryName {I : Type} (c : Name I) : Name I :=
  bSet.subset.mk (u := binaryCarrier I) (fun i => randomNullCodeCovers c ((binaryCarrier I).func i))

private theorem coveredBinaryName_mem {I : Type} (c z : Name I) :
    (z ∈ᴮ coveredBinaryName c) = (z ∈ᴮ binaryCarrier I) ⊓ randomNullCodeCovers c z :=
  A4Borel.comprehension_mem_value _ _ (randomNullCodeCovers_real_congr c) z

private theorem coveredBinaryName_null {I : Type} (c : Name I) {Γ : B I} (h : Γ ≤ randomNullCodeValid c) :
    Γ ≤ randomCodedNull (coveredBinaryName c) := by
  refine le_iSup_of_le c (le_inf h (le_iInf fun z => ?_))
  rw [coveredBinaryName_mem,← deduction]
  exact inf_le_right.trans inf_le_right

private theorem scoreCell_compare {I : Type} (T : Name I) (n : ℕ) (rule t s p : Name I) (m j : ℕ)
    {Γ : B I} (hReal : Γ ≤ p ∈ᴮ dedekindCutSpace I)
    (h : let d := markedCircleRiskNames T n
      Γ ≤ sectionProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s d.testing d.testMeasure p) :
    Γ ⊓ scoreCellValue T n rule t m j s = Γ ⊓
      (bSet.pair (bSet.pair (bSet.of_nat m) p) (bSet.of_nat j) ∈ᴮ floorGraph I) := by
  let d := markedCircleRiskNames T n
  let floor (p : Name I) := bSet.pair (bSet.pair (bSet.of_nat m) p) (bSet.of_nat j) ∈ᴮ floorGraph I
  let prob (r : Name I) :=
    sectionProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s d.testing d.testMeasure r
  let cell (r : Name I) := (r ∈ᴮ dedekindCutSpace I) ⊓ (prob r ⊓ floor r)
  change Γ ⊓ (⨆ r : Name I, cell r) = Γ ⊓ floor p
  apply le_antisymm
  · apply le_inf inf_le_left
    rw [inf_iSup_eq']
    refine iSup_le fun r => ?_
    let Δ := Γ ⊓ cell r
    have hG (a : Name I) := markedCircleRiskNames_sectionProbability T n rule t s a
    have hFunc := (markedCircleCompletedProbabilityGraph_is_function I).trans (inf_le_left.trans inf_le_left)
    have hEq : Δ ≤ r =ᴮ p :=
      bSet.eq_of_is_func_of_eq (le_top.trans hFunc) bSet.bv_refl
        ((inf_le_right.trans (inf_le_right.trans inf_le_left)).trans_eq (hG r))
        ((inf_le_left.trans h).trans_eq (hG p))
    exact bSet.mem_congr (bSet.pair_congr (bSet.pair_congr bSet.bv_refl hEq) bSet.bv_refl) bSet.bv_refl
      (inf_le_right.trans (inf_le_right.trans inf_le_right))
  · exact le_inf inf_le_left (le_iSup_of_le p
      (le_inf (inf_le_left.trans hReal) (le_inf (inf_le_left.trans h) inf_le_right)))

/-- Every floor cell of a target's actual named probability grid has the
mass of the corresponding measurable cell of one joint score. -/
theorem markedCircleAdmissible_grid_cells {I : Type} (T : Name I) (n : ℕ) (rule t : Name I)
    {Γ : B I} (hRule : Γ ≤ (markedCircleRiskNames T n).admissible rule)
    (ht : Γ ≤ t ∈ᴮ (markedCircleRiskNames T n).targets) :
    let d := markedCircleRiskNames T n
    ∃ success : (Sample I × Stream) → ℝ, ∃ hs : Measurable success, ∃ c : Name I,
      (∀ x, 0 ≤ success x ∧ success x ≤ 1) ∧ (Γ ≤ randomNullCodeValid c) ∧
      (∀ (F : BinaryReading I) (p : Name I),
        let z := binaryReadingName F
        let xs := namedMarkedCircleIIDReading n F
        Γ ⊓ (randomNullCodeCovers c z)ᶜ ⊓
          sectionProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t xs d.testing d.testMeasure p ≤
          p =ᴮ measurableRationalCutName (fun ω => success (ω,F.val ω))
            (hs.comp (measurable_id.prodMk F.property))) ∧
      ∀ m j : ℕ,
        let E : SectionData I := ⟨{x | ⌊(m:ℝ)*success x⌋₊ = j},
          ((measurable_const.mul hs).nat_floor) (measurableSet_singleton j)⟩
        Γ ≤ gridCellProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t d.training
          d.testing d.testMeasure d.reals d.floor (bSet.of_nat m) (bSet.of_nat j) d.trainMeasure
          (namedBinarySectionProbability E.val E.property) := by
  let d := markedCircleRiskNames T n
  let decoder := markedCircleIIDDecodeGraph I n
  obtain ⟨success,hs,c,hUnit,hCode,hScore⟩ := markedCircleAdmissible_joint_score T n rule t hRule ht
  obtain ⟨N,hN,hLookup⟩ := markedCircleAdmissible_probability_off_exception T n rule t hRule ht
  let exceptions (i : ℕ) := if i = 0 then binaryDecoderPreimage decoder N else coveredBinaryName c
  have hNull (i : ℕ) : Γ ≤ randomCodedNull (exceptions i) := by
    by_cases h : i = 0
    · simpa only [exceptions,h,if_pos] using
        (hN.trans ((markedCircleIIDNullFamily_mem n N).le.trans inf_le_right))
    · simpa only [exceptions,h,if_neg] using coveredBinaryName_null c hCode
  obtain ⟨c',hc',hCover⟩ := countable_named_union_cover exceptions hNull
  let M := coveredBinaryName c'
  have hM : Γ ≤ M ∈ᴮ binaryCodedNullFamily I := by
    rw [binaryCodedNullFamily_mem]
    exact le_inf bSet.subset.mk_subset (coveredBinaryName_null c' hc')
  refine ⟨success,hs,c,hUnit,hCode,hScore,fun m j => ?_⟩
  let E : SectionData I := ⟨{x | ⌊(m:ℝ)*success x⌋₊ = j},
    ((measurable_const.mul hs).nat_floor) (measurableSet_singleton j)⟩
  let C := scoreGridCell T n rule t m j
  let P := binaryDecoderPreimage decoder C
  have hB := le_top.trans (namedBinarySection_mem_binaryBorel E) (a := Γ)
  have hOff : Γ ≤ ⨅ z : Name I, (z ∈ᴮ binaryCarrier I) ⟹ ((z ∈ᴮ M)ᶜ ⟹
      bihimp (z ∈ᴮ P) (z ∈ᴮ namedBinarySection E.val E.property)) := by
    refine le_iInf fun z => ?_
    rw [← deduction,← deduction]
    let Δ := Γ ⊓ (z ∈ᴮ binaryCarrier I) ⊓ (z ∈ᴮ M)ᶜ
    change Δ ≤ _
    have hΓ : Δ ≤ Γ := inf_le_left.trans inf_le_left
    have hz : Δ ≤ z ∈ᴮ binaryCarrier I := inf_le_left.trans inf_le_right
    obtain ⟨f,hf,hRead⟩ := binaryName_measurable_representation z hz
    let F : BinaryReading I := ⟨f,hf⟩
    let v := binaryReadingName F
    let xs := namedMarkedCircleIIDReading n F
    have hOut (i : ℕ) : Δ ≤ (v ∈ᴮ exceptions i)ᶜ := by
      rw [← imp_bot,← deduction]
      have hIn : Δ ⊓ (v ∈ᴮ exceptions i) ≤ z ∈ᴮ exceptions i :=
        bSet.mem_congr (bSet.bv_symm (inf_le_left.trans hRead)) bSet.bv_refl inf_le_right
      have hHits : Δ ⊓ (v ∈ᴮ exceptions i) ≤ z ∈ᴮ M := by
        rw [coveredBinaryName_mem]
        exact le_inf (inf_le_left.trans hz) ((le_inf (inf_le_left.trans hΓ) hIn).trans (hCover i z))
      exact (le_inf hHits (inf_le_left.trans inf_le_right)).trans inf_compl_eq_bot.le
    have hv : Δ ≤ v ∈ᴮ binaryCarrier I := le_top.trans (measuredBinaryPoint_mem_carrier f hf)
    have hOutN : Δ ≤ (xs ∈ᴮ N)ᶜ := by
      have h := hOut 0
      change Δ ≤ (v ∈ᴮ binaryDecoderPreimage decoder N)ᶜ at h
      rwa [show (v ∈ᴮ binaryDecoderPreimage decoder N) = (xs ∈ᴮ N)
        from markedCircleIIDPreimage_mem_reading n N F] at h
    have hOutC : Δ ≤ (randomNullCodeCovers c v)ᶜ := by
      have h := hOut 1
      rw [← imp_bot,← deduction]
      exact (le_inf (le_inf (inf_le_left.trans hv) inf_le_right)
        (inf_le_left.trans (by simpa only [exceptions,Nat.one_ne_zero,if_false,coveredBinaryName_mem] using h))).trans
          inf_compl_eq_bot.le
    have hx : Δ ≤ xs ∈ᴮ d.training := le_top.trans (namedMarkedCircleIIDReading_mem n F)
    have hP := (le_inf (le_inf hΓ hx) hOutN).trans (hLookup xs)
    have hExt : bSet.B_ext (fun p : Name I => (p ∈ᴮ d.reals) ⊓
        sectionProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t xs d.testing d.testMeasure p) := by
      simp only [sectionProbabilityValue_actualLookup]
      exact bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_right
    obtain ⟨p,hp⟩ := bSet.exists_convert hP hExt
    have hNumeric := (le_inf (le_inf hΓ hOutC) (hp.trans inf_le_right)).trans (hScore F p)
    let g (ω : Sample I) := success (ω,f ω)
    have hg : Measurable g := hs.comp (measurable_id.prodMk hf)
    have hFloor : Δ ⊓ (bSet.pair (bSet.pair (bSet.of_nat m) p) (bSet.of_nat j) ∈ᴮ floorGraph I) =
        Δ ⊓ (v ∈ᴮ namedBinarySection E.val E.property) := by
      rw [show v = measurableBinaryName f hf from rfl,namedBinarySection_mem_measuredPoint]
      have hh : (bSet.pair (bSet.pair (bSet.of_nat m) (measurableRationalCutName g hg)) (bSet.of_nat j) ∈ᴮ floorGraph I) =
          (ofSet ((fun ω => (ω,f ω)) ⁻¹' E.val) (E.property.preimage (measurable_id.prodMk hf)) : B I) :=
        floorGraph_mem m j g hg
      rw [← hh]
      refine le_antisymm ?_ ?_
      · exact le_inf inf_le_left (bSet.mem_congr (bSet.pair_congr
          (bSet.pair_congr bSet.bv_refl (inf_le_left.trans hNumeric)) bSet.bv_refl) bSet.bv_refl inf_le_right)
      · exact le_inf inf_le_left (bSet.mem_congr (bSet.pair_congr
          (bSet.pair_congr bSet.bv_refl (inf_le_left.trans (bSet.bv_symm hNumeric))) bSet.bv_refl) bSet.bv_refl inf_le_right)
    have hEq : Δ ⊓ (v ∈ᴮ P) = Δ ⊓ (v ∈ᴮ namedBinarySection E.val E.property) := by
      rw [show (v ∈ᴮ P) = (xs ∈ᴮ C) from markedCircleIIDPreimage_mem_reading n C F,scoreGridCell_mem,← inf_assoc,
        inf_eq_left.mpr hx,scoreCell_compare T n rule t xs p m j (hp.trans inf_le_left) (hp.trans inf_le_right),hFloor]
    rw [le_bihimp_iff]
    constructor
    · have a : Δ ⊓ (z ∈ᴮ P) ≤ v ∈ᴮ P :=
        bSet.mem_congr (inf_le_left.trans hRead) bSet.bv_refl inf_le_right
      exact bSet.mem_congr (inf_le_left.trans (bSet.bv_symm hRead)) bSet.bv_refl
        (((le_inf inf_le_left a).trans_eq hEq).trans inf_le_right)
    · have a : Δ ⊓ (z ∈ᴮ namedBinarySection E.val E.property) ≤ v ∈ᴮ namedBinarySection E.val E.property :=
        bSet.mem_congr (inf_le_left.trans hRead) bSet.bv_refl inf_le_right
      exact bSet.mem_congr (inf_le_left.trans (bSet.bv_symm hRead)) bSet.bv_refl
        (((le_inf inf_le_left a).trans_eq hEq.symm).trans inf_le_right)
  have hMass := completedBinaryProbabilityGraph_of_representation P M E bSet.preimage_subset hB hM hOff
  have hComplete : Γ ≤ P ∈ᴮ binaryCompletedFamily I := by
    unfold binaryCompletedFamily
    rw [A4CompletedSections.completedTestFamily_mem]
    exact le_inf bSet.preimage_subset (le_iSup_of_le _ (le_inf hB (le_iSup_of_le M (le_inf hM hOff))))
  have hC : Γ ≤ C ∈ᴮ markedCircleIIDCompletedFamily I n := by
    unfold markedCircleIIDCompletedFamily
    rw [binaryPushforwardCompletedFamily_mem]
    exact le_inf bSet.subset.mk_subset hComplete
  have hReal : (⊤ : B I) ≤ namedBinarySectionProbability E.val E.property ∈ᴮ dedekindCutSpace I := by
    rw [dedekindCutSpace_mem_value]
    exact le_inf (bSet.bv_powerset_spec.mp (measurableRationalCutName_subset _ _))
      (namedBinarySectionProbability_isDedekind E.val E.property).ge
  have hMass' : Γ ≤ bSet.pair C (namedBinarySectionProbability E.val E.property) ∈ᴮ d.trainMeasure := by
    change Γ ≤ _ ∈ᴮ markedCircleIIDProbabilityGraph I n
    rw [markedCircleIIDProbabilityGraph,binaryPushforwardCompletedProbabilityGraph_pair]
    exact le_inf (bSet.prod_mem hC (le_top.trans hReal)) hMass
  refine le_iSup_of_le C (le_inf ?_ hMass')
  unfold gridCellValue
  refine le_iInf fun s => ?_
  rw [show (s ∈ᴮ C) = (s ∈ᴮ d.training) ⊓ scoreCellValue T n rule t m j s
    from scoreGridCell_mem T n rule t m j s]
  exact le_inf (deduction.mp inf_le_right) (deduction.mp inf_le_right)

#print axioms markedCircleAdmissible_grid_cells

end A4MarkedCircle
