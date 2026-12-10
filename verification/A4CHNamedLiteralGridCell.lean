import A4CHNamedBayesOuterMesh
import A4CHAtomicSuccessSection
import A4CHNamedCompletion

/-! Literal grid cells of the test-first risk predicate, including
agreement of their training probabilities off a named null exception. -/

open A4SectionRisk A4BooleanReal A4Borel Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem namedUnion_null_mass {Γ : B} {S σ U N : bSet B} {μ : bSet B → bSet B}
    (hμ : NamedFiniteCutLaw Γ S σ μ) (hU : Γ ≤ U ∈ᴮ σ) (hN : Γ ≤ N ∈ᴮ σ)
    (h0 : Γ ≤ μ N =ᴮ checkedCut 0) : Γ ≤ μ (namedUnion₂ U N) =ᴮ μ U := by
  let D := namedRelativeComplement N U
  have hD : Γ ≤ D ∈ᴮ σ := namedEventDifference_sigma hμ.sigma hN hU
  have hSub : Γ ≤ D ⊆ᴮ N := bSet.subset.mk_subset
  have hD0 : Γ ≤ μ D =ᴮ checkedCut 0 :=
    bSet.subset_ext (bSet.bv_rw'' h0 (hμ.mono hD hN hSub) bSet.B_ext_subset_right)
      ((le_inf le_rfl hD).trans (hμ.nonnegative D))
  have hDisj : Γ ≤ namedDisjointValue U D := by
    apply le_iInf
    intro z
    rw [← deduction,namedRelativeComplement_mem]
    exact (le_inf (inf_le_right.trans inf_le_left)
      (inf_le_right.trans (inf_le_right.trans inf_le_right))).trans inf_compl_eq_bot.le
  have hEq : Γ ≤ namedUnion₂ U N =ᴮ namedUnion₂ U D := by
    apply namedSet_eq_of_pointwise_iff
    intro z
    simp only [namedUnion₂_mem,namedRelativeComplement_mem,D]
    have he := sup_inf_left (z ∈ᴮ U) (z ∈ᴮ N) (z ∈ᴮ U)ᶜ
    rw [he,sup_compl_eq_top,inf_top_eq]
  have hAdd := (le_inf (le_inf le_rfl (le_inf hU hD)) hDisj).trans (hμ.disjointAdd U D)
  exact bSet.bv_trans ((le_inf le_rfl hEq).trans (hμ.congr _ _)) (bSet.bv_trans (bSet.bv_symm hAdd)
    (bSet.bv_trans (addCut_congr bSet.bv_refl hD0) (addCut_zero_right ((le_inf le_rfl hU).trans (hμ.typed U)))))

theorem namedFiniteCutLaw_mass_eq_off_null {Γ : B} {S σ U V N : bSet B} {μ : bSet B → bSet B}
    (hμ : NamedFiniteCutLaw Γ S σ μ) (hU : Γ ≤ U ∈ᴮ σ) (hV : Γ ≤ V ∈ᴮ σ)
    (hN : Γ ≤ N ∈ᴮ σ) (h0 : Γ ≤ μ N =ᴮ checkedCut 0)
    (hAgree : ∀ s, (Γ ⊓ (s ∈ᴮ N)ᶜ) ⊓ (s ∈ᴮ U) = (Γ ⊓ (s ∈ᴮ N)ᶜ) ⊓ (s ∈ᴮ V)) :
    Γ ≤ μ U =ᴮ μ V := by
  have step {A C : bSet B} (hA : Γ ≤ A ∈ᴮ σ) (hC : Γ ≤ C ∈ᴮ σ)
      (h : ∀ s, (Γ ⊓ (s ∈ᴮ N)ᶜ) ⊓ (s ∈ᴮ A) ≤ s ∈ᴮ C) : Γ ≤ μ A ⊆ᴮ μ C := by
    have hSub : Γ ≤ A ⊆ᴮ namedUnion₂ C N := by
      rw [bSet.subset_unfold']
      apply le_iInf
      intro z
      rw [← deduction,namedUnion₂_mem]
      let Δ := Γ ⊓ (z ∈ᴮ A)
      have he : Δ = (Δ ⊓ (z ∈ᴮ N)) ⊔ (Δ ⊓ (z ∈ᴮ N)ᶜ) := by rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
      change Δ ≤ _
      rw [he]
      exact sup_le (inf_le_right.trans le_sup_right)
        (((le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (inf_le_left.trans inf_le_right)).trans
          (h z)).trans le_sup_left)
    exact bSet.bv_rw'' (namedUnion_null_mass hμ hC hN h0)
      (hμ.mono hA (namedUnion₂_sigma hμ.sigma hC hN) hSub) bSet.B_ext_subset_right
  exact bSet.subset_ext (step hU hV (fun s => (hAgree s).le.trans inf_le_right))
    (step hV hU (fun s => (hAgree s).ge.trans inf_le_right))

private def literalGridValue (d : ModelRiskCutNames B) (rule t : bSet B) (m j : ℕ) (s : bSet B) : B :=
  (s ∈ᴮ d.training) ⊓ ⨆ a : bSet B, (a ∈ᴮ d.reals) ⊓
    (sectionProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s d.testing d.testMeasure a ⊓
      (bSet.pair (bSet.pair (bSet.of_nat m) a) (bSet.of_nat j) ∈ᴮ d.floor))

/-- The actual grid event, formed by separation on the training carrier. -/
def literalGridCell (d : ModelRiskCutNames B) (rule t : bSet B) (m j : ℕ) : bSet B :=
  bSet.subset.mk (u := d.training) (fun k => literalGridValue d rule t m j (d.training.func k))

theorem literalGridCell_mem (d : ModelRiskCutNames B) (rule t : bSet B) (m j : ℕ) (s : bSet B) :
    (s ∈ᴮ literalGridCell d rule t m j) = literalGridValue d rule t m j s := by
  have hExt : bSet.B_ext (literalGridValue d rule t m j) :=
    bSet.B_ext_inf bSet.B_ext_mem_left (bSet.B_ext_iSup (h := fun a =>
      bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_inf
        (genericSectionProbability_training_ext rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t d.testing d.testMeasure a)
        bSet.B_ext_const)))
  rw [literalGridCell,comprehension_mem_value _ _ hExt]
  exact inf_of_le_right inf_le_left

theorem literalGridCell_correct (d : ModelRiskCutNames B) (rule t : bSet B) (m j : ℕ) :
    (⊤ : B) ≤ gridCellValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t d.training d.testing
      d.testMeasure d.reals d.floor (bSet.of_nat m) (bSet.of_nat j) (literalGridCell d rule t m j) := by
  unfold gridCellValue
  apply le_iInf
  intro s
  rw [literalGridCell_mem]
  exact le_inf (deduction.mp inf_le_right) (deduction.mp inf_le_right)

abbrev namedModelGridCellMass (d : ModelRiskCutNames B) (rule t : bSet B) (m j : ℕ) (p : bSet B) : B :=
  gridCellProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t d.training d.testing
    d.testMeasure d.reals d.floor (bSet.of_nat m) (bSet.of_nat j) d.trainMeasure p

private theorem modelFloorGraph_halfOpen_on {Γ : B} (p : bSet B) (m j : ℕ) (hm : 0 < m)
    (hP : Γ ≤ p ∈ᴮ roundedCutCarrier B) (h0 : Γ ≤ checkedCut 0 ⊆ᴮ p) :
    Γ ⊓ (bSet.pair (bSet.pair (bSet.of_nat m) p) (bSet.of_nat j) ∈ᴮ modelFloorGraph B) =
      Γ ⊓ ((checkedCut (cutMeshValue m j) ⊆ᴮ p) ⊓ (checkedCut (cutMeshValue m (j+1)) ⊆ᴮ p)ᶜ) := by
  have h := modelFloorGraph_mem m j p
  change (bSet.pair (bSet.pair (bSet.of_nat m) p) (bSet.of_nat j) ∈ᴮ modelFloorGraph B) =
    (p ∈ᴮ roundedCutCarrier B) ⊓ (if m = 0 then if j = 0 then ⊤ else ⊥ else
      (if j = 0 then ⊤ else checkedCut ((j:ℚ)/m) ⊆ᴮ p) ⊓
        (checkedCut (((j:ℚ)+1)/m) ⊆ᴮ p)ᶜ) at h
  rw [h,if_neg (Nat.ne_of_gt hm),← inf_assoc,inf_of_le_left hP]
  unfold cutMeshValue
  push_cast
  by_cases hj : j = 0
  · subst j
    simp only [if_true,top_inf_eq,Nat.cast_zero,zero_div,zero_add]
    rw [← inf_assoc,inf_of_le_left h0]
  · rw [if_neg hj]

set_option maxHeartbeats 1400000 in
/-- The literal grid cell and the measurable half-open score cell agree
away from a named exceptional training set. -/
theorem literalGridCell_agrees_off {Γ : B} (d : ModelRiskCutNames B) (rule t N : bSet B)
    {σ : bSet B} (f : NamedUnitTrainingScore Γ d.training σ)
    (hFloor : d.floor = modelFloorGraph B) (hR : d.reals = roundedCutCarrier B)
    (hFunc : Γ ≤ bSet.is_func d.testMeasure)
    (hEval : ∀ s, (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ N)ᶜ ≤
      sectionProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s
        d.testing d.testMeasure (f.value s))
    (m j : ℕ) (hm : 0 < m) (s : bSet B) :
    (Γ ⊓ (s ∈ᴮ N)ᶜ) ⊓ (s ∈ᴮ literalGridCell d rule t m j) =
      (Γ ⊓ (s ∈ᴮ N)ᶜ) ⊓ (s ∈ᴮ f.meshCell m j) := by
  let D := Γ ⊓ (s ∈ᴮ d.training)
  let Δ := D ⊓ (s ∈ᴮ N)ᶜ
  let E := Γ ⊓ (s ∈ᴮ N)ᶜ
  let L := (checkedCut (cutMeshValue m j) ⊆ᴮ f.value s)
  let U := (checkedCut (cutMeshValue m (j+1)) ⊆ᴮ f.value s)
  let F (a : bSet B) := (bSet.pair (bSet.pair (bSet.of_nat m) a) (bSet.of_nat j) ∈ᴮ d.floor)
  let P (a : bSet B) := sectionProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s d.testing d.testMeasure a
  have hdΓ : Δ ≤ Γ := inf_le_left.trans inf_le_left
  have hTyped : Δ ≤ f.value s ∈ᴮ d.reals := (inf_le_left.trans (f.typed s)).trans_eq (by rw [hR])
  have hF : Δ ⊓ F (f.value s) = Δ ⊓ (L ⊓ Uᶜ) := by
    unfold F
    rw [hFloor]
    exact modelFloorGraph_halfOpen_on (f.value s) m j hm (inf_le_left.trans (f.typed s))
      (inf_le_left.trans (f.nonnegative s))
  have hMesh : E ⊓ (s ∈ᴮ f.meshCell m j) = Δ ⊓ (L ⊓ Uᶜ) := by
    have hSub : (s ∈ᴮ f.meshCell m j) ≤ s ∈ᴮ d.training :=
      bSet.mem_of_mem_subset (le_top.trans (f.meshCell_subset m j)) le_rfl
    have he : E ⊓ (s ∈ᴮ f.meshCell m j) = (s ∈ᴮ N)ᶜ ⊓ (D ⊓ (s ∈ᴮ f.meshCell m j)) := by
      unfold E D
      apply le_antisymm
      · exact le_inf (inf_le_left.trans inf_le_right)
          (le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans hSub)) inf_le_right)
      · exact le_inf (le_inf (inf_le_right.trans (inf_le_left.trans inf_le_left)) inf_le_left)
          (inf_le_right.trans inf_le_right)
    rw [he,f.meshCell_mem_on]
    unfold Δ D L U
    ac_rfl
  rw [hMesh,literalGridCell_mem]
  change E ⊓ ((s ∈ᴮ d.training) ⊓ (⨆ a : bSet B, (a ∈ᴮ d.reals) ⊓ (P a ⊓ F a))) = Δ ⊓ (L ⊓ Uᶜ)
  rw [← inf_assoc,show E ⊓ (s ∈ᴮ d.training) = Δ by unfold E Δ D; ac_rfl,hF.symm]
  apply le_antisymm
  · rw [inf_iSup_eq']
    apply iSup_le
    intro a
    let Ξ := Δ ⊓ ((a ∈ᴮ d.reals) ⊓ (P a ⊓ F a))
    have hΞ : Ξ ≤ Δ := inf_le_left
    have hPa : Ξ ≤ P a := inf_le_right.trans (inf_le_right.trans inf_le_left)
    have hPv : Ξ ≤ P (f.value s) := hΞ.trans (hEval s)
    unfold P at hPa hPv
    rw [genericSectionProbability_lookup] at hPa hPv
    have he : Ξ ≤ a =ᴮ f.value s := bSet.eq_of_is_func_of_eq (hΞ.trans (hdΓ.trans hFunc)) bSet.bv_refl hPa hPv
    exact le_inf hΞ (bSet.mem_congr (bSet.pair_congr (bSet.pair_congr bSet.bv_refl he) bSet.bv_refl)
      bSet.bv_refl (inf_le_right.trans (inf_le_right.trans inf_le_right)))
  · exact le_inf inf_le_left (le_iSup_of_le (f.value s)
      (le_inf (inf_le_left.trans hTyped) (le_inf (inf_le_left.trans (hEval s)) inf_le_right)))

/-- Transfer the mass of a measurable score cell to the actual risk grid
when the two event names differ only on a training null set. -/
theorem literalGridCell_probability_of_score {Γ : B} (d : ModelRiskCutNames B) (rule t N : bSet B)
    {σ : bSet B} {μ : bSet B → bSet B} (f : NamedUnitTrainingScore Γ d.training σ)
    (hμ : NamedFiniteCutLaw Γ d.training σ μ)
    (hFloor : d.floor = modelFloorGraph B) (hR : d.reals = roundedCutCarrier B)
    (hFunc : Γ ≤ bSet.is_func d.testMeasure)
    (hEval : ∀ s, (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ N)ᶜ ≤
      sectionProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s
        d.testing d.testMeasure (f.value s))
    (hN : Γ ≤ N ∈ᴮ σ) (h0 : Γ ≤ μ N =ᴮ checkedCut 0)
    (hTrainEval : ∀ E, Γ ⊓ (E ∈ᴮ σ) ≤ bSet.pair E (μ E) ∈ᴮ d.trainMeasure)
    (m j : ℕ) (hm : 0 < m) (hCell : Γ ≤ literalGridCell d rule t m j ∈ᴮ σ) :
    Γ ≤ namedModelGridCellMass d rule t m j (μ (f.meshCell m j)) := by
  let U := literalGridCell d rule t m j
  let V := f.meshCell m j
  have hMass : Γ ≤ μ U =ᴮ μ V :=
    namedFiniteCutLaw_mass_eq_off_null hμ hCell (f.meshCell_measurable hμ.sigma m j) hN h0
      (literalGridCell_agrees_off d rule t N f hFloor hR hFunc hEval m j hm)
  exact le_iSup_of_le U (le_inf (le_top.trans (literalGridCell_correct d rule t m j))
    (bSet.mem_congr (bSet.pair_congr bSet.bv_refl hMass) bSet.bv_refl
      ((le_inf le_rfl hCell).trans (hTrainEval U))))

/-- Completeness itself supplies measurability of the canonical literal
cell, since the score mesh agrees with it outside the actual null set. -/
theorem literalGridCell_probability_completed {Γ : B} (d : ModelRiskCutNames B) (rule t N trainBorel : bSet B)
    {μ : bSet B → bSet B} (f : NamedUnitTrainingScore Γ d.training d.trainComplete)
    (hμ : NamedFiniteCutLaw Γ d.training d.trainComplete μ)
    (hComplete : d.trainComplete = namedCompletedFamily d.training trainBorel d.trainNull)
    (hNullIdeal : Γ ≤ A4CodedNull.sigmaIdealClosureValue d.trainNull)
    (hN : Γ ≤ N ∈ᴮ d.trainNull) (hNMeasured : Γ ≤ N ∈ᴮ d.trainComplete) (h0 : Γ ≤ μ N =ᴮ checkedCut 0)
    (hFloor : d.floor = modelFloorGraph B) (hR : d.reals = roundedCutCarrier B)
    (hFunc : Γ ≤ bSet.is_func d.testMeasure)
    (hEval : ∀ s, (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ N)ᶜ ≤
      sectionProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s
        d.testing d.testMeasure (f.value s))
    (hTrainEval : ∀ E, Γ ⊓ (E ∈ᴮ d.trainComplete) ≤ bSet.pair E (μ E) ∈ᴮ d.trainMeasure)
    (m j : ℕ) (hm : 0 < m) :
    Γ ≤ namedModelGridCellMass d rule t m j (μ (f.meshCell m j)) := by
  have hOff : Γ ≤ namedAgreesOff (literalGridCell d rule t m j) (f.meshCell m j) N := by
    apply le_iInf
    intro s
    rw [← deduction]
    have he := literalGridCell_agrees_off d rule t N f hFloor hR hFunc hEval m j hm s
    exact le_inf (deduction.mp (he.le.trans inf_le_right)) (deduction.mp (he.ge.trans inf_le_right))
  have hCell : Γ ≤ literalGridCell d rule t m j ∈ᴮ d.trainComplete := by
    let V := f.meshCell m j
    have hV : Γ ≤ V ∈ᴮ d.trainComplete := f.meshCell_measurable hμ.sigma m j
    have hV' : Γ ≤ V ∈ᴮ namedCompletedFamily d.training trainBorel d.trainNull :=
      hV.trans_eq (congrArg (fun C : bSet B => V ∈ᴮ C) hComplete)
    rw [hComplete]
    exact namedCompletedFamily_modify hNullIdeal hV' bSet.subset.mk_subset hN hOff
  exact literalGridCell_probability_of_score d rule t N f hμ hFloor hR hFunc hEval
    hNMeasured h0 hTrainEval m j hm hCell

#print axioms literalGridCell_agrees_off
#print axioms literalGridCell_probability_of_score
#print axioms literalGridCell_probability_completed

end A4CH
