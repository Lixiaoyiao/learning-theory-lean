import A4CHAtomicSuccessSection
import A4SectionRiskCuts

/-! The literal internal grid cell of a finite atomic experiment has its
actual atomic training probability, without assumptions on unnamed records. -/

open A4SectionRisk Lattice
open scoped bSet Flypitch Classical BigOperators

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]
variable {Tr Te : Type} [Fintype Tr] [Fintype Te]

def atomicRationalMass {F : Type} [Fintype F] (w : F → ℚ) (mask : F → Bool) : ℚ :=
  ∑ i, if mask i then w i else 0

theorem atomicRationalMass_cast {F : Type} [Fintype F] (w : F → ℚ) (mask : F → Bool) :
    (atomicRationalMass w mask : ℝ) = atomicMass (fun i => (w i : ℝ)) mask := by
  unfold atomicRationalMass atomicMass
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

abbrev atomicModelCellMass (d : ModelRiskCutNames B) (rule t : bSet B) (m j : ℕ) (p : bSet B) : B :=
  gridCellProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t d.training d.testing
    d.testMeasure d.reals d.floor (bSet.of_nat m) (bSet.of_nat j) d.trainMeasure p

def atomicGridCellMask (score : Tr → ℚ) (m j : ℕ) (i : Tr) : Bool :=
  decide (⌊(m:ℝ)*(score i:ℝ)⌋₊ = j)

set_option maxHeartbeats 1700000 in
/-- The named grid checks every possible training record, including names
whose values vary between atoms. -/
theorem atomicModel_gridCellMass_of_success {Γ : B} (d : ModelRiskCutNames B) (rule t : bSet B)
    (train : Tr → bSet B) (test : Te → bSet B) (u : Tr → ℚ) (v : Te → ℚ)
    (hTrain : d.training = atomicCarrier train) (hTest : d.testing = atomicCarrier test)
    (hTrainLaw : d.trainMeasure = atomicProbabilityGraph train (fun i => (u i:ℝ)))
    (hTestLaw : d.testMeasure = atomicProbabilityGraph test (fun i => (v i:ℝ)))
    (hTrainSep : ∀ i j, i ≠ j → (train i =ᴮ train j) = ⊥)
    (hTestSep : ∀ i j, i ≠ j → (test i =ᴮ test j) = ⊥)
    (hReals : ∀ a : ℚ, (⊤ : B) ≤ groundRealCut B (a:ℝ) ∈ᴮ d.reals)
    (m j : ℕ) (hFloor : ∀ a : ℚ,
      (bSet.pair (bSet.pair (bSet.of_nat m) (groundRealCut B (a:ℝ))) (bSet.of_nat j) ∈ᴮ d.floor) =
        if ⌊(m:ℝ)*(a:ℝ)⌋₊ = j then ⊤ else ⊥)
    (mask : Tr → Te → Bool)
    (hMask : ∀ i k, Γ ≤ if mask i k then successAtValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t (train i) (test k)
      else (successAtValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t (train i) (test k))ᶜ) :
    let score (i : Tr) := atomicRationalMass v (mask i)
    Γ ≤ atomicModelCellMass d rule t m j (groundRealCut B (atomicRationalMass u (atomicGridCellMask score m j):ℝ)) := by
  let score (i : Tr) := atomicRationalMass v (mask i)
  let C := atomicSubset train (atomicGridCellMask score m j)
  let p (i : Tr) := groundRealCut B (score i:ℝ)
  let P (s : bSet B) := (s ∈ᴮ d.training) ⊓ ⨆ a : bSet B, (a ∈ᴮ d.reals) ⊓
    (sectionProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s d.testing d.testMeasure a ⊓
      (bSet.pair (bSet.pair (bSet.of_nat m) a) (bSet.of_nat j) ∈ᴮ d.floor))
  have hScore (i : Tr) : Γ ≤ sectionProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t
      (train i) d.testing d.testMeasure (p i) := by
    rw [hTest,hTestLaw]
    have h := atomicSectionProbability_forces_mass rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t
      (train i) test (fun k => (v k:ℝ)) (mask i) (hMask i)
    exact h.trans_eq (by unfold p score; rw [atomicRationalMass_cast])
  have hScore_eq (i : Tr) (a : bSet B) {Δ : B} (hΔ : Δ ≤ Γ)
      (ha : Δ ≤ sectionProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t
        (train i) d.testing d.testMeasure a) : Δ ≤ a =ᴮ p i := by
    have hp := hΔ.trans (hScore i)
    rw [hTest,hTestLaw] at ha hp
    exact atomicSectionProbability_unique rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t
      (train i) test (fun k => (v k:ℝ)) hTestSep ha hp
  have hMem (i : Tr) :
      (train i ∈ᴮ C) = if ⌊(m:ℝ)*(score i:ℝ)⌋₊ = j then ⊤ else ⊥ := by
    unfold C
    rw [atomicSubset_mem_atom train hTrainSep]
    simp only [atomicGridCellMask,decide_eq_true_eq]
  have hTr (i : Tr) : (⊤ : B) ≤ train i ∈ᴮ d.training := by
    rw [hTrain]
    exact bSet.mem_mk' (atomicCarrier train) i
  let Good (s : bSet B) := ((s ∈ᴮ C) ⟹ P s) ⊓ (P s ⟹ (s ∈ᴮ C))
  have hAt (i : Tr) : Γ ≤ Good (train i) := by
    have hP : Γ ⊓ P (train i) ≤ train i ∈ᴮ C := by
      unfold P
      rw [← inf_assoc,inf_iSup_eq']
      apply iSup_le
      intro a
      let Δ := (Γ ⊓ (train i ∈ᴮ d.training)) ⊓ ((a ∈ᴮ d.reals) ⊓
        (sectionProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t
          (train i) d.testing d.testMeasure a ⊓
          (bSet.pair (bSet.pair (bSet.of_nat m) a) (bSet.of_nat j) ∈ᴮ d.floor)))
      have he : Δ ≤ a =ᴮ p i := hScore_eq i a (inf_le_left.trans inf_le_left)
        (inf_le_right.trans (inf_le_right.trans inf_le_left))
      have hh : Δ ≤ (bSet.pair (bSet.pair (bSet.of_nat m) (p i)) (bSet.of_nat j) ∈ᴮ d.floor) :=
        bSet.mem_congr (bSet.pair_congr (bSet.pair_congr bSet.bv_refl he) bSet.bv_refl) bSet.bv_refl
          (inf_le_right.trans (inf_le_right.trans inf_le_right))
      exact hh.trans_eq ((hFloor (score i)).trans (hMem i).symm)
    have hC : Γ ⊓ (train i ∈ᴮ C) ≤ P (train i) := by
      by_cases h : ⌊(m:ℝ)*(score i:ℝ)⌋₊ = j
      · have hj : (⊤ : B) ≤ (bSet.pair (bSet.pair (bSet.of_nat m) (p i)) (bSet.of_nat j) ∈ᴮ d.floor) :=
          ((hFloor (score i)).trans (if_pos h)).ge
        exact le_inf (le_top.trans (hTr i)) (le_iSup_of_le (p i)
          (le_inf (le_top.trans (hReals (score i))) (le_inf (inf_le_left.trans (hScore i)) (le_top.trans hj))))
      · rw [hMem,if_neg h,inf_bot_eq]
        exact bot_le
    exact le_inf (deduction.mp hC) (deduction.mp hP)
  have extP : bSet.B_ext P :=
    bSet.B_ext_inf bSet.B_ext_mem_left (bSet.B_ext_iSup (h := fun a =>
      bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_inf
        (genericSectionProbability_training_ext rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t
          d.testing d.testMeasure a) bSet.B_ext_const)))
  have extGood : bSet.B_ext Good :=
    bSet.B_ext_inf (bSet.B_ext_imp (h₁ := bSet.B_ext_mem_left) (h₂ := extP))
      (bSet.B_ext_imp (h₁ := extP) (h₂ := bSet.B_ext_mem_left))
  have hTyped : Γ ≤ ⨅ s : bSet B, (s ∈ᴮ d.training) ⟹ Good s := by
    rw [hTrain,← bSet.bounded_forall (v := atomicCarrier train) (h_congr := extGood)]
    change Γ ≤ ⨅ i : Tr, (⊤ : B) ⟹ Good (train i)
    simpa only [top_imp] using le_iInf hAt
  have hCell : Γ ≤ gridCellValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t d.training d.testing
      d.testMeasure d.reals d.floor (bSet.of_nat m) (bSet.of_nat j) C := by
    change Γ ≤ ⨅ s : bSet B, Good s
    apply le_iInf
    intro s
    have hSub : (⊤ : B) ≤ C ⊆ᴮ d.training := by rw [hTrain]; exact atomicSubset_sub train _
    have hI : Γ ≤ (s ∈ᴮ d.training) ⟹ Good s := hTyped.trans (iInf_le _ s)
    have hSide {Δ : B} (dΓ : Δ ≤ Γ) (ds : Δ ≤ s ∈ᴮ d.training) : Δ ≤ Good s :=
      (le_inf (dΓ.trans hI) ds).trans bv_imp_elim
    refine le_inf (deduction.mp ?_) (deduction.mp ?_)
    · exact (le_inf ((hSide inf_le_left (bSet.mem_of_mem_subset (le_top.trans hSub) inf_le_right)).trans
        inf_le_left) inf_le_right).trans bv_imp_elim
    · exact (le_inf ((hSide inf_le_left (inf_le_right.trans inf_le_left)).trans inf_le_right)
        inf_le_right).trans bv_imp_elim
  refine le_iSup_of_le C (le_inf hCell ?_)
  rw [hTrainLaw,atomicRationalMass_cast]
  exact le_top.trans (atomicProbabilityGraph_mem_mask train _ _)

#print axioms atomicModel_gridCellMass_of_success

end A4CH
