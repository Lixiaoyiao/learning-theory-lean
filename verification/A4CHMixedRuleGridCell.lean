import A4CHModelGridSound
import A4CHNamedLawNullPatch
import A4CHNamedScoreMesh

/-! Exact relationship between an actual learner grid cell and a named
measurable training score defined off a null training exception. -/

open A4Borel A4CodedNull A4BooleanReal A4SectionRisk Lattice
open scoped bSet Flypitch

noncomputable section

namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private def namedRuleGridFloor (d : ModelRiskCutNames B) (g t : bSet B) (m j : ℕ) (s : bSet B) : B :=
  ⨆ p : bSet B, (p ∈ᴮ d.reals) ⊓
    ((bSet.pair (namedModelSuccessSection d g t s) p ∈ᴮ d.testMeasure) ⊓
      (bSet.pair (bSet.pair (bSet.of_nat m) p) (bSet.of_nat j) ∈ᴮ d.floor))

def namedRuleGridCell (d : ModelRiskCutNames B) (g t : bSet B) (m j : ℕ) : bSet B :=
  bSet.subset.mk (u := d.training) (fun k => namedRuleGridFloor d g t m j (d.training.func k))

theorem namedRuleGridCell_mem (d : ModelRiskCutNames B) (g t : bSet B) (m j : ℕ) (s : bSet B) :
    (s ∈ᴮ namedRuleGridCell d g t m j) = (s ∈ᴮ d.training) ⊓ namedRuleGridFloor d g t m j s := by
  apply comprehension_mem_value
  apply bSet.B_ext_iSup
  intro p
  apply bSet.B_ext_inf bSet.B_ext_const
  apply bSet.B_ext_inf _ bSet.B_ext_const
  exact bSet.B_ext_term (fun u => bSet.pair u p ∈ᴮ d.testMeasure) (namedModelSuccessSection d g t)
    bSet.B_ext_pair_mem_left (namedModelSuccessSection_train_congr d g t)

theorem namedRuleGridCell_formula (d : ModelRiskCutNames B) (g t : bSet B) (m j : ℕ) :
    (⊤ : B) ≤ gridCellValue g d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t d.training d.testing
      d.testMeasure d.reals d.floor (bSet.of_nat m) (bSet.of_nat j) (namedRuleGridCell d g t m j) := by
  unfold gridCellValue
  simp only [modelSuccessProbability_lookup,namedRuleGridCell_mem,namedRuleGridFloor]
  exact le_iInf (fun s => le_inf (deduction.mp inf_le_right) (deduction.mp inf_le_right))

private theorem namedRuleGridCell_mesh_agreesOff {Γ : B} {d : ModelRiskCutNames B}
    {g t N : bSet B} (f : NamedUnitTrainingScore Γ d.training d.trainComplete)
    (hReals : d.reals = roundedCutCarrier B) (hFloor : d.floor = modelFloorGraph B)
    (hFunc : Γ ≤ bSet.is_func d.testMeasure)
    (hRead : ∀ s, (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ N)ᶜ ≤
      bSet.pair (namedModelSuccessSection d g t s) (f.value s) ∈ᴮ d.testMeasure)
    (m j : ℕ) (hm : 0 < m) :
    Γ ≤ namedAgreesOff (namedRuleGridCell d g t m j) (f.meshCell m j) N := by
  apply le_iInf
  intro s
  rw [← deduction]
  let E := namedRuleGridCell d g t m j
  let F := f.meshCell m j
  let Δ := (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ N)ᶜ
  let a := (bSet.pair (bSet.pair (bSet.of_nat m) (f.value s)) (bSet.of_nat j) ∈ᴮ d.floor)
  let b := (checkedCut (cutMeshValue m j) ⊆ᴮ f.value s) ⊓
    (checkedCut (cutMeshValue m (j+1)) ⊆ᴮ f.value s)ᶜ
  have hA : Δ ⊓ a = Δ ⊓ b := by
    unfold a b
    rw [hFloor]
    erw [modelFloorGraph_mem m j (f.value s)]
    have hCast : (((j+1 : ℕ) : ℚ)) = (j : ℚ)+1 := by norm_cast
    change Δ ⊓ ((f.value s ∈ᴮ roundedCutCarrier B) ⊓
      (if m = 0 then if j = 0 then (⊤ : B) else ⊥ else
        (if j = 0 then ⊤ else (checkedCut ((j : ℚ)/(m : ℚ)) ⊆ᴮ f.value s)) ⊓
          (checkedCut (((j : ℚ)+1)/(m : ℚ)) ⊆ᴮ f.value s)ᶜ)) = _
    rw [if_neg (Nat.ne_of_gt hm),← inf_assoc,inf_eq_left.mpr (inf_le_left.trans (f.typed s))]
    unfold cutMeshValue
    rw [hCast]
    by_cases hj : j = 0
    · subst j
      simp only [if_true,Nat.cast_zero,zero_div,top_inf_eq,← inf_assoc]
      rw [inf_eq_left.mpr (inf_le_left.trans (f.nonnegative s))]
    · rw [if_neg hj]
  have hB : Δ ⊓ (s ∈ᴮ F) = Δ ⊓ b := by
    unfold Δ
    rw [inf_right_comm _ ((s ∈ᴮ N)ᶜ),f.meshCell_mem_on m j s,inf_right_comm]
  have hStep : Δ ⊓ (s ∈ᴮ E) = Δ ⊓ a := by
    rw [namedRuleGridCell_mem,← inf_assoc,inf_eq_left.mpr (inf_le_left.trans inf_le_right)]
    apply le_antisymm
    · refine le_inf inf_le_left ?_
      rw [namedRuleGridFloor,inf_iSup_eq']
      apply iSup_le
      intro p
      let Θ := Δ ⊓ ((p ∈ᴮ d.reals) ⊓ ((bSet.pair (namedModelSuccessSection d g t s) p ∈ᴮ d.testMeasure) ⊓
        (bSet.pair (bSet.pair (bSet.of_nat m) p) (bSet.of_nat j) ∈ᴮ d.floor)))
      have he : Θ ≤ p =ᴮ f.value s := bSet.eq_of_is_func_of_eq
        (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans hFunc))) bSet.bv_refl
        (inf_le_right.trans (inf_le_right.trans inf_le_left)) (inf_le_left.trans (hRead s))
      exact bSet.mem_congr (bSet.pair_congr (bSet.pair_congr bSet.bv_refl he) bSet.bv_refl)
        bSet.bv_refl (inf_le_right.trans (inf_le_right.trans inf_le_right))
    · apply le_inf inf_le_left
      apply le_iSup_of_le (f.value s)
      exact le_inf (inf_le_left.trans (inf_le_left.trans ((f.typed s).trans_eq (by rw [hReals]))))
        (le_inf (inf_le_left.trans (hRead s)) inf_le_right)
  have hEq : Δ ⊓ (s ∈ᴮ E) = Δ ⊓ (s ∈ᴮ F) := hStep.trans (hA.trans hB.symm)
  apply le_inf
  · rw [← deduction]
    have h : (Γ ⊓ (s ∈ᴮ N)ᶜ) ⊓ (s ∈ᴮ E) ≤ Δ ⊓ (s ∈ᴮ E) := by
      refine le_inf (le_inf (le_inf (inf_le_left.trans inf_le_left) ?_) (inf_le_left.trans inf_le_right)) inf_le_right
      exact bSet.mem_of_mem_subset (le_top.trans (bSet.subset.mk_subset (u := d.training))) inf_le_right
    exact h.trans (hEq.le.trans inf_le_right)
  · rw [← deduction]
    have h : (Γ ⊓ (s ∈ᴮ N)ᶜ) ⊓ (s ∈ᴮ F) ≤ Δ ⊓ (s ∈ᴮ F) := by
      refine le_inf (le_inf (le_inf (inf_le_left.trans inf_le_left) ?_) (inf_le_left.trans inf_le_right)) inf_le_right
      exact bSet.mem_of_mem_subset (le_top.trans (f.meshCell_subset m j)) inf_le_right
    exact h.trans (hEq.ge.trans inf_le_right)

/-- The literal first-order learner grid and its measurable completed score
have the same mass for each cell, even if section lookups fail on the
fixed exceptional training set. -/
theorem namedRuleGridCell_mass {Γ : B} (d : ModelRiskCutNames B) (g t N σ : bSet B)
    (f : NamedUnitTrainingScore Γ d.training d.trainComplete)
    (μ : NamedProbabilityCutReading Γ d.training d.trainComplete d.trainMeasure d.trainNull)
    (hComplete : d.trainComplete = namedCompletedFamily d.training σ d.trainNull)
    (hNullIdeal : Γ ≤ sigmaIdealClosureValue d.trainNull)
    (hN : Γ ≤ N ∈ᴮ d.trainComplete) (hZero : Γ ≤ μ.mass N =ᴮ checkedCut 0)
    (hReals : d.reals = roundedCutCarrier B) (hFloor : d.floor = modelFloorGraph B)
    (hFunc : Γ ≤ bSet.is_func d.testMeasure)
    (hRead : ∀ s, (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ N)ᶜ ≤
      bSet.pair (namedModelSuccessSection d g t s) (f.value s) ∈ᴮ d.testMeasure)
    (m j : ℕ) (hm : 0 < m) :
    Γ ≤ modelCellMassValue d g t m j (μ.mass (f.meshCell m j)) := by
  let E := namedRuleGridCell d g t m j
  let F := f.meshCell m j
  have hF := f.meshCell_measurable μ.finite.sigma m j
  have hAgree : Γ ≤ namedAgreesOff E F N := namedRuleGridCell_mesh_agreesOff f hReals hFloor hFunc hRead m j hm
  have hNull := (le_inf le_rfl hN).trans (μ.null_iff N)
  have hN' := (le_inf le_rfl hZero).trans (le_bihimp_iff.mp hNull).2
  have hE : Γ ≤ E ∈ᴮ d.trainComplete := by
    rw [hComplete]
    have hFC : Γ ≤ F ∈ᴮ namedCompletedFamily d.training σ d.trainNull :=
      hF.trans_eq (congrArg (fun z : bSet B => F ∈ᴮ z) hComplete)
    exact namedCompletedFamily_modify hNullIdeal hFC (le_top.trans bSet.subset.mk_subset) hN' hAgree
  have he : Γ ≤ μ.mass E =ᴮ μ.mass F := μ.finite.eq_of_agreesOff hE hF hN hZero hAgree
  have hLookup : Γ ≤ bSet.pair E (μ.mass F) ∈ᴮ d.trainMeasure :=
    bSet.mem_congr (bSet.pair_congr bSet.bv_refl he) bSet.bv_refl ((le_inf le_rfl hE).trans (μ.lookup E))
  exact le_iSup_of_le E (le_inf (le_top.trans (namedRuleGridCell_formula d g t m j)) hLookup)

#print axioms namedRuleGridCell_mass

end A4CH


