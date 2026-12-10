import A4CHAtomicExperiment

/-! Ordering lemmas for the literal Boolean-valued upper and lower risk
cuts, including thresholds and meshes that are mixed names. -/

open A4BooleanReal A4SectionRisk Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem below_ext_threshold (d : ModelRiskCutNames B) (rule t m : bSet B) :
    bSet.B_ext (d.below rule t m) :=
  bSet.B_ext_iSup (h := fun _ =>
    bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_right))

def riskUpperAt (d : ModelRiskCutNames B) (q : bSet B) : B :=
  ⨆ rule : bSet B, d.admissible rule ⊓ ⨅ t : bSet B, (t ∈ᴮ d.targets) ⟹
    ⨅ m : bSet B, (m ∈ᴮ bSet.omega) ⟹ (((m =ᴮ d.natZero)ᶜ) ⟹ (d.below rule t m q)ᶜ)

def riskLowerAt (d : ModelRiskCutNames B) (q : bSet B) : B :=
  ⨅ rule : bSet B, d.admissible rule ⟹ ⨆ t : bSet B, (t ∈ᴮ d.targets) ⊓
    ⨆ m : bSet B, (m ∈ᴮ bSet.omega) ⊓ (((m =ᴮ d.natZero)ᶜ) ⊓ d.below rule t m q)

private theorem riskUpperAt_ext (d : ModelRiskCutNames B) : bSet.B_ext (riskUpperAt d) :=
  bSet.B_ext_iSup (h := fun r => bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_iInf (h := fun t =>
    bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := bSet.B_ext_iInf (h := fun m =>
      bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := bSet.B_ext_imp (h₁ := bSet.B_ext_const)
        (h₂ := bSet.B_ext_neg (h := below_ext_threshold d r t m))))))))

private theorem riskLowerAt_ext (d : ModelRiskCutNames B) : bSet.B_ext (riskLowerAt d) :=
  bSet.B_ext_iInf (h := fun r => bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ :=
    bSet.B_ext_iSup (h := fun t => bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_iSup (h := fun m =>
      bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_inf bSet.B_ext_const (below_ext_threshold d r t m)))))))

theorem riskUpperValue_checked_thresholds (d : ModelRiskCutNames B)
    (hRat : d.rationals = modelRationalNameCarrier B) (u : ℚ) :
    riskUpperValue d (rationalTag u) =
      ⨆ q : ℚ, (bSet.pair (rationalTag q) (rationalTag u) ∈ᴮ d.ratLess) ⊓ riskUpperAt d (rationalTag q) := by
  change (⨆ q : bSet B, (q ∈ᴮ d.rationals) ⊓
    ((bSet.pair q (rationalTag u) ∈ᴮ d.ratLess) ⊓ riskUpperAt d q)) = _
  rw [hRat]
  exact modelRationalNameCarrier_exists _ (bSet.B_ext_inf bSet.B_ext_pair_mem_left (riskUpperAt_ext d))

theorem riskLowerValue_checked_thresholds (d : ModelRiskCutNames B)
    (hRat : d.rationals = modelRationalNameCarrier B) (l : ℚ) :
    riskLowerValue d (rationalTag l) =
      ⨆ q : ℚ, (bSet.pair (rationalTag l) (rationalTag q) ∈ᴮ d.ratLess) ⊓ riskLowerAt d (rationalTag q) := by
  change (⨆ q : bSet B, (q ∈ᴮ d.rationals) ⊓
    ((bSet.pair (rationalTag l) q ∈ᴮ d.ratLess) ⊓ riskLowerAt d q)) = _
  rw [hRat]
  exact modelRationalNameCarrier_exists _ (bSet.B_ext_inf bSet.B_ext_pair_mem_right (riskLowerAt_ext d))

theorem namedGridLess_threshold_mono {Γ : B} (m C : bSet B) (u v : ℚ) (hUV : u ≤ v)
    (hm : Γ ≤ m ∈ᴮ (bSet.omega : bSet B))
    (hV : Γ ≤ bSet.pair (bSet.pair m C) (rationalTag v) ∈ᴮ modelGridLessGraph B) :
    Γ ≤ bSet.pair (bSet.pair m C) (rationalTag u) ∈ᴮ modelGridLessGraph B := by
  rw [bSet.mem_unfold] at hm
  simp only [bSet.omega_bval,bSet.omega_func,top_inf_eq] at hm
  refine (le_inf le_rfl hm).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro i
  let n := i.down
  let Δ := Γ ⊓ (m =ᴮ bSet.of_nat n)
  have hΓ : Δ ≤ Γ := inf_le_left
  have hm' : Δ ≤ m =ᴮ bSet.of_nat n := inf_le_right
  have hR : Δ ≤ bSet.pair (bSet.pair (bSet.of_nat n) C) (rationalTag v) ∈ᴮ modelGridLessGraph B :=
    bSet.mem_congr (bSet.pair_congr (bSet.pair_congr hm' bSet.bv_refl) bSet.bv_refl) bSet.bv_refl (hΓ.trans hV)
  rw [modelGridLessGraph_mem] at hR
  have hLe : 1-v-1/(n:ℚ) ≤ 1-u-1/(n:ℚ) := by linarith
  have hC : (⊤ : B) ≤ checkedCut (1-v-1/(n:ℚ)) ⊆ᴮ checkedCut (1-u-1/(n:ℚ)) := by
    rw [checkedCut_subset_checked,if_pos hLe]
  have hIncl : (checkedCut (1-u-1/(n:ℚ)) ⊆ᴮ C) ≤ (checkedCut (1-v-1/(n:ℚ)) ⊆ᴮ C) :=
    bSet.subset_trans' (le_top.trans hC) le_rfl
  have hS : Δ ≤ bSet.pair (bSet.pair (bSet.of_nat n) C) (rationalTag u) ∈ᴮ modelGridLessGraph B := by
    rw [modelGridLessGraph_mem]
    exact le_inf (hR.trans inf_le_left) ((hR.trans inf_le_right).trans (compl_le_compl hIncl))
  exact bSet.mem_congr (bSet.pair_congr (bSet.pair_congr (bSet.bv_symm hm') bSet.bv_refl) bSet.bv_refl) bSet.bv_refl hS

theorem namedGridBelow_threshold_mono {Γ : B} (d : ModelRiskCutNames B) (rule t m : bSet B)
    (u v : ℚ) (huv : u ≤ v) (hGraph : d.gridLess = modelGridLessGraph B)
    (hm : Γ ≤ m ∈ᴮ bSet.omega) (h : Γ ≤ d.below rule t m (rationalTag v)) :
    Γ ≤ d.below rule t m (rationalTag u) := by
  refine (le_inf le_rfl h).trans ?_
  unfold ModelRiskCutNames.below gridBelowValue
  rw [hGraph,inf_iSup_eq']
  apply iSup_le
  intro x
  apply le_iSup_of_le x
  exact le_inf (inf_le_right.trans inf_le_left) (le_inf
    (inf_le_right.trans (inf_le_right.trans inf_le_left))
    (namedGridLess_threshold_mono m x u v huv (inf_le_left.trans hm)
      (inf_le_right.trans (inf_le_right.trans inf_le_right))))

set_option maxHeartbeats 1450000 in
theorem riskUpperAt_lowerAt_disjoint (d : ModelRiskCutNames B) {u v : ℚ} (huv : u ≤ v)
    (hGraph : d.gridLess = modelGridLessGraph B) :
    riskUpperAt d (rationalTag u) ⊓ riskLowerAt d (rationalTag v) ≤ ⊥ := by
  unfold riskUpperAt
  rw [iSup_inf_eq']
  apply iSup_le
  intro rule
  let G := (d.admissible rule ⊓ ⨅ t : bSet B, (t ∈ᴮ d.targets) ⟹
    ⨅ m : bSet B, (m ∈ᴮ bSet.omega) ⟹ (((m =ᴮ d.natZero)ᶜ) ⟹ (d.below rule t m (rationalTag u))ᶜ)) ⊓
      riskLowerAt d (rationalTag v)
  have hW : G ≤ ⨆ t : bSet B, (t ∈ᴮ d.targets) ⊓
      ⨆ m : bSet B, (m ∈ᴮ bSet.omega) ⊓ (((m =ᴮ d.natZero)ᶜ) ⊓ d.below rule t m (rationalTag v)) :=
    (le_inf (inf_le_right.trans (iInf_le _ rule)) (inf_le_left.trans inf_le_left)).trans bv_imp_elim
  refine (le_inf le_rfl hW).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro t
  rw [← inf_assoc,inf_iSup_eq']
  apply iSup_le
  intro m
  let D := (G ⊓ (t ∈ᴮ d.targets)) ⊓ (m ∈ᴮ bSet.omega) ⊓
    (((m =ᴮ d.natZero)ᶜ) ⊓ d.below rule t m (rationalTag v))
  have hG : D ≤ G := inf_le_left.trans (inf_le_left.trans inf_le_left)
  have ht : D ≤ t ∈ᴮ d.targets := inf_le_left.trans (inf_le_left.trans inf_le_right)
  have hm : D ≤ m ∈ᴮ bSet.omega := inf_le_left.trans inf_le_right
  have hne : D ≤ (m =ᴮ d.natZero)ᶜ := inf_le_right.trans inf_le_left
  have hBelow := namedGridBelow_threshold_mono d rule t m u v huv hGraph hm
    (inf_le_right.trans inf_le_right : D ≤ d.below rule t m (rationalTag v))
  have hT := (le_inf (hG.trans (inf_le_left.trans (inf_le_right.trans (iInf_le _ t)))) ht).trans bv_imp_elim
  have hM := (le_inf (hT.trans (iInf_le _ m)) hm).trans bv_imp_elim
  have hf : D ≤ ⊥ := (le_inf hBelow ((le_inf hM hne).trans bv_imp_elim)).trans inf_compl_eq_bot.le
  simpa only [D,inf_assoc] using hf

theorem riskUpper_lower_disjoint (d : ModelRiskCutNames B) {u l : ℚ} (hul : u ≤ l)
    (hRat : d.rationals = modelRationalNameCarrier B)
    (hOrder : ∀ a b : ℚ, (bSet.pair (rationalTag a) (rationalTag b) ∈ᴮ d.ratLess) = if a < b then ⊤ else ⊥)
    (hGraph : d.gridLess = modelGridLessGraph B) :
    riskUpperValue d (rationalTag u) ⊓ riskLowerValue d (rationalTag l) ≤ ⊥ := by
  rw [riskUpperValue_checked_thresholds d hRat,riskLowerValue_checked_thresholds d hRat,iSup_inf_eq']
  apply iSup_le
  intro q
  rw [inf_iSup_eq']
  apply iSup_le
  intro r
  by_cases hq : q < u <;> by_cases hr : l < r
  · simpa only [hOrder,if_pos hq,if_pos hr,top_inf_eq] using
      riskUpperAt_lowerAt_disjoint d (show q ≤ r from hq.le.trans (hul.trans hr.le)) hGraph
  · simp only [hOrder,if_neg hr,bot_inf_eq,inf_bot_eq,le_refl]
  · simp only [hOrder,if_neg hq,bot_inf_eq,le_refl]
  · simp only [hOrder,if_neg hq,bot_inf_eq,le_refl]

#print axioms riskUpper_lower_disjoint

end A4CH
