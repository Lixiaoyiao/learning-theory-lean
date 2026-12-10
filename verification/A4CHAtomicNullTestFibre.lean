import A4CHNamedProductFubini
import A4CHTrainingPointAtoms

/-! At a positive training point, a joint-null measurable event has
a test-null fibre. Only the elementary product formula on rectangles
is used. -/

open Lattice A4Borel A4BooleanReal
open scoped bSet Flypitch

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem cut_le_zero_of_no_zero_bit {Γ : B} {C : bSet B}
    (hC : Γ ≤ C ∈ᴮ roundedCutCarrier B) (h : Γ ≤ (rationalTag 0 ∈ᴮ C)ᶜ) :
    Γ ≤ C ⊆ᴮ checkedCut 0 := by
  apply cutSubset_of_checked (roundedCut_subset hC)
  intro q
  rw [checkedCut_mem]
  by_cases hq : q < 0
  · rw [if_pos hq]
    exact le_top
  rw [if_neg hq]
  have h0 : Γ ⊓ (rationalTag q ∈ᴮ C) ≤ rationalTag 0 ∈ᴮ C := by
    rcases (le_of_not_gt hq).eq_or_lt with he | hl
    · rw [← he]
      exact inf_le_right
    · exact cut_down hC hl
  exact (le_inf h0 (inf_le_left.trans h)).trans_eq inf_compl_eq_bot

theorem namedZeroBit_of_pos_cut {Γ : B} {C : bSet B}
    (hC : Γ ≤ C ∈ᴮ roundedCutCarrier B) (hC0 : Γ ≤ checkedCut 0 ⊆ᴮ C)
    (hNe : Γ ≤ (C =ᴮ checkedCut 0)ᶜ) : Γ ≤ rationalTag 0 ∈ᴮ C := by
  rw [← compl_compl (rationalTag 0 ∈ᴮ C),le_compl_iff_disjoint_right,disjoint_iff_inf_le]
  let Δ := Γ ⊓ (rationalTag 0 ∈ᴮ C)ᶜ
  have he : Δ ≤ C =ᴮ checkedCut 0 := bSet.subset_ext
    (cut_le_zero_of_no_zero_bit (inf_le_left.trans hC) inf_le_right) (inf_le_left.trans hC0)
  exact (le_inf he (inf_le_left.trans hNe)).trans_eq inf_compl_eq_bot

private theorem nonnegativeMulCut_right_zero_of_pos_left {Γ : B} {C D : bSet B}
    (hC : Γ ≤ C ∈ᴮ roundedCutCarrier B) (hD : Γ ≤ D ∈ᴮ roundedCutCarrier B)
    (hPos : Γ ≤ rationalTag 0 ∈ᴮ C) (hProd : Γ ≤ nonnegativeMulCut C D ⊆ᴮ checkedCut 0) :
    Γ ≤ D ⊆ᴮ checkedCut 0 := by
  have rounded {Δ : B} {R : bSet B} (hR : Δ ≤ R ∈ᴮ roundedCutCarrier B)
      (hR0 : Δ ≤ rationalTag 0 ∈ᴮ R) : Δ ≤ ⨆ p : {p : ℚ // 0 < p}, rationalTag p.val ∈ᴮ R :=
    (le_inf ((hR.trans_eq (roundedCutCarrier_mem R)).trans (inf_le_right.trans (iInf_le _ (0:ℚ)))) hR0).trans
      bv_imp_elim
  apply cut_le_zero_of_no_zero_bit hD
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff_inf_le.mpr
  let Δ := Γ ⊓ (rationalTag 0 ∈ᴮ D)
  have hBoth : Δ ≤ (⨆ p : {p : ℚ // 0 < p}, rationalTag p.val ∈ᴮ C) ⊓
      (⨆ p : {p : ℚ // 0 < p}, rationalTag p.val ∈ᴮ D) :=
    le_inf (inf_le_left.trans (rounded hC hPos)) (rounded (inf_le_left.trans hD) inf_le_right)
  refine (le_inf le_rfl hBoth).trans ?_
  simp only [inf_iSup_eq',iSup_inf_eq']
  apply iSup_le
  intro r
  apply iSup_le
  intro q
  let K := Δ ⊓ ((rationalTag q.val ∈ᴮ C) ⊓ (rationalTag r.val ∈ᴮ D))
  have hM : K ≤ rationalTag 0 ∈ᴮ nonnegativeMulCut C D := by
    rw [nonnegativeMulCut_mem,if_neg (lt_irrefl (0:ℚ))]
    exact le_iSup_of_le ⟨(q.val,r.val),q.property,r.property,mul_pos q.property r.property⟩ inf_le_right
  have hZ := bSet.mem_of_mem_subset (inf_le_left.trans (inf_le_left.trans hProd)) hM
  simpa only [checkedCut_mem,if_neg (lt_irrefl (0:ℚ))] using hZ

/-- Measurability, nullity, and positive atom membership go through the
actual marginal and joint probability graph readings. -/
theorem namedJointNull_testFibre_null_at_atom {Γ : B} {S X σ τ ξ trGraph teGraph jGraph trNull teNull jNull : bSet B}
    (μ : NamedProbabilityCutReading Γ S σ trGraph trNull)
    (ν : NamedProbabilityCutReading Γ X τ teGraph teNull)
    (ρ : NamedProbabilityCutReading Γ (bSet.prod S X) ξ jGraph jNull)
    (hRect : NamedRectangleProductLaw Γ σ τ μ.mass ν.mass ρ.mass)
    (s H : bSet B)
    (hPoint : Γ ≤ ({s} : bSet B) ∈ᴮ σ) (hAtom : Γ ≤ (({s} : bSet B) ∈ᴮ trNull)ᶜ)
    (hH : Γ ≤ H ∈ᴮ ξ) (hNull : Γ ≤ H ∈ᴮ jNull)
    (hSection : Γ ≤ namedRelationSection X H s ∈ᴮ τ)
    (hMeasRect : Γ ≤ bSet.prod ({s} : bSet B) (namedRelationSection X H s) ∈ᴮ ξ) :
    Γ ≤ namedRelationSection X H s ∈ᴮ teNull := by
  let E := namedRelationSection X H s
  let A := ({s} : bSet B)
  let U := bSet.prod A E
  have hSub : Γ ≤ U ⊆ᴮ H := by
    rw [bSet.subset_unfold']
    apply le_iInf
    intro z
    rw [← deduction]
    let D := Γ ⊓ (z ∈ᴮ U)
    obtain ⟨u,hu,x,hx,hz⟩ := bSet.mem_prod_iff₂.mp (show D ≤ z ∈ᴮ U from inf_le_right)
    have hx' := hx.trans_eq (namedRelationSection_mem X H s x)
    have he : D ≤ z =ᴮ bSet.pair s x := bSet.bv_trans hz
      (bSet.pair_congr (bSet.eq_mem_singleton hu) bSet.bv_refl)
    exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl (hx'.trans inf_le_right)
  have hJoint0 : Γ ≤ ρ.mass H =ᴮ checkedCut 0 :=
    (le_inf (le_inf le_rfl hH) hNull).trans (le_bihimp_iff.mp (ρ.null_iff H)).1
  have hProduct0 : Γ ≤ nonnegativeMulCut (μ.mass A) (ν.mass E) ⊆ᴮ checkedCut 0 := by
    have hM := bSet.bv_rw'' hJoint0 (ρ.finite.mono hMeasRect hH hSub) bSet.B_ext_subset_right
    exact bSet.bv_rw'' (ϕ := fun R => R ⊆ᴮ checkedCut 0)
      ((le_inf (le_inf le_rfl hPoint) hSection).trans (hRect A E)) hM bSet.B_ext_subset_left
  have hTypedA := (le_inf le_rfl hPoint).trans (μ.finite.typed A)
  have hTypedE := (le_inf le_rfl hSection).trans (ν.finite.typed E)
  have hNonnegA := (le_inf le_rfl hPoint).trans (μ.finite.nonnegative A)
  have hNonnegE := (le_inf le_rfl hSection).trans (ν.finite.nonnegative E)
  have hNe : Γ ≤ (μ.mass A =ᴮ checkedCut 0)ᶜ := by
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    have hh := (le_inf (inf_le_left.trans (le_inf le_rfl hPoint)) inf_le_right).trans (le_bihimp_iff.mp (μ.null_iff A)).2
    exact (le_inf hh (inf_le_left.trans hAtom)).trans_eq inf_compl_eq_bot
  have he := bSet.subset_ext
    (nonnegativeMulCut_right_zero_of_pos_left hTypedA hTypedE (namedZeroBit_of_pos_cut hTypedA hNonnegA hNe) hProduct0) hNonnegE
  exact (le_inf (le_inf le_rfl hSection) he).trans (le_bihimp_iff.mp (ν.null_iff E)).2

#print axioms namedJointNull_testFibre_null_at_atom

end A4CH
