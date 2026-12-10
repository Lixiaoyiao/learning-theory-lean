import A4CHAtomicNamedReadingsOn

/-! The strict rational probability tests consumed by the selectors
are consequences of the actual named probability graph. -/

open Lattice A4Borel A4BooleanReal
open scoped Flypitch bSet

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem namedProbabilityAbove_measurable {Γ D : B} {X σ graph N E : bSet B} {q : ℚ}
    (g : NamedProbabilityCutGraph Γ X σ graph N) (hDG : D ≤ Γ)
    (h : D ≤ namedProbabilityAbove graph (roundedCutCarrier B) E q) : D ≤ E ∈ᴮ σ := by
  refine (le_inf le_rfl h).trans ?_
  unfold namedProbabilityAbove
  rw [inf_iSup_eq']
  apply iSup_le
  intro p
  exact bSet.mem_left_of_prod_mem (bSet.mem_of_mem_subset
    (inf_le_left.trans (hDG.trans (g.function.trans inf_le_right))) (inf_le_right.trans (inf_le_left.trans inf_le_right)))

private theorem namedProbAbove_read {Γ D : B} {X σ graph N E : bSet B} {q : ℚ}
    (g : NamedProbabilityCutGraph Γ X σ graph N) (L : NamedProbabilityCutReading Γ X σ graph N)
    (hDG : D ≤ Γ) (h : D ≤ namedProbabilityAbove graph (roundedCutCarrier B) E q) :
    D ≤ rationalTag q ∈ᴮ L.mass E := by
  have hE := namedProbabilityAbove_measurable g hDG h
  exact ((le_inf (le_inf hDG hE) h).trans_eq (L.above_eq g.function E q)).trans inf_le_right

private theorem namedProbAbove_write {Γ D : B} {X σ graph N E : bSet B} {q : ℚ}
    (g : NamedProbabilityCutGraph Γ X σ graph N) (L : NamedProbabilityCutReading Γ X σ graph N)
    (hDG : D ≤ Γ) (hE : D ≤ E ∈ᴮ σ) (h : D ≤ rationalTag q ∈ᴮ L.mass E) :
    D ≤ namedProbabilityAbove graph (roundedCutCarrier B) E q :=
  ((le_inf (le_inf hDG hE) h).trans_eq (L.above_eq g.function E q).symm).trans inf_le_right

theorem NamedProbabilityCutGraph.strict_additive {Γ : B} {X σ graph N : bSet B}
    (g : NamedProbabilityCutGraph Γ X σ graph N) (L : NamedProbabilityCutReading Γ X σ graph N) :
    Γ ≤ namedStrictMeasureAdditive (namedProbabilityAbove graph (roundedCutCarrier B)) := by
  apply le_iInf
  intro A
  apply le_iInf
  intro C
  apply le_iInf
  intro r
  apply le_iInf
  intro s
  rw [← deduction]
  let gt := namedProbabilityAbove graph (roundedCutCarrier B)
  let D := Γ ⊓ ((gt A r ⊓ gt C s) ⊓ namedDisjointValue A C)
  have hΓ : D ≤ Γ := inf_le_left
  have hA : D ≤ gt A r := inf_le_right.trans (inf_le_left.trans inf_le_left)
  have hC : D ≤ gt C s := inf_le_right.trans (inf_le_left.trans inf_le_right)
  have hAs := namedProbabilityAbove_measurable g hΓ hA
  have hCs := namedProbabilityAbove_measurable g hΓ hC
  have hU := namedUnion₂_sigma (hΓ.trans g.sigma) hAs hCs
  have he := (le_inf (le_inf hΓ (le_inf hAs hCs)) (inf_le_right.trans inf_le_right)).trans (L.finite.disjointAdd A C)
  have h_r := namedProbAbove_read g L hΓ hA
  have h_s := namedProbAbove_read g L hΓ hC
  have hTyped := (le_inf hΓ hAs).trans (L.finite.typed A)
  have hRound : D ≤ ⨆ p : {p : ℚ // r < p}, rationalTag p.val ∈ᴮ L.mass A :=
    (le_inf ((hTyped.trans_eq (roundedCutCarrier_mem _)).trans (inf_le_right.trans (iInf_le _ r))) h_r).trans bv_imp_elim
  apply namedProbAbove_write g L hΓ hU
  refine bSet.mem_congr bSet.bv_refl he ?_
  refine (le_inf le_rfl hRound).trans ?_
  rw [inf_iSup_eq',addCut_mem]
  apply iSup_le
  intro p
  exact le_iSup_of_le ⟨(p.val,s),(by change r+s < p.val+s; linarith [p.property])⟩ (le_inf inf_le_right (inf_le_left.trans h_s))

theorem NamedProbabilityCutGraph.strict_bounded {Γ : B} {X σ graph N : bSet B}
    (g : NamedProbabilityCutGraph Γ X σ graph N) (L : NamedProbabilityCutReading Γ X σ graph N) :
    Γ ≤ namedStrictMeasureBounded X (namedProbabilityAbove graph (roundedCutCarrier B)) := by
  apply le_iInf
  intro A
  apply le_iInf
  intro r
  rw [← deduction,le_compl_iff_disjoint_right,disjoint_iff_inf_le]
  let D := (Γ ⊓ (A ⊆ᴮ X)) ⊓ namedProbabilityAbove graph (roundedCutCarrier B) A r.val
  have hΓ : D ≤ Γ := inf_le_left.trans inf_le_left
  have hA := namedProbabilityAbove_measurable g hΓ (show D ≤ namedProbabilityAbove graph (roundedCutCarrier B) A r.val from inf_le_right)
  have h := bSet.mem_of_mem_subset ((le_inf hΓ hA).trans (L.finite.bounded A))
    (namedProbAbove_read g L hΓ (show D ≤ namedProbabilityAbove graph (roundedCutCarrier B) A r.val from inf_le_right))
  simpa only [checkedCut_mem,if_neg (not_lt_of_ge r.property)] using h

theorem NamedProbabilityCutGraph.strict_positive_approx {Γ : B} {X σ graph N : bSet B}
    (g : NamedProbabilityCutGraph Γ X σ graph N) (L : NamedProbabilityCutReading Γ X σ graph N) :
    Γ ≤ ⨅ A : bSet B, (A ∈ᴮ σ) ⟹
      ((A ∈ᴮ N)ᶜ ⟹ ⨆ k : ℕ, namedProbabilityAbove graph (roundedCutCarrier B) A (labelFiberThreshold k)) := by
  apply le_iInf
  intro A
  rw [← deduction,← deduction]
  let D := (Γ ⊓ (A ∈ᴮ σ)) ⊓ (A ∈ᴮ N)ᶜ
  have hΓ : D ≤ Γ := inf_le_left.trans inf_le_left
  have hA : D ≤ A ∈ᴮ σ := inf_le_left.trans inf_le_right
  have hTyped : D ≤ L.mass A ∈ᴮ roundedCutCarrier B := (le_inf hΓ hA).trans (L.finite.typed A)
  have h0 : D ≤ checkedCut 0 ⊆ᴮ L.mass A := (le_inf hΓ hA).trans (L.finite.nonnegative A)
  have hNe : D ≤ (L.mass A =ᴮ checkedCut 0)ᶜ := by
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    have hN := (le_inf (inf_le_left.trans (le_inf hΓ hA)) inf_le_right).trans (le_bihimp_iff.mp (L.null_iff A)).2
    exact (le_inf hN (inf_le_left.trans inf_le_right)).trans_eq inf_compl_eq_bot
  have hPos := namedZeroBit_of_pos_cut hTyped h0 hNe
  have hRound : D ≤ ⨆ p : {p : ℚ // 0 < p}, rationalTag p.val ∈ᴮ L.mass A :=
    (le_inf ((hTyped.trans_eq (roundedCutCarrier_mem _)).trans (inf_le_right.trans (iInf_le _ (0:ℚ)))) hPos).trans bv_imp_elim
  refine (le_inf le_rfl hRound).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro p
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt p.property
  have hp : labelFiberThreshold k < p.val := by simpa only [labelFiberThreshold,Nat.cast_succ] using hk
  exact le_iSup_of_le k (namedProbAbove_write g L (inf_le_left.trans hΓ) (inf_le_left.trans hA) (cut_down hTyped hp))

#print axioms NamedProbabilityCutGraph.strict_additive
#print axioms NamedProbabilityCutGraph.strict_bounded
#print axioms NamedProbabilityCutGraph.strict_positive_approx

end A4CH
