import A4CHNamedOmegaScoreTable

/-! Canonical checked-index readings of one actual internal target
enumeration cover every mixed target name. -/

open Lattice
open scoped bSet Flypitch

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedOmegaOne_surjection_checked_targets {Γ : B} {T E : bSet B}
    (hEnum : Γ ≤ bSet.is_surj_onto (omegaOne : bSet B) T E) :
    ∃ t : (omegaOne : bSet B).type → bSet B,
      (∀ i, Γ ≤ t i ∈ᴮ T) ∧
      (∀ i, Γ ≤ bSet.pair ((omegaOne : bSet B).func i) (t i) ∈ᴮ E) ∧
      ∀ u : bSet B, Γ ⊓ (u ∈ᴮ T) ≤ ⨆ i, u =ᴮ t i := by
  let W : bSet B := omegaOne
  have hAt (i : W.type) : ∃ v : bSet B, Γ ≤ (v ∈ᴮ T) ⊓ (bSet.pair (W.func i) v ∈ᴮ E) := by
    have hi : Γ ≤ W.func i ∈ᴮ W := by
      change Γ ≤ (omegaOne : bSet B).func i ∈ᴮ (omegaOne : bSet B)
      rw [omegaOne_checkedIndex_cover]
      exact le_iSup_of_le i bSet.bv_refl
    have h := (le_inf ((hEnum.trans (inf_le_left.trans inf_le_right)).trans (iInf_le _ (W.func i))) hi).trans
      bv_imp_elim
    exact bSet.exists_convert h (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_right)
  choose t ht using hAt
  refine ⟨t,fun i => (ht i).trans inf_le_left,fun i => (ht i).trans inf_le_right,?_⟩
  intro u
  let D := Γ ⊓ (u ∈ᴮ T)
  have hD : D ≤ ⨆ v : bSet B, (v ∈ᴮ W) ⊓ (bSet.pair v u ∈ᴮ E) :=
    (le_inf (inf_le_left.trans ((hEnum.trans inf_le_right).trans (iInf_le _ u))) inf_le_right).trans bv_imp_elim
  refine (le_inf le_rfl hD).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro v
  let F := D ⊓ ((v ∈ᴮ W) ⊓ (bSet.pair v u ∈ᴮ E))
  have hV : F ≤ ⨆ i : W.type, v =ᴮ W.func i := by
    change F ≤ ⨆ i : (omegaOne : bSet B).type, v =ᴮ (omegaOne : bSet B).func i
    rw [← omegaOne_checkedIndex_cover]
    exact inf_le_right.trans inf_le_left
  refine (le_inf le_rfl hV).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro i
  apply le_iSup_of_le i
  have hG : F ⊓ (v =ᴮ W.func i) ≤ Γ := inf_le_left.trans (inf_le_left.trans inf_le_left)
  exact bSet.eq_of_is_func_of_eq (hG.trans (hEnum.trans (inf_le_left.trans inf_le_left))) inf_le_right
    (inf_le_left.trans (inf_le_right.trans inf_le_right)) (hG.trans ((ht i).trans inf_le_right))

#print axioms namedOmegaOne_surjection_checked_targets

end A4CH
