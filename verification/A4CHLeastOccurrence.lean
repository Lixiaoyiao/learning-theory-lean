import A4CHRiskEnumeration

/-! The ordinal enumeration has a least occurrence of each target.
Its strict predecessor set has an internal injection into omega. -/

open Lattice A4Borel
open scoped Flypitch bSet

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- The least occurrence guard is defined using actual ordinal membership
and the actual lookup relation of the model's enumeration. -/
def firstTargetOccurrence (U f t i : bSet B) : B :=
  (i ∈ᴮ U) ⊓ (bSet.pair i t ∈ᴮ f) ⊓
    ⨅ j : bSet B, (j ∈ᴮ U) ⟹ ((bSet.pair j t ∈ᴮ f) ⟹ (j ∈ᴮ i)ᶜ)

theorem exists_firstTargetOccurrence {Γ : B} {U H f t : bSet B}
    (hW : Γ ≤ bSet.epsilon_well_founded U) (hOnto : Γ ≤ bSet.is_surj_onto U H f)
    (ht : Γ ≤ t ∈ᴮ H) :
    Γ ≤ ⨆ i : bSet B, firstTargetOccurrence U f t i := by
  let S := bSet.subset.mk (u := U) (fun k => bSet.pair (U.func k) t ∈ᴮ f)
  have hS (i : bSet B) : (i ∈ᴮ S) = (i ∈ᴮ U) ⊓ (bSet.pair i t ∈ᴮ f) :=
    comprehension_mem_value _ _ bSet.B_ext_pair_mem_left _
  have hEx : Γ ≤ ⨆ i : bSet B, i ∈ᴮ S := by
    have h := (le_inf ((hOnto.trans inf_le_right).trans (iInf_le _ t)) ht).trans bv_imp_elim
    simpa only [hS] using h
  have hne : Γ ≤ (S =ᴮ (∅ : bSet B))ᶜ := by
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    refine (le_inf (inf_le_left.trans hEx) inf_le_right).trans ?_
    rw [iSup_inf_eq']
    apply iSup_le
    intro i
    exact bSet.bot_of_mem_empty (bSet.mem_congr bSet.bv_refl inf_le_right inf_le_left)
  have hFew : Γ ≤ S ⊆ᴮ U := bSet.subset.mk_subset
  have hAt := (le_inf (hW.trans (iInf_le _ S)) hFew).trans bv_imp_elim
  have hm := (le_inf hAt hne).trans bv_imp_elim
  refine hm.trans (iSup_le fun i => le_iSup_of_le i ?_)
  unfold firstTargetOccurrence
  simp only [hS,curry_uncurry]
  exact le_rfl

theorem firstTargetOccurrence_unique {Γ : B} {U f t i j : bSet B}
    (hW : Γ ≤ bSet.epsilon_well_orders U)
    (hi : Γ ≤ firstTargetOccurrence U f t i)
    (hj : Γ ≤ firstTargetOccurrence U f t j) : Γ ≤ i =ᴮ j := by
  have hiU : Γ ≤ i ∈ᴮ U := hi.trans (inf_le_left.trans inf_le_left)
  have hjU : Γ ≤ j ∈ᴮ U := hj.trans (inf_le_left.trans inf_le_left)
  have hti : Γ ≤ bSet.pair i t ∈ᴮ f := hi.trans (inf_le_left.trans inf_le_right)
  have htj : Γ ≤ bSet.pair j t ∈ᴮ f := hj.trans (inf_le_left.trans inf_le_right)
  have hd := (le_inf (((le_inf (hW.trans (bSet.epsilon_dichotomy U i j)) hiU).trans bv_imp_elim)) hjU).trans bv_imp_elim
  have hnij : Γ ≤ (i ∈ᴮ j)ᶜ :=
    (le_inf ((le_inf ((hj.trans inf_le_right).trans (iInf_le _ i)) hiU).trans bv_imp_elim) hti).trans bv_imp_elim
  have hnji : Γ ≤ (j ∈ᴮ i)ᶜ :=
    (le_inf ((le_inf ((hi.trans inf_le_right).trans (iInf_le _ j)) hjU).trans bv_imp_elim) htj).trans bv_imp_elim
  let D := (i ∈ᴮ j)ᶜ ⊓ (j ∈ᴮ i)ᶜ
  refine (le_inf (le_inf hnij hnji) hd).trans ?_
  change D ⊓ ((i =ᴮ j) ⊔ (i ∈ᴮ j) ⊔ (j ∈ᴮ i)) ≤ i =ᴮ j
  rw [inf_sup_left,inf_sup_left]
  exact sup_le (sup_le inf_le_right
    (((le_inf inf_le_right (inf_le_left.trans inf_le_left)).trans_eq inf_compl_eq_bot).trans bot_le))
    (((le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans_eq inf_compl_eq_bot).trans bot_le)

/-- In any model where a named ordinal enumerates a family, its first
occurrences at omega-one have countable strict predecessor sets. -/
theorem omegaOne_enumeration_first_countably_preceded {Γ : B} {H f : bSet B}
    (hf : Γ ≤ bSet.is_surj_onto omegaOne H f) :
    Γ ≤ ⨅ t : bSet B, (t ∈ᴮ H) ⟹
      ⨆ i : bSet B, firstTargetOccurrence omegaOne f t i ⊓ bSet.injects_into i bSet.omega := by
  apply le_iInf
  intro t
  rw [← deduction]
  have hord : (⊤ : B) ≤ bSet.Ord (omegaOne : bSet B) := bSet.check_Ord PSet.aleph_one_Ord
  have hw : Γ ⊓ (t ∈ᴮ H) ≤ bSet.epsilon_well_founded (omegaOne : bSet B) :=
    le_top.trans (hord.trans (inf_le_left.trans inf_le_right))
  refine (exists_firstTargetOccurrence hw (inf_le_left.trans hf) inf_le_right).trans (iSup_le fun i => ?_)
  apply le_iSup_of_le i
  apply le_inf le_rfl
  exact (le_inf (le_top.trans (checkedOmegaOne_countable_predecessors.trans (iInf_le _ i)))
    (inf_le_left.trans inf_le_left)).trans bv_imp_elim

#print axioms exists_firstTargetOccurrence
#print axioms firstTargetOccurrence_unique
#print axioms omegaOne_enumeration_first_countably_preceded

end A4CH


