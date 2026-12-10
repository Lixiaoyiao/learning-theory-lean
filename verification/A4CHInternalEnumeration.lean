import A4GeneratedBorel
import Flypitch4.ForcingCH

/-! Internal CH enumeration in the Boolean model, including all checked
ordinal prefixes and reindexing of quantification over the named family. -/

open Lattice A4Borel
open scoped Flypitch bSet Cardinal

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

abbrev binaryReals : bSet B := bSet.bv_powerset bSet.omega
abbrev omegaOne : bSet B := bSet.check PSet.aleph_one

theorem internalCH_surjects_reals {Γ : B}
    (hCH : Γ ≤ bSet.CH₂) (hUncountable : Γ ≤ (bSet.larger_than bSet.omega (omegaOne : bSet B))ᶜ) :
    Γ ≤ bSet.surjects_onto omegaOne (binaryReals : bSet B) := by
  have hOrdinal : Γ ≤ bSet.Ord (omegaOne : bSet B) := bSet.check_Ord PSet.aleph_one_Ord
  apply bSet.surjects_onto_of_larger_than_and_exists_mem
  · have h := hCH.trans (compl_le_compl (le_iSup
      (fun y : bSet B => bSet.Ord y ⊓ (bSet.larger_than bSet.omega y)ᶜ ⊓
        (bSet.larger_than y binaryReals)ᶜ) omegaOne))
    rw [← compl_compl (bSet.larger_than omegaOne (binaryReals : bSet B))]
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    apply bv_absurd (bSet.Ord (omegaOne : bSet B) ⊓ (bSet.larger_than bSet.omega omegaOne)ᶜ ⊓
      (bSet.larger_than omegaOne binaryReals)ᶜ)
    · exact le_inf (le_inf (inf_le_left.trans hOrdinal) (inf_le_left.trans hUncountable)) inf_le_right
    · exact inf_le_left.trans h
  · exact le_iSup_of_le (∅ : bSet B) (bSet.bv_powerset_spec.mp bSet.empty_subset)

private theorem namedSurjection_comp {Γ : B} {X Y Z : bSet B}
    (hF : Γ ≤ bSet.surjects_onto X Y) (hG : Γ ≤ bSet.surjects_onto Y Z) :
    Γ ≤ bSet.surjects_onto X Z := by
  refine (le_inf hF hG).trans ?_
  unfold bSet.surjects_onto
  rw [iSup_inf_eq']
  apply iSup_le
  intro f
  rw [inf_iSup_eq']
  apply iSup_le
  intro g
  let Δ := bSet.is_surj_onto X Y f ⊓ bSet.is_surj_onto Y Z g
  have hf : Δ ≤ bSet.is_func' X Y f := inf_le_left.trans inf_le_left
  have hg : Δ ≤ bSet.is_func' Y Z g := inf_le_right.trans inf_le_left
  exact le_iSup_of_le (bSet.is_func'_comp hf hg)
    (le_inf (le_inf (bSet.is_func'_comp_is_func hf hg) (bSet.is_func'_comp_is_total hf hg))
      (bSet.is_func'_comp_surj hf hg (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)))

/-- Actual internal CH enumeration for every nonempty named family with
an internal injection into binary reals. -/
theorem internalCH_enumerates_real_coded_family {Γ : B} {H : bSet B}
    (hCH : Γ ≤ bSet.CH₂) (hUncountable : Γ ≤ (bSet.larger_than bSet.omega (omegaOne : bSet B))ᶜ)
    (hCode : Γ ≤ bSet.injects_into H binaryReals) (hNonempty : Γ ≤ bSet.exists_mem H) :
    Γ ≤ bSet.surjects_onto omegaOne H :=
  namedSurjection_comp (internalCH_surjects_reals hCH hUncountable)
    (bSet.surjects_onto_of_injects_into' hCode hNonempty)

/-- Every proper initial segment of the checked first uncountable
ordinal has an actual internal countable enumeration or injection. -/
theorem checkedOmegaOne_countable_predecessors :
    (⊤ : B) ≤ ⨅ i : bSet B, (i ∈ᴮ omegaOne) ⟹ bSet.injects_into i bSet.omega := by
  apply le_iInf
  intro i
  rw [← deduction]
  exact bSet.injects_into_omega_of_mem_aleph_one_check inf_le_right

open collapse_algebra in
/-- In the actual collapse algebra the CH and uncountability conditions
of the enumerator are available on every Boolean condition. -/
theorem collapse_enumerates_real_coded_family {Γ : 𝔹_collapse} {H : bSet 𝔹_collapse}
    (hCode : Γ ≤ bSet.injects_into H binaryReals) (hNonempty : Γ ≤ bSet.exists_mem H) :
    Γ ≤ bSet.surjects_onto omegaOne H :=
  internalCH_enumerates_real_coded_family (le_top.trans CH₂_true) omega_lt_aleph_one_collapse hCode hNonempty

/-- A named enumeration reindexes a genuine internal universal
quantifier, including on conditions where the graph is only locally valid. -/
theorem forall_along_named_surjection {Γ : B} {X H f : bSet B} (P : bSet B → B)
    (hf : Γ ≤ bSet.is_surj_onto X H f) :
    Γ ⊓ (⨅ t : bSet B, (t ∈ᴮ H) ⟹ P t) =
      Γ ⊓ (⨅ i : bSet B, (i ∈ᴮ X) ⟹ ⨅ t : bSet B, (bSet.pair i t ∈ᴮ f) ⟹ P t) := by
  let Q := ⨅ t : bSet B, (t ∈ᴮ H) ⟹ P t
  let W := ⨅ i : bSet B, (i ∈ᴮ X) ⟹ ⨅ t : bSet B, (bSet.pair i t ∈ᴮ f) ⟹ P t
  change Γ ⊓ Q = Γ ⊓ W
  apply le_antisymm
  · apply le_inf inf_le_left
    apply le_iInf
    intro i
    rw [← deduction]
    apply le_iInf
    intro t
    rw [← deduction]
    have hi : (Γ ⊓ Q) ⊓ (i ∈ᴮ X) ⊓ (bSet.pair i t ∈ᴮ f) ≤ i ∈ᴮ X :=
      inf_le_left.trans inf_le_right
    have ht : (Γ ⊓ Q) ⊓ (i ∈ᴮ X) ⊓ (bSet.pair i t ∈ᴮ f) ≤ t ∈ᴮ H :=
      named_function_value_mem (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans (hf.trans inf_le_left))))
        hi inf_le_right
    exact (le_inf (inf_le_left.trans (inf_le_left.trans (inf_le_right.trans (iInf_le _ t)))) ht).trans bv_imp_elim
  · apply le_inf inf_le_left
    apply le_iInf
    intro t
    rw [← deduction]
    let Δ := (Γ ⊓ W) ⊓ (t ∈ᴮ H)
    have ht : Δ ≤ ⨆ i : bSet B, (i ∈ᴮ X) ⊓ (bSet.pair i t ∈ᴮ f) :=
      (le_inf (inf_le_left.trans (inf_le_left.trans (hf.trans (inf_le_right.trans (iInf_le _ t))))) inf_le_right).trans bv_imp_elim
    refine (le_inf le_rfl ht).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro i
    let Δi := Δ ⊓ ((i ∈ᴮ X) ⊓ (bSet.pair i t ∈ᴮ f))
    have hi : Δi ≤ i ∈ᴮ X := inf_le_right.trans inf_le_left
    have hw : Δi ≤ W := inf_le_left.trans (inf_le_left.trans inf_le_right)
    have hAt : Δi ≤ (i ∈ᴮ X) ⟹ (⨅ z : bSet B, (bSet.pair i z ∈ᴮ f) ⟹ P z) :=
      hw.trans (iInf_le _ i)
    have h : Δi ≤ ⨅ z : bSet B, (bSet.pair i z ∈ᴮ f) ⟹ P z :=
      (le_inf hAt hi).trans bv_imp_elim
    exact (le_inf (h.trans (iInf_le _ t)) (inf_le_right.trans inf_le_right)).trans bv_imp_elim

#print axioms collapse_enumerates_real_coded_family
#print axioms checkedOmegaOne_countable_predecessors
#print axioms forall_along_named_surjection

end A4CH
