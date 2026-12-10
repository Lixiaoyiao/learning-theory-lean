import A4CHNamedIidTrainingRiskLaws
import A4CHConceptNames

/-! A normalized actual law and a nonempty family of typed concepts
supply a genuine default label on the whole forcing condition. -/

open A4BooleanReal A4Borel Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem NamedProbabilityCutReading.exists_point_of_one {G : B} {X σ graph nulls : bSet B}
    (μ : NamedProbabilityCutReading G X σ graph nulls) : G ≤ bSet.exists_mem X := by
  let D := G ⊓ (bSet.exists_mem X)ᶜ
  rw [← compl_compl (bSet.exists_mem X),le_compl_iff_disjoint_right,disjoint_iff_inf_le]
  change D ≤ ⊥
  have he : D ≤ X =ᴮ (∅ : bSet B) := by
    apply bSet.subset_ext ?_ bSet.empty_subset
    apply namedEvent_subset_of_mem
    intro z
    have hz : D ⊓ (z ∈ᴮ X) ≤ bSet.exists_mem X :=
      inf_le_right.trans (le_iSup (fun a : bSet B => a ∈ᴮ X) z)
    exact ((le_inf hz (inf_le_left.trans inf_le_right)).trans inf_compl_eq_bot.le).trans bot_le
  have h := bSet.bv_trans (bSet.bv_symm (inf_le_left.trans μ.one))
    (bSet.bv_trans ((le_inf inf_le_left he).trans (μ.finite.congr _ _)) (inf_le_left.trans μ.finite.empty))
  have hn := bSet.subset_of_eq h
  exact hn.trans_eq ((checkedCut_subset_checked 1 0).trans (if_neg (by norm_num)))

theorem exists_namedDefaultLabel_of_typed_concept {G : B} {X Y σ graph nulls f : bSet B}
    (μ : NamedProbabilityCutReading G X σ graph nulls) (hf : G ≤ bSet.is_function X Y f) :
    ∃ y : bSet B, G ≤ y ∈ᴮ Y := by
  obtain ⟨x,hx⟩ := bSet.exists_convert μ.exists_point_of_one bSet.B_ext_mem_left
  exact ⟨bSet.function_eval hf x hx, (show G ≤
    (bSet.function_eval hf x hx ∈ᴮ Y) ⊓ (bSet.pair x (bSet.function_eval hf x hx) ∈ᴮ f) from
      bSet.function_eval_spec).trans inf_le_left⟩

#print axioms exists_namedDefaultLabel_of_typed_concept

end A4CH
