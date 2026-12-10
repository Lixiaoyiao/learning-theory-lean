import A4CHDerivationGraftEval
import A4CHDerivationComponents

/-! Exact set operations on the evaluated root of the concrete real graft. -/

open Lattice A4Borel
open scoped Flypitch bSet

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- The new root computes the exact Boolean membership of the named union,
or its complement inside the named source. -/
theorem graftedDerivation_result_mem (X : bSet B) (F : ℕ → bSet B) (neg : Bool) (x : bSet B) :
    (x ∈ᴮ namedDerivationResult X (graftedDerivationValuation X F neg) (bSet.of_nat 0)) =
      if neg then (x ∈ᴮ X) ⊓ (⨆ k : ℕ, x ∈ᴮ namedDerivationResult X (F k) (bSet.of_nat 0))ᶜ
      else ⨆ k : ℕ, x ∈ᴮ namedDerivationResult X (F k) (bSet.of_nat 0) := by
  simp only [namedDerivationResult_mem,graftedValuation_bit,graftedValuationRow,
    ← inf_iSup_eq']
  cases neg
  · simp
  · simp [compl_inf,inf_sup_left]

/-- An actual disjoint graft evaluates its root to a named countable union. -/
theorem graftedDerivation_union {Γ : B} (X generators : bSet B) (codes F : ℕ → bSet B)
    (hShape : ∀ k, Γ ≤ codedDerivationShape (codes k))
    (hF : ∀ k, Γ ≤ codedDerivationEvaluation X generators (codes k) (F k)) :
    Γ ≤ codedDerivationValue X generators (graftedDerivationCode codes false)
      (namedIndexedUnion fun k => namedDerivationResult X (F k) (bSet.of_nat 0)) := by
  have hN (k : ℕ) : Γ ≤ codedDerivationBit (codes k) 0 0 0 :=
    ((hShape k).trans inf_le_right).trans_eq (codedDerivationUnary_mem _ 0 0)
  refine le_inf (graftedDerivation_shape codes false (fun k => (hShape k).trans (inf_le_left.trans inf_le_right)))
    (le_iSup_of_le (graftedDerivationValuation X F false)
    (le_inf (graftedDerivation_evaluates X generators codes F false hN hF) ?_))
  apply bSet.subset_ext
  all_goals
    rw [bSet.subset_unfold']
    apply le_iInf
    intro x
    rw [namedIndexedUnion_mem,graftedDerivation_result_mem]
    exact deduction.mp inf_le_right

/-- Repeating the same branch gives a code for the relative complement. -/
theorem graftedDerivation_complement {Γ : B} (X generators code F C : bSet B)
    (hShape : Γ ≤ codedDerivationShape code)
    (hF : Γ ≤ codedDerivationEvaluation X generators code F)
    (hC : Γ ≤ relativeComplementValue X (namedDerivationResult X F (bSet.of_nat 0)) C) :
    Γ ≤ codedDerivationValue X generators (graftedDerivationCode (fun _ => code) true) C := by
  have hN : Γ ≤ codedDerivationBit code 0 0 0 :=
    (hShape.trans inf_le_right).trans_eq (codedDerivationUnary_mem _ 0 0)
  refine le_inf (graftedDerivation_shape (fun _ => code) true (fun _ => hShape.trans (inf_le_left.trans inf_le_right)))
    (le_iSup_of_le (graftedDerivationValuation X (fun _ => F) true)
      (le_inf (graftedDerivation_evaluates X generators (fun _ => code) (fun _ => F) true (fun _ => hN)
        (fun _ => hF)) ?_))
  have hc (x : bSet B) : Γ ⊓ (x ∈ᴮ X) ≤ biimp (x ∈ᴮ C) ((x ∈ᴮ namedDerivationResult X F (bSet.of_nat 0))ᶜ) :=
    (le_inf (inf_le_left.trans ((hC.trans inf_le_right).trans (iInf_le _ x))) inf_le_right).trans bv_imp_elim
  apply bSet.subset_ext
  · rw [bSet.subset_unfold']
    apply le_iInf
    intro x
    rw [← deduction,graftedDerivation_result_mem]
    simp only [ite_true,iSup_const]
    have hx : Γ ⊓ (x ∈ᴮ C) ≤ x ∈ᴮ X :=
      bSet.mem_of_mem_subset (inf_le_left.trans (hC.trans inf_le_left)) inf_le_right
    exact le_inf hx ((le_inf (((le_inf inf_le_left hx).trans (hc x)).trans biimp_mp) inf_le_right).trans bv_imp_elim)
  · rw [bSet.subset_unfold']
    apply le_iInf
    intro x
    rw [← deduction,graftedDerivation_result_mem]
    simp only [ite_true,iSup_const]
    exact (le_inf (((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans (hc x)).trans biimp_mpr)
      (inf_le_right.trans inf_le_right)).trans bv_imp_elim

#print axioms graftedDerivation_result_mem
#print axioms graftedDerivation_union
#print axioms graftedDerivation_complement

end A4CH



