import A4CHAtomicFiberRule

/-! The actual atomic test-fiber rule is obtained from the named
high-score sections and their pairwise null compatibility. -/

open Lattice A4Borel A4CodedNull
open scoped Flypitch bSet

noncomputable section

namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- One selected atomic fiber rule works for every indexed target on
the fiber. Both successful-section measurability and high-score error
nullity are checked for the rule actually returned. -/
theorem omegaOne_atomicFiberRule_exists {Γ : B} {X S Y R L default N measure reals : bSet B}
    (hS : Γ ≤ sigmaFamilyValue X S) (hN : Γ ≤ sigmaIdealClosureValue N)
    (hEmpty : Γ ≤ (∅ : bSet B) ∈ᴮ N)
    (hSec : Γ ≤ ⨅ j : bSet B, (j ∈ᴮ omegaOne) ⟹ (namedRelationSection X R j ∈ᴮ S))
    (hAdd : Γ ≤ namedStrictMeasureAdditive (namedProbabilityAbove measure reals))
    (hBound : Γ ≤ namedStrictMeasureBounded X (namedProbabilityAbove measure reals))
    (hApprox : Γ ≤ ⨅ A : bSet B, (A ∈ᴮ S) ⟹
      ((A ∈ᴮ N)ᶜ ⟹ ⨆ k : ℕ, namedProbabilityAbove measure reals A (labelFiberThreshold k)))
    (hTyped : Γ ≤ bSet.is_func' (bSet.prod omegaOne X) Y L) (hd : Γ ≤ default ∈ᴮ Y)
    (hAgree : Γ ≤ ⨅ i : bSet B, (i ∈ᴮ omegaOne) ⟹
      ⨅ j : bSet B, (j ∈ᴮ omegaOne) ⟹ (namedAtomicAgreement X Y L i j ∈ᴮ S))
    (hDefault : Γ ≤ ⨅ i : bSet B, (i ∈ᴮ omegaOne) ⟹ (namedAtomicDefaultAgreement X L i default ∈ᴮ S))
    (hConflict : Γ ≤ ⨅ i : bSet B, (i ∈ᴮ omegaOne) ⟹ ⨅ j : bSet B, (j ∈ᴮ omegaOne) ⟹
      (namedRelationSection X (namedAtomicCompatibilityError X omegaOne R L i) j ∈ᴮ N)) :
    let J := namedEssentialTestIndices X omegaOne R N
    let rule := namedAtomicSelectedPredictor X omegaOne J Y R L default
    (Γ ≤ bSet.is_function X Y rule) ∧
      Γ ≤ ⨅ i : bSet B, (i ∈ᴮ omegaOne) ⟹
        ((namedAtomicFiberSuccess X omegaOne J Y R L default i ∈ᴮ S) ⊓
          (namedAtomicHighScoreMiss X omegaOne J Y R L default i ∈ᴮ N)) := by
  obtain ⟨hSub,hCount,_,_⟩ := omegaOne_essential_test_subfamily hS hN hEmpty hSec hAdd hBound hApprox
  refine ⟨namedAtomicSelectedPredictor_is_function X omegaOne _ Y R L default
    (bSet.check_Ord PSet.aleph_one_Ord) hSub hTyped hd,?_⟩
  apply le_iInf
  intro i
  rw [← deduction]
  let Δ := Γ ⊓ (i ∈ᴮ omegaOne)
  have hi : Δ ≤ i ∈ᴮ omegaOne := inf_le_right
  have hΓ : Δ ≤ Γ := inf_le_left
  have hA : Δ ≤ ⨅ j : bSet B, (j ∈ᴮ namedEssentialTestIndices X omegaOne R N) ⟹
      (namedAtomicAgreement X Y L i j ∈ᴮ S) := by
    have hh := (le_inf (hΓ.trans (hAgree.trans (iInf_le _ i))) hi).trans bv_imp_elim
    apply le_iInf
    intro j
    rw [← deduction]
    exact (le_inf (inf_le_left.trans (hh.trans (iInf_le _ j)))
      (bSet.mem_of_mem_subset (inf_le_left.trans (hΓ.trans hSub)) inf_le_right)).trans bv_imp_elim
  have hD : Δ ≤ namedAtomicDefaultAgreement X L i default ∈ᴮ S :=
    (le_inf (hΓ.trans (hDefault.trans (iInf_le _ i))) hi).trans bv_imp_elim
  refine le_inf (omegaOne_namedAtomicFiberSuccess_sigma (hΓ.trans hS)
    (hΓ.trans hCount) (hΓ.trans hSub) (hΓ.trans hSec) hA hD (hΓ.trans hd)) ?_
  exact omegaOne_atomicSelectedPredictor_highScore_miss_null (hΓ.trans hN) (hΓ.trans hEmpty) hi
    (hΓ.trans hCount) (hΓ.trans hTyped)
    ((le_inf (hΓ.trans (hConflict.trans (iInf_le _ i))) hi).trans bv_imp_elim)

#print axioms omegaOne_atomicFiberRule_exists

end A4CH
