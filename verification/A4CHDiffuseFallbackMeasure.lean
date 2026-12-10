import A4CHNamedMeasureAtoms
import A4CHDiffuseFallbackDecision

/-! Test-first diffuse fallback under the elementary laws of a named
probability graph, with no atom-countability assumption. -/

open Lattice A4CodedNull
open scoped Flypitch bSet

noncomputable section

namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedDiffuseTrainingExceptional_null_of_measure {Γ : B}
    {S X Y atoms embed label measure reals inputNull trainNull testNull : bSet B}
    (n : ℕ) (hLabel : Γ ≤ bSet.is_func label)
    (hAdd : Γ ≤ namedStrictMeasureAdditive (namedProbabilityAbove measure reals))
    (hBound : Γ ≤ namedStrictMeasureBounded X (namedProbabilityAbove measure reals))
    (hApprox : Γ ≤ ⨅ A : bSet B, (A ⊆ᴮ X) ⟹
      ((A ∈ᴮ testNull)ᶜ ⟹ ⨆ k : ℕ, namedProbabilityAbove measure reals A (labelFiberThreshold k)))
    (hInput : Γ ≤ sigmaIdealClosureValue inputNull) (hTrain : Γ ≤ sigmaIdealClosureValue trainNull)
    (hInputEmpty : Γ ≤ (∅ : bSet B) ∈ᴮ inputNull) (hTrainEmpty : Γ ≤ (∅ : bSet B) ∈ᴮ trainNull)
    (hInj : Γ ≤ bSet.is_inj embed)
    (hSingleton : Γ ≤ ⨅ x : bSet B, ((x ∈ᴮ X) ⊓ (x ∈ᴮ atoms)ᶜ) ⟹ (({x} : bSet B) ∈ᴮ inputNull))
    (hMarginal : ∀ j : Fin n, Γ ≤ ⨅ C : bSet B, (C ∈ᴮ inputNull) ⟹
      (namedTrainingCoordinatePreimage S C j.val ∈ᴮ trainNull)) :
    Γ ≤ namedDiffuseTrainingExceptional S X Y atoms embed label testNull n ∈ᴮ trainNull :=
  namedDiffuseTrainingExceptional_null n hInput hTrain hInputEmpty hTrainEmpty hInj hSingleton hMarginal
    (namedProbabilityAtoms_countable hLabel hAdd hBound hApprox)

/-- At a good training record on the diffuse branch, the named rule
using the appropriate training fallback disagrees with the true test
label outside an actual test-null set. -/
theorem namedDiffuseDecisionFallback_wrong_off_testNull {Γ : B}
    {S X A Y atoms embed label default s testNull : bSet B} (n : ℕ) (f : bSet B → bSet B)
    (hN : Γ ≤ sigmaIdealClosureValue testNull)
    (hS : Γ ≤ bSet.is_func s) (hE : Γ ≤ bSet.is_func' X Y embed) (hD : Γ ≤ default ∈ᴮ Y)
    (hs : Γ ≤ s ∈ᴮ S) (hLive : Γ ≤ diffuseTrainingValue X atoms s n)
    (hOff : Γ ≤ (s ∈ᴮ namedDiffuseTrainingExceptional S X Y atoms embed label testNull n)ᶜ)
    (hEval : Γ ≤ ⨅ (x : bSet B) (a : bSet B), ((x ∈ᴮ X) ⊓ (a ∈ᴮ A)) ⟹
      ((f (bSet.pair (bSet.pair s x) a) ∈ᴮ Y) ⊓
        diffuseFallbackValue X atoms embed default s (f (bSet.pair (bSet.pair s x) a)) n)) :
    ∃ N : bSet B, Γ ≤ N ∈ᴮ testNull ∧
      Γ ≤ ⨅ (x : bSet B) (a : bSet B) (y : bSet B),
        (((x ∈ᴮ X) ⊓ (a ∈ᴮ A)) ⊓ (bSet.pair x y ∈ᴮ label) ⊓ (x ∈ᴮ N)ᶜ) ⟹
          (y =ᴮ f (bSet.pair (bSet.pair s x) a))ᶜ := by
  let N := namedDiffuseFallbackTestSuccess X Y atoms embed label default s n
  refine ⟨N,namedDiffuseFallbackTestSuccess_null n hN hS hE hD hs hLive hOff,?_⟩
  apply le_iInf
  intro x
  apply le_iInf
  intro a
  apply le_iInf
  intro y
  rw [← deduction]
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff_inf_le.mpr
  let q := bSet.pair (bSet.pair s x) a
  let Δ := (Γ ⊓ ((((x ∈ᴮ X) ⊓ (a ∈ᴮ A)) ⊓ (bSet.pair x y ∈ᴮ label)) ⊓ (x ∈ᴮ N)ᶜ)) ⊓ (y =ᴮ f q)
  have hΓ : Δ ≤ Γ := inf_le_left.trans inf_le_left
  have hXA : Δ ≤ (x ∈ᴮ X) ⊓ (a ∈ᴮ A) :=
    inf_le_left.trans (inf_le_right.trans (inf_le_left.trans inf_le_left))
  have hF : Δ ≤ (f q ∈ᴮ Y) ⊓ diffuseFallbackValue X atoms embed default s (f q) n :=
    (le_inf (hΓ.trans ((hEval.trans (iInf_le _ x)).trans (iInf_le _ a))) hXA).trans bv_imp_elim
  have hLab : Δ ≤ bSet.pair x (f q) ∈ᴮ label :=
    (le_inf inf_le_right (inf_le_left.trans (inf_le_right.trans (inf_le_left.trans inf_le_right)))).trans
      (bSet.B_ext_pair_mem_right y (f q))
  have hIn : Δ ≤ x ∈ᴮ N := by
    rw [namedDiffuseFallbackTestSuccess_mem]
    exact le_inf (hXA.trans inf_le_left) (le_iSup_of_le (f q) (le_inf (hF.trans inf_le_left)
      (le_inf hLab (hF.trans inf_le_right))))
  exact (le_inf hIn (inf_le_left.trans (inf_le_right.trans inf_le_right))).trans_eq inf_compl_eq_bot

#print axioms namedDiffuseTrainingExceptional_null_of_measure
#print axioms namedDiffuseDecisionFallback_wrong_off_testNull

end A4CH
