import A4CHNamedStrictProbabilityLaw
import A4CHDiffuseFallbackMeasure

/-! Count test-label atoms using only their actual measurable singleton
fibres, then obtain the diffuse training exception from iid marginals. -/

open Lattice A4Borel A4CodedNull A4BooleanReal
open scoped Flypitch bSet

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem measuredLabelFibre_ext (X lab graph reals : bSet B) (q : ℚ) :
    bSet.B_ext (fun y => namedProbabilityAbove graph reals (namedLabelFiber X lab y) q) := by
  have hc (y z : bSet B) : (y =ᴮ z) ≤ namedLabelFiber X lab y =ᴮ namedLabelFiber X lab z := by
    have step (y z : bSet B) (h : (y =ᴮ z) ≤ y =ᴮ z) :
        (y =ᴮ z) ≤ namedLabelFiber X lab y ⊆ᴮ namedLabelFiber X lab z := by
      apply namedEvent_subset_of_mem
      intro x
      rw [namedLabelFiber_mem,namedLabelFiber_mem]
      exact le_inf (inf_le_right.trans inf_le_left) (bSet.mem_congr
        (bSet.pair_congr bSet.bv_refl (inf_le_left.trans h)) bSet.bv_refl (inf_le_right.trans inf_le_right))
    apply bSet.subset_ext (step y z le_rfl)
    apply namedEvent_subset_of_mem
    intro x
    rw [namedLabelFiber_mem,namedLabelFiber_mem]
    exact le_inf (inf_le_right.trans inf_le_left) (bSet.mem_congr
      (bSet.pair_congr bSet.bv_refl (bSet.bv_symm inf_le_left)) bSet.bv_refl (inf_le_right.trans inf_le_right))
  have he : bSet.B_ext (fun A => namedProbabilityAbove graph reals A q) := by
    unfold namedProbabilityAbove
    exact bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf (bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_left)
      bSet.B_ext_const)
  exact bSet.B_ext_term (fun A => namedProbabilityAbove graph reals A q) (namedLabelFiber X lab)
    he (fun h => h.trans (hc _ _))

theorem namedProbabilityAtoms_countable_of_measurable_fibres {Γ : B} {X Y σ graph N label : bSet B}
    (g : NamedProbabilityCutGraph Γ X σ graph N) (L : NamedProbabilityCutReading Γ X σ graph N)
    (hLabel : Γ ≤ bSet.is_func label)
    (hMeas : ∀ y, Γ ⊓ (y ∈ᴮ Y) ≤ namedLabelFiber X label y ∈ᴮ σ) :
    Γ ≤ bSet.injects_into (namedNonnullLabels X Y label N) bSet.omega := by
  apply namedNonnullLabels_countable hLabel (g.strict_additive L) (g.strict_bounded L)
    (measuredLabelFibre_ext X label graph (roundedCutCarrier B))
  apply le_iInf
  intro y
  rw [← deduction]
  exact (le_inf (inf_le_left.trans ((g.strict_positive_approx L).trans
    (iInf_le _ (namedLabelFiber X label y)))) (hMeas y)).trans bv_imp_elim

/-- The diffuse fallback exception is truly train-null. Only label
fibres are required to be measurable for the test law's atom argument. -/
theorem namedDiffuseTrainingExceptional_null_of_Borel_fibres {Γ : B}
    {S X Y atoms embed label σ measure inputNull trainNull testNull : bSet B}
    (n : ℕ) (g : NamedProbabilityCutGraph Γ X σ measure testNull)
    (L : NamedProbabilityCutReading Γ X σ measure testNull)
    (hLabel : Γ ≤ bSet.is_func label)
    (hMeas : ∀ y, Γ ⊓ (y ∈ᴮ Y) ≤ namedLabelFiber X label y ∈ᴮ σ)
    (hInput : Γ ≤ sigmaIdealClosureValue inputNull) (hTrain : Γ ≤ sigmaIdealClosureValue trainNull)
    (hInputEmpty : Γ ≤ (∅ : bSet B) ∈ᴮ inputNull) (hTrainEmpty : Γ ≤ (∅ : bSet B) ∈ᴮ trainNull)
    (hInj : Γ ≤ bSet.is_inj embed)
    (hSingleton : Γ ≤ ⨅ x : bSet B, ((x ∈ᴮ X) ⊓ (x ∈ᴮ atoms)ᶜ) ⟹ (({x} : bSet B) ∈ᴮ inputNull))
    (hMarginal : ∀ j : Fin n, Γ ≤ ⨅ C : bSet B, (C ∈ᴮ inputNull) ⟹
      (namedTrainingCoordinatePreimage S C j.val ∈ᴮ trainNull)) :
    Γ ≤ namedDiffuseTrainingExceptional S X Y atoms embed label testNull n ∈ᴮ trainNull :=
  namedDiffuseTrainingExceptional_null n hInput hTrain hInputEmpty hTrainEmpty hInj hSingleton hMarginal
    (namedProbabilityAtoms_countable_of_measurable_fibres g L hLabel hMeas)

#print axioms namedDiffuseTrainingExceptional_null_of_Borel_fibres

end A4CH
