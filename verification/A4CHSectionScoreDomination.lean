import A4CHModelSectionScores

/-! Convert genuine test-null misses of the high-score fibre into the
probability comparison consumed by the training mesh argument. -/

open A4Borel A4BooleanReal A4SectionRisk Lattice
open scoped bSet Flypitch

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedSectionScore_le_of_testNull {Γ : B} (d : ModelRiskCutNames B)
    {rule t H N testNull : bSet B}
    (hGraph : NamedProbabilityCutGraph Γ d.testing d.testComplete d.testMeasure testNull)
    (ν : NamedProbabilityCutReading Γ d.testing d.testComplete d.testMeasure testNull)
    (f g : NamedUnitTrainingScore Γ d.training d.trainComplete)
    (hHigh : ∀ s, Γ ⊓ (s ∈ᴮ d.training) ≤
      bSet.pair (namedRelationSection d.testing H s) (f.value s) ∈ᴮ d.testMeasure)
    (hRule : ∀ s, (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ N)ᶜ ≤
      bSet.pair (namedModelSuccessSection d rule t s) (g.value s) ∈ᴮ d.testMeasure)
    (hMiss : ∀ s, (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ N)ᶜ ≤
      ⨆ F : bSet B, (F ∈ᴮ testNull) ⊓ ((F ∈ᴮ d.testComplete) ⊓
        (namedRelativeComplement (namedRelationSection d.testing H s) (namedModelSuccessSection d rule t s) ⊆ᴮ F))) :
    ∀ s, (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ N)ᶜ ≤ f.value s ⊆ᴮ g.value s := by
  intro s
  let D := (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ N)ᶜ
  let A := namedRelationSection d.testing H s
  let C := namedModelSuccessSection d rule t s
  have hDG : D ≤ Γ := inf_le_left.trans inf_le_left
  have hFn := hGraph.function.trans (inf_le_left.trans inf_le_left)
  have hDomain := hGraph.function.trans inf_le_right
  have hAf : D ≤ bSet.pair A (f.value s) ∈ᴮ d.testMeasure := inf_le_left.trans (hHigh s)
  have hCg : D ≤ bSet.pair C (g.value s) ∈ᴮ d.testMeasure := hRule s
  have hA : D ≤ A ∈ᴮ d.testComplete := bSet.mem_left_of_prod_mem (bSet.mem_of_mem_subset (hDG.trans hDomain) hAf)
  have hC : D ≤ C ∈ᴮ d.testComplete := bSet.mem_left_of_prod_mem (bSet.mem_of_mem_subset (hDG.trans hDomain) hCg)
  have hExt : bSet.B_ext (fun F : bSet B => (F ∈ᴮ testNull) ⊓ ((F ∈ᴮ d.testComplete) ⊓
      (namedRelativeComplement A C ⊆ᴮ F))) :=
    bSet.B_ext_inf bSet.B_ext_mem_left (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_subset_right)
  obtain ⟨F,hF⟩ := bSet.exists_convert (hMiss s) hExt
  have hF' := hF.trans (inf_le_right.trans inf_le_left)
  have h0 := (le_inf (le_inf hDG hF') (hF.trans inf_le_left)).trans (le_bihimp_iff.mp (ν.null_iff F)).1
  have hμ := (ν.finite.on hDG).mono_ae hA hC hF' h0 (hF.trans (inf_le_right.trans inf_le_right))
  have hf : D ≤ ν.mass A =ᴮ f.value s := bSet.eq_of_is_func_of_eq (hDG.trans hFn) bSet.bv_refl
    ((le_inf hDG hA).trans (ν.lookup A)) hAf
  have hg : D ≤ ν.mass C =ᴮ g.value s := bSet.eq_of_is_func_of_eq (hDG.trans hFn) bSet.bv_refl
    ((le_inf hDG hC).trans (ν.lookup C)) hCg
  exact bSet.bv_rw'' hg (bSet.bv_rw'' hf hμ bSet.B_ext_subset_left) bSet.B_ext_subset_right

#print axioms namedSectionScore_le_of_testNull

end A4CH
