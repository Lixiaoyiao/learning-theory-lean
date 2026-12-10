import A4CHNamedIidTrainingRiskLaws
import A4CHNamedSplitIidRiskLaws

/-! The product experiment inherits the actual finite tuple carrier of
the single-stage target family. -/

open A4Borel A4SectionRisk Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem exists_namedSplitIidRiskLaws_with_targets {G : B} {X σ graph nulls : bSet B}
    {μ : NamedProbabilityCutReading G X σ graph nulls} {n : ℕ} {singleNames : ModelRiskCutNames B}
    (K : NamedIidTrainingRiskLaws μ n singleNames) (r : ℕ) (names : ModelRiskCutNames B) :
    let opts := { names with targets := namedIidCarrier r K.d.targets }
    ∃ L : NamedSplitIidRiskLaws K.train K.test r opts,
      (L.d.targets = namedIidCarrier r K.d.targets) ∧
      ∀ t : Fin r → bSet B, (⨅ i, t i ∈ᴮ K.d.targets) ≤ atomicTupleName r t ∈ᴮ L.d.targets := by
  obtain ⟨L⟩ := exists_namedSplitIidRiskLaws K.train K.test
    (K.trainGraph.function.trans (inf_le_left.trans inf_le_left))
    (K.testGraph.function.trans (inf_le_left.trans inf_le_left))
    r { names with targets := namedIidCarrier r K.d.targets }
  have ht : L.d.targets = namedIidCarrier r K.d.targets := L.readouts.2.2.2.2
  refine ⟨L,ht,fun t => ?_⟩
  rw [ht,namedIidCarrier,namedIidCylinder_mem_tuple]

#print axioms exists_namedSplitIidRiskLaws_with_targets

end A4CH
