import A4NamedIidCompletedBase
import A4NamedCircleIIDCompletionExact
import A4MarkedCircleCanonicalProductGeometry

/-! For the split product stage, the original test sampler and the
canonical test probability over the completed base have identical
completed event families and probability graphs. -/

open LeanPapers.DirectSums.Risk A4Probability A4CH A4BooleanReal A4Borel A4SectionRisk Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem graph_subset_of_family_and_mass {G : B} {X σ τ g h n m : bSet B}
    (μ : NamedProbabilityCutReading G X σ g n) (ν : NamedProbabilityCutReading G X τ h m)
    (hμ : G ≤ bSet.is_function σ (roundedCutCarrier B) g)
    (hσ : G ≤ σ ⊆ᴮ τ)
    (hMass : ∀ U, G ⊓ (U ∈ᴮ σ) ≤ μ.mass U =ᴮ ν.mass U) :
    G ≤ g ⊆ᴮ h := by
  apply namedEvent_subset_of_mem
  intro z
  let D := G ⊓ (z ∈ᴮ g)
  have hD : D ≤ G := inf_le_left
  have hz := bSet.mem_of_mem_subset (hD.trans (hμ.trans inf_le_right))
    (inf_le_right : D ≤ z ∈ᴮ g)
  obtain ⟨U,hU,p,_,he⟩ := bSet.mem_prod_iff₂.mp hz
  have hU' := bSet.mem_of_mem_subset (hD.trans hσ) hU
  have hOld : D ≤ bSet.pair U p ∈ᴮ g := bSet.mem_congr he bSet.bv_refl inf_le_right
  have hp : D ≤ p =ᴮ μ.mass U :=
    bSet.eq_of_is_func_of_eq (hD.trans (hμ.trans (inf_le_left.trans inf_le_left))) bSet.bv_refl hOld
      ((le_inf hD hU).trans (μ.lookup U))
  have hP := bSet.bv_trans he (bSet.pair_congr bSet.bv_refl
    (bSet.bv_trans hp ((le_inf hD hU).trans (hMass U))))
  exact bSet.mem_congr (bSet.bv_symm hP) bSet.bv_refl ((le_inf hD hU').trans (ν.lookup U))

/-- The actual completed graphs are identical in the finite IID
completion comparison, also when the two generating families differ. -/
theorem NamedIidProductSeries.completedBase_graph_eq {G : B} {X σ g m : bSet B}
    {μ : NamedProbabilityCutReading G X σ g m}
    (P : NamedIidProductSeries μ) (Q : NamedIidProductSeries μ.completion.reading) (n : ℕ) :
    G ≤ (Q.reading n).completion.graph =ᴮ (P.reading n).completion.graph := by
  obtain ⟨hef,_,hMass⟩ := P.completedBase_agree Q n
  have hSub := bSet.subset_subset_of_eq' hef
  let A := (Q.reading n).completion
  let C := (P.reading n).completion
  apply bSet.subset_ext
  · exact graph_subset_of_family_and_mass A.reading C.reading A.is_probability.function hSub.1 hMass
  · refine graph_subset_of_family_and_mass C.reading A.reading C.is_probability.function hSub.2 (fun U => ?_)
    exact bSet.bv_symm ((le_inf inf_le_left (bSet.mem_of_mem_subset
      (inf_le_left.trans hSub.2) inf_le_right)).trans (hMass U))

#print axioms NamedIidProductSeries.completedBase_graph_eq

end A4CH

namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

set_option maxHeartbeats 2500000 in
/-- The test family and test probability of the original product
stage agree with the canonical split experiment. -/
theorem circleProduct_testCompletedAgreement {I : Type} (T : Name I) (n r : ℕ) :
    ((⊤ : B I) ≤ (markedCircleProductRiskNames T r n).testComplete =ᴮ
      ((circleCanonicalStageReference T).product n r).testComplete) ∧
    ((⊤ : B I) ≤ (markedCircleProductRiskNames T r n).testMeasure =ᴮ
      ((circleCanonicalStageReference T).product n r).testMeasure) := by
  let p := circleCanonicalStageReference T
  let P := p.series
  let Q := p.testSeries n
  have hOld := markedCircleIIDCompletion_eq_canonical (circleBorelReading I) P r
  have hFam := (P.completedBase_agree Q r).1
  have hGraph := P.completedBase_graph_eq Q r
  exact ⟨bSet.bv_trans hOld.1 (bSet.bv_symm hFam), bSet.bv_trans hOld.2 (bSet.bv_symm hGraph)⟩

#print axioms circleProduct_testCompletedAgreement

end A4MarkedCircle
