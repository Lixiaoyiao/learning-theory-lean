import LeanPapers.DirectSums.Risk.BorelRealSubspaceReduction
import LeanPapers.DirectSums.Risk.RationalIteratedRiskCuts

/-! The A.4 separation using Borel real subspaces and rational rule cuts. -/

open MeasureTheory

noncomputable section
namespace LeanPapers.DirectSums.Risk

/-- A real-subspace witness specified by rational cuts obtained from
admissible targetwise rules. -/
def RealSubspaceRuleCutSeparation : Prop :=
  ∃ (U V : Set ℝ) (_ : MeasurableSet U) (_ : MeasurableSet V) (_ : Nonempty V)
    (D : Measure U) (_ : IsProbabilityMeasure D)
    (H : Set {f : U → V // Measurable f}) (hH : Nonempty (BorelConcept H)) (r : ℕ → ℕ),
    letI := hH
    IidRuleCutSeparation D (fun f : BorelConcept H => f.val.val) r

/-- The original separation is equivalent to its real-subspace rational-cut
formulation. -/
theorem borelFixedMarginalSeparation_iff_realSubspaceRuleCuts :
    BorelFixedMarginalSeparation ↔ RealSubspaceRuleCutSeparation := by
  rw [borelFixedMarginalSeparation_iff_realSubspaces]
  constructor
  · rintro ⟨U,V,hU,hV,nV,D,hD,H,nH,r,hs⟩
    letI := hV.standardBorel
    letI := hD
    letI := nH
    exact ⟨U,V,hU,hV,nV,D,hD,H,nH,r,(iidBorelAsymptoticSeparation_iff_ruleCuts D H r).mp hs⟩
  · rintro ⟨U,V,hU,hV,nV,D,hD,H,nH,r,hs⟩
    letI := hV.standardBorel
    letI := hD
    letI := nH
    exact ⟨U,V,hU,hV,nV,D,hD,H,nH,r,(iidBorelAsymptoticSeparation_iff_ruleCuts D H r).mpr hs⟩

end LeanPapers.DirectSums.Risk
