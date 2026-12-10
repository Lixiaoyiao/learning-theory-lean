import LeanPapers.LowRankCuts.DNFConcreteSeparator
import LeanPapers.LowRankCuts.SpectralSerialInput

/-! The E.1 agnostic learner with the supplied rank bound and no term-list input. -/

namespace LeanPapers.LowRankCuts

open scoped Classical

noncomputable section

/-- All DNFs with the supplied prefix-separator budget, with no bound on
the length of a witnessing presentation needed by the learner. -/
def prefixSeparatorBudgetClass (n b : ℕ) : Set (Cube (Fin n) → ℝ) :=
  ⋃ s, prefixSeparatorClass n s b

set_option maxHeartbeats 1000000 in
/-- The checked spectral learner trains from the signed membership labels,
the dimension, the separator budget, and its fair random input. -/
theorem exists_prefixSeparator_binaryLearner {n b : ℕ} {ε : ℚ}
    (hε : 0 < ε) (hε' : ε < 1/2) (f : Cube (Fin (n+1)) → Bool) :
    let R := 1+2^b
    let order := Equiv.refl (Fin (n+1))
    let labels := rationalBit ∘ f
    let L := inverseAccuracy ε
    let den := rationalInputDenBits ε
    ∃ e : RationalTrainingTape n R ε ≃ Cube (Fin (rationalTrainingTapeBitCount n R ε)),
      (2/3 : ℝ) ≤ eventMass (fun bits =>
        let out := binarySpectralFromSerialTape(n,R,ε,order,f,e,bits)
        signedError (realCast labels) (realCast (fun x => (out.value x).value.interpret)) ≤
          sInf (signedError (realCast labels) '' prefixSeparatorBudgetClass (n+1) b) + (ε : ℝ) ∧
        out.gates ≤ polynomialSpectralSerialInputSteps n R L den ∧
        ∀ x, (out.value x).value.Valid ∧ (out.value x).gates ≤ polynomialSpectralBoostEvalGates n R L den) := by
  have hNE : (prefixSeparatorBudgetClass (n+1) b).Nonempty := by
    let terms : Fin 0 → Conjunction (Fin (n+1)) := Fin.elim0
    refine ⟨dnfSign Finset.univ (fun i => (terms i).holds),Set.mem_iUnion.mpr ⟨0,?_⟩⟩
    exact ⟨0,le_rfl,terms,fun cut => by simp [separatorVariables],rfl⟩
  apply exists_binarySpectralFromFairSerialTape hε hε' _ _ hNE f
  intro c hc
  obtain ⟨_,hm⟩ := Set.mem_iUnion.mp hc
  obtain ⟨m,_,terms,hb,rfl⟩ := hm
  refine ⟨fun z => ?_,?_⟩
  · unfold dnfSign
    split <;> simp
  · intro j hj hjn
    obtain ⟨M,hM,hErr⟩ := dnf_prefixSeparator_hasLowRankCuts terms hb j hj hjn
    have hεR : 0 < (ε : ℝ) := by exact_mod_cast hε
    exact ⟨M,hM,hErr.trans (by positivity)⟩

end

end LeanPapers.LowRankCuts

