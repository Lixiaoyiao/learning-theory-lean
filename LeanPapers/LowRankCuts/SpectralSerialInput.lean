import LeanPapers.LowRankCuts.HalfspaceSerialInput

/-! The serial member-query and Boolean gate model for the general learner
of Theorem 2.2, with the cut-rank bound supplied as an input parameter. -/

namespace LeanPapers.LowRankCuts

def polynomialSpectralSerialInputSteps (n R L e : ℕ) : ℕ :=
  let Q := learnerQueryPoly n R L
  let b := (n+1)*Q
  b*b+b+polynomialSpectralSerialLabelSteps n R L e Q

macro "binarySpectralFromSerialTape(" n:term "," R:term "," ε:term "," order:term ","
    f:term "," e:term "," bits:term ")" : term =>
  `(binaryTrainFromSerialTape $e (binarySpectralTrainWithSerialLabels $n $R $ε $order $f
      (rationalTrainingParameters $ε) (rationalTrainingRounds $ε)) $bits)

theorem binarySpectralFromSerialTape_spec (n R : ℕ) {ε : ℚ} (hε : 0 < ε) (hε' : ε < 1/2)
    (order : Equiv.Perm (Fin (n+1))) (f : Cube (Fin (n+1)) → Bool)
    (e : RationalTrainingTape n R ε ≃ Cube (Fin (rationalTrainingTapeBitCount n R ε)))
    (bits : Cube (Fin (rationalTrainingTapeBitCount n R ε))) :
    let L := inverseAccuracy ε
    let den := rationalInputDenBits ε
    let out := binarySpectralFromSerialTape(n,R,ε,order,f,e,bits)
    out.gates ≤ polynomialSpectralSerialInputSteps n R L den ∧
      ∀ x, (out.value x).value.Valid ∧
        (out.value x).value.interpret = rationalSpectralPredict n R ε order (rationalBit ∘ f)
          (rationalTrainingParameters ε) (rationalTrainingRounds ε) (e.symm bits) x ∧
        (out.value x).gates ≤ polynomialSpectralBoostEvalGates n R L den := by
  obtain ⟨hLoad,hCost⟩ := loadSerialBits_spec bits
  have he : (fun i => (loadSerialBits bits).value.get i) = bits := funext hLoad
  have hm := rationalTrainingTapeBitCount_le_poly n R hε
  obtain ⟨hTrain,hEval⟩ := binarySpectralTrainWithSerialLabels_spec n R R _ le_rfl hε hε'
    order f (e.symm bits) (rationalSpectralQueries_polynomial n R hε order (e.symm bits))
  dsimp only [binaryTrainFromSerialTape]
  rw [he]
  exact ⟨Nat.add_le_add (hCost.trans (Nat.add_le_add (Nat.mul_le_mul hm hm) hm)) hTrain,hEval⟩

/-- At least two thirds of the fixed-length fair input strings produce a
valid predictor within `ε` of the best signed low-rank-cut comparator. The
same program pays for serial input loading, prefetch, scans, and arithmetic. -/
theorem exists_binarySpectralFromFairSerialTape {n R : ℕ} {ε : ℚ} (hε : 0 < ε) (hε' : ε < 1/2)
    (order : Equiv.Perm (Fin (n+1))) (C : Set (Cube (Fin (n+1)) → ℝ)) (hNE : C.Nonempty)
    (f : Cube (Fin (n+1)) → Bool)
    (hC : ∀ c ∈ C, IsSigned c ∧ HasLowRankCuts order c R ((ε : ℝ)/(128*((n+1 : ℕ) : ℝ)))) :
    let labels := rationalBit ∘ f
    let L := inverseAccuracy ε
    let den := rationalInputDenBits ε
    ∃ e : RationalTrainingTape n R ε ≃ Cube (Fin (rationalTrainingTapeBitCount n R ε)),
      (2/3 : ℝ) ≤ eventMass (fun bits =>
        let out := binarySpectralFromSerialTape(n,R,ε,order,f,e,bits)
        signedError (realCast labels) (realCast (fun x => (out.value x).value.interpret)) ≤
          sInf (signedError (realCast labels) '' C) + (ε : ℝ) ∧
        out.gates ≤ polynomialSpectralSerialInputSteps n R L den ∧
        ∀ x, (out.value x).value.Valid ∧ (out.value x).gates ≤ polynomialSpectralBoostEvalGates n R L den) := by
  obtain ⟨e⟩ := rationalTrainingTapeBitEquiv_exists n R ε
  refine ⟨e,?_⟩
  let labels := rationalBit ∘ f
  let Good (draws : RationalTrainingTape n R ε) :=
    signedError (realCast labels) (realCast (rationalSpectralPredict n R ε order labels
      (rationalTrainingParameters ε) (rationalTrainingRounds ε) draws)) ≤
      sInf (signedError (realCast labels) '' C) + (ε : ℝ)
  have hf : IsSigned (realCast labels) := by
    intro x
    cases hx : f x <;> simp [labels,rationalBit,hx]
  have h : (2/3 : ℝ) ≤ eventMass Good := rationalSpectral_agnostic_probability hε hε' order C hNE labels hf hC
  have hb := h.trans_eq (rationalTrainingTapeBitEquiv_eventMass n R ε e Good).symm
  apply hb.trans (eventMass_mono ?_)
  intro bits hs
  obtain ⟨hc,hEval⟩ := binarySpectralFromSerialTape_spec n R hε hε' order f e bits
  refine ⟨?_,hc,fun x => ⟨(hEval x).1,(hEval x).2.2⟩⟩
  have he : (fun x => ((binarySpectralFromSerialTape(n,R,ε,order,f,e,bits)).value x).value.interpret) =
      rationalSpectralPredict n R ε order labels (rationalTrainingParameters ε) (rationalTrainingRounds ε) (e.symm bits) :=
    funext (fun x => (hEval x).2.1)
  rw [he]
  exact hs

end LeanPapers.LowRankCuts
