import LeanPapers.LowRankCuts.BinaryHalfspaceSerialCost

/-! A concrete initial load from a serial fair-bit input, followed by the
prefetch and Boolean arithmetic execution. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators

/-- The scanner revisits the start of the input for each logical address.
The destination table writes one bit for each of these reads. -/
def loadSerialBits {m : ℕ} (bits : Cube (Fin m)) : BinaryWork (Vector Bool m) :=
  let tape := List.ofFn bits
  let reads := Vector.ofFn (fun i : Fin m => serialBitRead i tape)
  ⟨Vector.ofFn (fun i => (reads.get i).value), (∑ i, (reads.get i).inspected) + m⟩

private theorem vectorOfFn_get {n : ℕ} {X : Type*} (f : Fin n → X) (i : Fin n) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

theorem loadSerialBits_spec {m : ℕ} (bits : Cube (Fin m)) :
    (∀ i, (loadSerialBits bits).value.get i = bits i) ∧ (loadSerialBits bits).gates ≤ m*m+m := by
  constructor
  · intro i
    simp only [loadSerialBits, vectorOfFn_get]
    exact congrArg SerialBitRead.value (serialInputBit_spec bits i)
  · simp only [loadSerialBits, vectorOfFn_get]
    apply Nat.add_le_add_right
    calc
      _ ≤ ∑ _ : Fin m, m := Finset.sum_le_sum (fun i _ => by
        rw [show serialBitRead i (List.ofFn bits) = ⟨bits i, i.val+1⟩ from serialInputBit_spec bits i]
        exact i.isLt)
      _ = _ := by simp

def binaryTrainFromSerialTape {T P : Type*} {m : ℕ} (e : T ≃ Cube (Fin m))
    (train : T → BinaryWork P) (bits : Cube (Fin m)) : BinaryWork P :=
  let input := loadSerialBits bits
  let draws := e.symm (fun i => input.value.get i)
  let out := train draws
  ⟨out.value, input.gates + out.gates⟩

macro "binaryHalfspaceFromSerialTape(" n:term "," ε:term "," order:term "," f:term "," e:term "," bits:term ")" : term =>
  `(binaryTrainFromSerialTape $e (fun draws => binaryHalfspaceTrainWithSerialLabels($n,$ε,$order,$f,draws)) $bits)
def polynomialHalfspaceSerialInputSteps (n L e : ℕ) : ℕ :=
  let p := (n+1)*halfspacePackedQueryBudget n L
  p*p+p + polynomialHalfspaceSerialLabelSteps n L e

theorem binaryHalfspaceFromSerialTape_spec (n : ℕ) {ε : ℚ} (hε : 0 < ε) (hε' : ε < 1/2)
    (order : Equiv.Perm (Fin (n+1))) (f : Cube (Fin (n+1)) → Bool)
    (e : RationalTrainingTape n (rationalHalfspaceRank (n+1) ε) ε ≃
      Cube (Fin (rationalTrainingTapeBitCount n (rationalHalfspaceRank (n+1) ε) ε)))
    (bits : Cube (Fin (rationalTrainingTapeBitCount n (rationalHalfspaceRank (n+1) ε) ε))) :
    let R := rationalHalfspaceRank (n+1) ε
    let cfg := rationalTrainingParameters ε
    let M := rationalTrainingRounds ε
    let L := inverseAccuracy ε
    let den := rationalInputDenBits ε
    let out := binaryHalfspaceFromSerialTape(n,ε,order,f,e,bits)
    out.gates ≤ polynomialHalfspaceSerialInputSteps n L den ∧
      ∀ x, (out.value x).value.Valid ∧
        (out.value x).value.interpret = rationalSpectralPredict n R ε order (rationalBit ∘ f) cfg M (e.symm bits) x ∧
        (out.value x).gates ≤ polynomialHalfspaceEvalGates n L den := by
  obtain ⟨hv, hg⟩ := loadSerialBits_spec bits
  have he : (fun i => (loadSerialBits bits).value.get i) = bits := funext hv
  obtain ⟨hm, _⟩ := halfspacePackedInputBounds n hε order f (e.symm bits)
  have hsetup := Nat.add_le_add (Nat.mul_le_mul hm hm) hm
  obtain ⟨hc, hp⟩ := binaryHalfspaceTrainWithSerialLabels_spec n hε hε' order f (e.symm bits)
  dsimp only [binaryTrainFromSerialTape]
  rw [he]
  exact ⟨Nat.add_le_add (hg.trans hsetup) hc, hp⟩

/-- Accuracy on fair packed bits together with actual load, prefetch, scan,
and Boolean arithmetic costs in the serial-read model. -/
theorem binaryHalfspaceFromSerialTape_probability {n : ℕ} {ε : ℚ} (hε : 0 < ε) (hε' : ε < 1/2)
    (order : Equiv.Perm (Fin (n+1))) (f : Cube (Fin (n+1)) → Bool)
    (e : RationalTrainingTape n (rationalHalfspaceRank (n+1) ε) ε ≃
      Cube (Fin (rationalTrainingTapeBitCount n (rationalHalfspaceRank (n+1) ε) ε))) :
    let L := inverseAccuracy ε
    let den := rationalInputDenBits ε
    let labels := rationalBit ∘ f
    2/3 ≤ eventMass (fun bits =>
      let out := binaryHalfspaceFromSerialTape(n,ε,order,f,e,bits)
      signedError (realCast labels) (realCast (fun x => (out.value x).value.interpret)) ≤
        sInf (signedError (realCast labels) '' halfspaceClass (n+1)) + (ε : ℝ) ∧
      out.gates ≤ polynomialHalfspaceSerialInputSteps n L den ∧
      ∀ x, (out.value x).value.Valid ∧ (out.value x).gates ≤ polynomialHalfspaceEvalGates n L den) := by
  let R := rationalHalfspaceRank (n+1) ε
  let cfg := rationalTrainingParameters ε
  let M := rationalTrainingRounds ε
  let labels := rationalBit ∘ f
  let good (draws : RationalTrainingTape n R ε) :=
    signedError (realCast labels) (realCast (rationalSpectralPredict n R ε order labels cfg M draws)) ≤
      sInf (signedError (realCast labels) '' halfspaceClass (n+1)) + (ε : ℝ)
  have h : (2/3 : ℝ) ≤ eventMass good := rationalSpectral_halfspaces_probability hε hε' order f
  have hb := h.trans_eq (rationalTrainingTapeBitEquiv_eventMass n R ε e good).symm
  refine hb.trans (eventMass_mono ?_)
  intro bits hs
  obtain ⟨ht, he⟩ := binaryHalfspaceFromSerialTape_spec n hε hε' order f e bits
  have ho : (fun x => ((binaryHalfspaceFromSerialTape(n,ε,order,f,e,bits)).value x).value.interpret) =
      rationalSpectralPredict n R ε order labels cfg M (e.symm bits) :=
    funext fun x => (he x).2.1
  refine ⟨?_, ht, fun x => ⟨(he x).1, (he x).2.2⟩⟩
  rw [ho]
  exact hs

/-- A fair-bit representation for the serial learner, using the product
encoding of the independent samples. -/
theorem exists_binaryHalfspaceFromFairSerialTape {n : ℕ} {ε : ℚ} (hε : 0 < ε) (hε' : ε < 1/2)
    (order : Equiv.Perm (Fin (n+1))) (f : Cube (Fin (n+1)) → Bool) :
    let R := rationalHalfspaceRank (n+1) ε
    let L := inverseAccuracy ε
    let den := rationalInputDenBits ε
    let labels := rationalBit ∘ f
    ∃ e : RationalTrainingTape n R ε ≃ Cube (Fin (rationalTrainingTapeBitCount n R ε)),
    2/3 ≤ eventMass (fun bits =>
      let out := binaryHalfspaceFromSerialTape(n,ε,order,f,e,bits)
      signedError (realCast labels) (realCast (fun x => (out.value x).value.interpret)) ≤
        sInf (signedError (realCast labels) '' halfspaceClass (n+1)) + (ε : ℝ) ∧
      out.gates ≤ polynomialHalfspaceSerialInputSteps n L den ∧
      ∀ x, (out.value x).value.Valid ∧ (out.value x).gates ≤ polynomialHalfspaceEvalGates n L den) := by
  obtain ⟨e⟩ := rationalTrainingTapeBitEquiv_exists n (rationalHalfspaceRank (n+1) ε) ε
  exact ⟨e,binaryHalfspaceFromSerialTape_probability hε hε' order f e⟩

end LeanPapers.LowRankCuts

