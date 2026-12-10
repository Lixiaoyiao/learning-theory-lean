import LeanPapers.LowRankCuts.BinaryPivotChoice

/-! The Jacobi stopping test on a bounded binary energy accumulator. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix

private def offCoordinate {m w : ℕ} (A : Matrix (Fin m) (Fin m) (BinaryFraction w))
    (k : Fin (m * m)) : BinaryFraction w :=
  let ij := finProdFinEquiv.symm k
  if ij.1 = ij.2 then binaryFractionZero w else A ij.1 ij.2

def binaryOffEnergy {m w : ℕ} (A : Matrix (Fin m) (Fin m) (BinaryFraction w)) :
    BinaryWork (Option (BinaryFraction w)) :=
  let run := binaryReplay (dotProductTrace w (offCoordinate A) (offCoordinate A)
    (m * m) (finiteCoordinateTape (m * m))) []
  ⟨run.value.bind (readBinaryScalar · 0), run.gates⟩

theorem binaryOffEnergy_spec {m w : ℕ} (A : Matrix (Fin m) (Fin m) (BinaryFraction w))
    (A₀ : Matrix (Fin m) (Fin m) ℚ) (hv : ∀ i j, (A i j).Valid)
    (he : ∀ i j, (A i j).interpret = A₀ i j)
    {D : ℤ} (hD : 0 < D) {p b : ℕ} (hcap : D ≤ (2 : ℤ) ^ p)
    (hclear : ∀ i j, ClearsDenominator D (A₀ i j)) (hmag : ∀ i j, |A₀ i j| ≤ (2 : ℚ) ^ b)
    (hw : matrixEntryRegisterWidth (m * m) p p b b ≤ w) :
    ∃ out, (binaryOffEnergy A).value = some out ∧ out.Valid ∧ out.interpret = rationalOffEnergy A₀ ∧
      (binaryOffEnergy A).gates ≤ (4 * (m * m) + 1) * registerInstructionGateBound w := by
  have hn : 0 < w := by unfold matrixEntryRegisterWidth at hw; omega
  obtain ⟨hz, hzv⟩ := binaryFractionZero_spec hn
  let f (k : Fin (m * m)) :=
    let ij := finProdFinEquiv.symm k
    if ij.1 = ij.2 then (0 : ℚ) else A₀ ij.1 ij.2
  have hf (k : Fin (m * m)) : (offCoordinate A k).Valid ∧ (offCoordinate A k).interpret = f k := by
    unfold offCoordinate f
    dsimp only
    split
    · exact ⟨hzv, hz⟩
    · exact ⟨hv _ _, he _ _⟩
  have hc (k : Fin (m * m)) : ClearsDenominator D (offCoordinate A k).interpret := by
    rw [(hf k).2]
    unfold f
    dsimp only
    split
    · exact ClearsDenominator.zero D
    · exact hclear _ _
  have hm (k : Fin (m * m)) : |(offCoordinate A k).interpret| ≤ (2 : ℚ) ^ b := by
    rw [(hf k).2]
    unfold f
    dsimp only
    split
    · simp only [abs_zero]
      positivity
    · exact hmag _ _
  obtain ⟨out, rest, hval, hpos, hsum, hg⟩ := binaryReplay_dotProduct w (offCoordinate A) (offCoordinate A)
    (fun k => (hf k).1) (fun k => (hf k).1) (m * m) (finiteCoordinateTape (m * m))
    hD hD hcap hcap hc hc hm hm hw
  refine ⟨out, ?_, hpos, hsum.trans ?_, hg⟩
  · simp only [binaryOffEnergy, hval, Option.bind_some, readBinaryScalar]
    rfl
  · rw [rationalSampleSum_coordinateTape]
    have h (k : Fin (m * m)) :
        (offCoordinate A k).interpret * (offCoordinate A k).interpret = f k ^ 2 := by
      rw [(hf k).2, pow_two]
    simp only [h]
    rw [← finProdFinEquiv.sum_comp (fun k : Fin (m * m) => f k ^ 2), Fintype.sum_prod_type]
    unfold rationalOffEnergy
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [f, Equiv.symm_apply_apply]
    split <;> simp

def binaryJacobiStop {m w : ℕ} (A : Matrix (Fin m) (Fin m) (BinaryFraction w))
    (τ : BinaryFraction w) : BinaryWork (Option Bool) :=
  let E := binaryOffEnergy A
  let T := RationalOp.mul.execute τ τ
  match E.value, T.value with
  | some e, some t =>
    let c := binaryFractionLt t e
    ⟨some (!c.value), E.gates + T.gates + c.gates + 1⟩
  | _, _ => ⟨none, E.gates + T.gates⟩

def binaryJacobiStopGateBound (m w : ℕ) : ℕ :=
  (4 * (m * m) + 1) * registerInstructionGateBound w + registerOperationGateBound w +
    binaryComparisonGateBound w + 1

theorem binaryJacobiStop_spec {m w : ℕ} (A : Matrix (Fin m) (Fin m) (BinaryFraction w))
    (A₀ : Matrix (Fin m) (Fin m) ℚ) (hv : ∀ i j, (A i j).Valid)
    (he : ∀ i j, (A i j).interpret = A₀ i j)
    {D : ℤ} (hD : 0 < D) {p b : ℕ} (hcap : D ≤ (2 : ℤ) ^ p)
    (hclear : ∀ i j, ClearsDenominator D (A₀ i j)) (hmag : ∀ i j, |A₀ i j| ≤ (2 : ℚ) ^ b)
    (hw : matrixEntryRegisterWidth (m * m) p p b b ≤ w)
    (τ : BinaryFraction w) (hτ : τ.Valid) (ht : RationalWordFits w (τ.interpret ^ 2)) :
    (binaryJacobiStop A τ).value = some (decide (rationalOffEnergy A₀ ≤ τ.interpret ^ 2)) ∧
      (binaryJacobiStop A τ).gates ≤ binaryJacobiStopGateBound m w := by
  obtain ⟨e, heval, hevalid, hevalue, hecost⟩ := binaryOffEnergy_spec A A₀ hv he hD hcap hclear hmag hw
  obtain ⟨t, htval, htvalid, htvalue, htcost⟩ := RationalOp.mul.execute_spec τ τ hτ hτ
    (by simpa only [RationalOp.eval, pow_two] using ht)
  change t.interpret = τ.interpret * τ.interpret at htvalue
  rw [← pow_two] at htvalue
  obtain ⟨hc, hcost⟩ := binaryFractionLt_spec t e htvalid hevalid
  rw [htvalue, hevalue] at hc
  have hres : (!(binaryFractionLt t e).value) = decide (rationalOffEnergy A₀ ≤ τ.interpret ^ 2) := by
    apply Bool.eq_iff_iff.mpr
    rw [Bool.not_eq_true', ← Bool.not_eq_true, hc, not_lt, decide_eq_true_iff]
  refine ⟨?_, ?_⟩
  · simp only [binaryJacobiStop, heval, htval, hres]
  · simp only [binaryJacobiStop, heval, htval, hcost, binaryJacobiStopGateBound, binaryComparisonGateBound]
    omega

end LeanPapers.LowRankCuts
