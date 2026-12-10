import LeanPapers.LowRankCuts.SerialJacobiProfiledUpdate
import LeanPapers.LowRankCuts.BinaryJacobiRun

/-! The complete eager Jacobi iteration with measured matrix traffic
during pivot control and register traffic in its contraction traces. -/

namespace LeanPapers.LowRankCuts

def serialJacobiProfiledRun {m w : ℕ} (A : BinaryMatrix m m w) (τ : BinaryFraction w) (depth : ℕ) :
    ℕ → SerialJacobiProfileWork m w
  | 0 => ⟨⟨some (A,binaryIdentity m w),0⟩,0,0,0,0,0,0⟩
  | k+1 =>
    let prev := serialJacobiProfiledRun A τ depth k
    match prev.arithmetic.value with
    | none => prev
    | some (B,U) =>
      let next := serialJacobiProfiledUpdate B U τ depth
      ⟨⟨next.arithmetic.value,prev.arithmetic.gates+next.arithmetic.gates⟩,
        prev.matrixReadBits+next.matrixReadBits,prev.matrixWrittenBits+next.matrixWrittenBits,
        max prev.peakMatrixPayload next.peakMatrixPayload,
        prev.registerReadBits+next.registerReadBits,prev.registerWrittenBits+next.registerWrittenBits,
        max prev.peakRegisterPayload next.peakRegisterPayload⟩

private theorem accumulate_bound {u v k B : ℕ} (hu : u ≤ k*B) (hv : v ≤ B) : u+v ≤ (k+1)*B := by
  rw [Nat.succ_mul]
  exact Nat.add_le_add hu hv

theorem serialJacobiProfiledRun_spec {m w : ℕ} (A : BinaryMatrix m m w)
    (τ : BinaryFraction w) (depth rounds : ℕ) :
    let out := serialJacobiProfiledRun A τ depth rounds
    let M := jacobiControlMatrixPayload m w
    out.arithmetic = binaryJacobiRun A τ depth rounds ∧
      out.matrixReadBits ≤ rounds*(4*M) ∧ out.matrixWrittenBits ≤ rounds*M ∧
      out.peakMatrixPayload ≤ M ∧
      out.registerReadBits ≤ rounds*jacobiCombinedRegisterReads m w ∧
      out.registerWrittenBits ≤ rounds*jacobiCombinedRegisterWrites m w ∧
      out.peakRegisterPayload ≤ jacobiCombinedPeakRegister m w := by
  induction rounds with
  | zero => simp [serialJacobiProfiledRun,binaryJacobiRun]
  | succ k ih =>
    obtain ⟨hWork,hMR,hMW,hMP,hRR,hRW,hRP⟩ := ih
    cases h : (binaryJacobiRun A τ depth k).value with
    | none =>
      have he : binaryJacobiRun A τ depth k = ⟨none,(binaryJacobiRun A τ depth k).gates⟩ := by
        calc
          _ = BinaryWork.mk (binaryJacobiRun A τ depth k).value (binaryJacobiRun A τ depth k).gates := rfl
          _ = _ := by rw [h]
      simp only [serialJacobiProfiledRun,hWork,h,binaryJacobiRun]
      exact ⟨he,hMR.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),
        hMW.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),hMP,
        hRR.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),
        hRW.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),hRP⟩
    | some matrices =>
      obtain ⟨B,U⟩ := matrices
      obtain ⟨hNext,hMR',hMW',hMP',hRR',hRW',hRP'⟩ := serialJacobiProfiledUpdate_spec B U τ depth
      simp only [serialJacobiProfiledRun,hWork,h,binaryJacobiRun]
      refine ⟨?_,accumulate_bound hMR hMR',accumulate_bound hMW hMW',max_le hMP hMP',
        accumulate_bound hRR hRR',accumulate_bound hRW hRW',max_le hRP hRP'⟩
      rw [hNext]

/-- The original well-formed input conditions still give the same rational
Jacobi outputs and arithmetic gate bound, together with the separate
matrix and register tape traffic of the instrumented run. -/
theorem serialJacobiProfiledRun_onInput_spec {m p b l w : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) ℚ) (τ₀ : ℚ) (depth rounds : ℕ)
    {E : ℤ} (hE : 0 < E) (hcap : E ≤ (2 : ℤ)^p)
    (hclear : ∀ i j, ClearsDenominator E (A₀ i j)) (hmag : ∀ i j, |A₀ i j| ≤ (2 : ℚ)^b)
    (hτ : RationalWordFits l τ₀) (hW : binaryJacobiRunWidth m p b l depth rounds ≤ w)
    (A : BinaryMatrix m m w) (hA : A.Represents A₀) :
    let τ := BinaryFraction.encodeRat w τ₀
    let out := serialJacobiProfiledRun A τ depth rounds
    let reference := rationalJacobiEager A₀ τ₀ depth rounds
    let M := jacobiControlMatrixPayload m w
    ∃ B U, out.arithmetic.value = some (B,U) ∧ B.Represents reference.1 ∧ U.Represents reference.2 ∧
      out.arithmetic.gates ≤ rounds*binaryJacobiUpdateGateBound m w depth ∧
      out.matrixReadBits ≤ rounds*(4*M) ∧ out.matrixWrittenBits ≤ rounds*M ∧ out.peakMatrixPayload ≤ M ∧
      out.registerReadBits ≤ rounds*jacobiCombinedRegisterReads m w ∧
      out.registerWrittenBits ≤ rounds*jacobiCombinedRegisterWrites m w ∧
      out.peakRegisterPayload ≤ jacobiCombinedPeakRegister m w := by
  obtain ⟨B,U,hv,hB,hU,hGate⟩ := binaryJacobiRun_onInput_spec A₀ τ₀ depth rounds hE hcap hclear hmag hτ hW A hA
  obtain ⟨he,hMR,hMW,hMP,hRR,hRW,hRP⟩ := serialJacobiProfiledRun_spec A (BinaryFraction.encodeRat w τ₀) depth rounds
  exact ⟨B,U,by simpa only [he] using hv,hB,hU,by simpa only [he] using hGate,hMR,hMW,hMP,hRR,hRW,hRP⟩

end LeanPapers.LowRankCuts
