import LeanPapers.LowRankCuts.SerialJacobiMatrixProducts
import LeanPapers.LowRankCuts.BinaryJacobiRun

/-! Serial register storage for the matrix contractions throughout the
normal, fixed-width binary Jacobi run. -/

namespace LeanPapers.LowRankCuts

open scoped Matrix

def serialJacobiRegisterRun {m w : ℕ} (A : BinaryMatrix m m w) (τ : BinaryFraction w) (depth : ℕ) :
    ℕ → SerialKernelWork (Option (BinaryMatrix m m w × BinaryMatrix m m w))
  | 0 => ⟨⟨some (A,binaryIdentity m w),0⟩,0,0,0⟩
  | rounds+1 =>
    let prev := serialJacobiRegisterRun A τ depth rounds
    match prev.arithmetic.value with
    | none => prev
    | some (B,U) =>
      let next := serialJacobiMatrixProducts B U τ depth
      ⟨⟨next.arithmetic.value,prev.arithmetic.gates+next.arithmetic.gates⟩,
        prev.readBits+next.readBits,prev.writtenBits+next.writtenBits,
        max prev.peakRegisterBits next.peakRegisterBits⟩

theorem serialJacobiRegisterRun_spec {m w : ℕ} (A : BinaryMatrix m m w)
    (τ : BinaryFraction w) (depth rounds : ℕ) :
    let out := serialJacobiRegisterRun A τ depth rounds
    out.arithmetic = binaryJacobiRun A τ depth rounds ∧
      out.readBits ≤ rounds*(3*(m*m*serialMatrixEntryReads m w)) ∧
      out.writtenBits ≤ rounds*(3*(m*m*serialMatrixEntryPayload m w)) ∧
      out.peakRegisterBits ≤ serialMatrixEntryPayload m w := by
  induction rounds with
  | zero => simp [serialJacobiRegisterRun,binaryJacobiRun]
  | succ rounds ih =>
    obtain ⟨ha,hr,hw,hp⟩ := ih
    cases h : (binaryJacobiRun A τ depth rounds).value with
    | none =>
      have he : binaryJacobiRun A τ depth rounds =
          ⟨none,(binaryJacobiRun A τ depth rounds).gates⟩ := by
        calc
          _ = BinaryWork.mk (binaryJacobiRun A τ depth rounds).value
            (binaryJacobiRun A τ depth rounds).gates := rfl
          _ = _ := by rw [h]
      simp only [serialJacobiRegisterRun,ha,h,binaryJacobiRun]
      exact ⟨he,hr.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),
        hw.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),hp⟩
    | some bu =>
      obtain ⟨B,U⟩ := bu
      obtain ⟨ha',hr',hw',hp'⟩ := serialJacobiMatrixProducts_spec B U τ depth
      simp only [serialJacobiRegisterRun,ha,h,binaryJacobiRun]
      refine ⟨?_,?_,?_,max_le hp hp'⟩
      · rw [ha']
      · rw [Nat.succ_mul]
        exact Nat.add_le_add hr hr'
      · rw [Nat.succ_mul]
        exact Nat.add_le_add hw hw'

/-- The usual Jacobi input conditions give the same rational matrix outputs.
The bounds additionally charge serial access to the contraction registers
across every round and bound their peak occupied payload. -/
theorem serialJacobiRegisterRun_onInput_spec {m p b l w : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) ℚ) (τ₀ : ℚ) (depth rounds : ℕ)
    {E : ℤ} (hE : 0 < E) (hcap : E ≤ (2 : ℤ)^p)
    (hclear : ∀ i j, ClearsDenominator E (A₀ i j)) (hmag : ∀ i j, |A₀ i j| ≤ (2 : ℚ)^b)
    (hτ : RationalWordFits l τ₀) (hW : binaryJacobiRunWidth m p b l depth rounds ≤ w)
    (A : BinaryMatrix m m w) (hA : A.Represents A₀) :
    let τ := BinaryFraction.encodeRat w τ₀
    let out := serialJacobiRegisterRun A τ depth rounds
    let reference := rationalJacobiEager A₀ τ₀ depth rounds
    ∃ B U, out.arithmetic.value = some (B,U) ∧ B.Represents reference.1 ∧ U.Represents reference.2 ∧
      out.arithmetic.gates ≤ rounds*binaryJacobiUpdateGateBound m w depth ∧
      out.readBits ≤ rounds*(3*(m*m*serialMatrixEntryReads m w)) ∧
      out.writtenBits ≤ rounds*(3*(m*m*serialMatrixEntryPayload m w)) ∧
      out.peakRegisterBits ≤ serialMatrixEntryPayload m w := by
  obtain ⟨B,U,hv,hB,hU,hGate⟩ := binaryJacobiRun_onInput_spec A₀ τ₀ depth rounds hE hcap hclear hmag hτ hW A hA
  obtain ⟨he,hr,hw,hp⟩ := serialJacobiRegisterRun_spec A (BinaryFraction.encodeRat w τ₀) depth rounds
  refine ⟨B,U,?_,hB,hU,?_,hr,hw,hp⟩
  · simpa only [he] using hv
  · simpa only [he] using hGate

end LeanPapers.LowRankCuts
