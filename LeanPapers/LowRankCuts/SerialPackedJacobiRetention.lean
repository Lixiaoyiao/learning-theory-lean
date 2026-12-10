import LeanPapers.LowRankCuts.SerialPackedJacobiUpdate
import LeanPapers.LowRankCuts.BinaryRetention

/-! Packed outer matrices between Jacobi rounds, with counted staged reads
at the boundary of the existing Jacobi control and column-order kernels. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators

private def stageJacobiMatrix {m w : ℕ} (A : PackedBinaryMatrix m m w) :
    SerialAccess (BinaryMatrix m m w) :=
  let rows := Vector.ofFn (fun i => Vector.ofFn (fun j => readPackedBinaryMatrix A i j))
  let entries i j := (rows.get i).get j
  ⟨fun i j => (entries i j).value,∑ i,∑ j, (entries i j).scanned⟩

private theorem stageJacobiMatrix_spec {m w : ℕ} (A : BinaryMatrix m m w) :
    let out := stageJacobiMatrix (packBinaryMatrix A)
    out.value = A ∧ out.scanned ≤ m*m*matrixTapePayload m m w := by
  have hGet {X : Type} (f : Fin m → X) (i : Fin m) : (Vector.ofFn f).get i = f i :=
    Vector.getElem_ofFn i.isLt
  simp only [stageJacobiMatrix,hGet]
  refine ⟨?_,?_⟩
  · funext i j
    exact (readPackedBinaryMatrix_spec A i j).1
  · calc
      _ ≤ ∑ _i : Fin m,∑ _j : Fin m, matrixTapePayload m m w :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => (readPackedBinaryMatrix_spec A i j).2))
      _ = _ := by simp [mul_assoc]

def packedJacobiRunReadStep (m w : ℕ) : ℕ :=
  2*(m*m*matrixTapePayload m m w)+packedJacobiUpdateReadBound m w

def packedJacobiRunWriteStep (m w : ℕ) : ℕ :=
  2*matrixTapePayload m m w+packedJacobiUpdateWriteBound m w

def packedJacobiRunPeak (m w : ℕ) : ℕ :=
  4*matrixTapePayload m m w+packedJacobiUpdatePeakBound m w

/-- Each iterate retains packed matrices. Their scalar values are
materialized for the next control call, with one scan per entry. The
two staged matrices are included in the payload bound. -/
def packedJacobiProfiledRun {m w : ℕ} (A : BinaryMatrix m m w) (τ : BinaryFraction w) (depth : ℕ) :
    ℕ → SerialKernelWork (Option (PackedBinaryMatrix m m w × PackedBinaryMatrix m m w))
  | 0 =>
    let a := packBinaryMatrix A
    let u := packBinaryMatrix (binaryIdentity m w)
    ⟨⟨some (a,u),0⟩,0,a.bits.length+u.bits.length,a.bits.length+u.bits.length⟩
  | k+1 =>
    let prev := packedJacobiProfiledRun A τ depth k
    match prev.arithmetic.value with
    | none => prev
    | some (B,U) =>
      let b := stageJacobiMatrix B
      let u := stageJacobiMatrix U
      let out := packedJacobiProfiledUpdate b.value u.value τ depth
      let staging := matrixTapePayload m m w+matrixTapePayload m m w
      ⟨⟨out.arithmetic.value,prev.arithmetic.gates+out.arithmetic.gates⟩,
        prev.readBits+((b.scanned+u.scanned)+out.readBits),
        prev.writtenBits+(staging+out.writtenBits),
        max prev.peakRegisterBits (B.bits.length+U.bits.length+staging+out.peakRegisterBits)⟩

private theorem accumulated_bits {p u v k B : ℕ} (hu : u ≤ p+k*B) (hv : v ≤ B) :
    u+v ≤ p+(k+1)*B := by
  rw [Nat.succ_mul,← add_assoc]
  exact Nat.add_le_add hu hv

theorem packedJacobiProfiledRun_spec {m w : ℕ} (A : BinaryMatrix m m w)
    (τ : BinaryFraction w) (depth rounds : ℕ) :
    let out := packedJacobiProfiledRun A τ depth rounds
    let original := binaryJacobiRun A τ depth rounds
    out.arithmetic.value = original.value.map (fun (B,U) => (packBinaryMatrix B,packBinaryMatrix U)) ∧
      out.arithmetic.gates = original.gates ∧
      out.readBits ≤ rounds*packedJacobiRunReadStep m w ∧
      out.writtenBits ≤ 2*matrixTapePayload m m w+rounds*packedJacobiRunWriteStep m w ∧
      out.peakRegisterBits ≤ packedJacobiRunPeak m w := by
  induction rounds with
  | zero =>
    simp only [packedJacobiProfiledRun,binaryJacobiRun,Option.map_some,packBinaryMatrix_length,
      Nat.zero_mul,Nat.add_zero,le_refl,true_and]
    unfold packedJacobiRunPeak
    omega
  | succ k ih =>
    obtain ⟨hPrev,hPrevG,hPR,hPW,hPP⟩ := ih
    cases h : (binaryJacobiRun A τ depth k).value with
    | none =>
      have he : (packedJacobiProfiledRun A τ depth k).arithmetic.value = none := by
        rw [hPrev,h,Option.map_none]
      simp only [packedJacobiProfiledRun,he,binaryJacobiRun,h,Option.map_none,true_and]
      exact ⟨hPrevG,hPR.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),
        hPW.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _),hPP⟩
    | some pair =>
      obtain ⟨B,U⟩ := pair
      have he : (packedJacobiProfiledRun A τ depth k).arithmetic.value =
          some (packBinaryMatrix B,packBinaryMatrix U) := by rw [hPrev,h,Option.map_some]
      obtain ⟨hb,hbR⟩ := stageJacobiMatrix_spec B
      obtain ⟨hu,huR⟩ := stageJacobiMatrix_spec U
      obtain ⟨hn,hnG,hnR,hnW,hnP⟩ := packedJacobiProfiledUpdate_spec B U τ depth
      simp only [packedJacobiProfiledRun,he,binaryJacobiRun,h,hb,hu,packBinaryMatrix_length]
      refine ⟨hn,?_,?_,?_,?_⟩
      · rw [hPrevG,hnG]
      · have hR : ((stageJacobiMatrix (packBinaryMatrix B)).scanned+
            (stageJacobiMatrix (packBinaryMatrix U)).scanned)+
            (packedJacobiProfiledUpdate B U τ depth).readBits ≤ packedJacobiRunReadStep m w :=
          (Nat.add_le_add (Nat.add_le_add hbR huR) hnR).trans_eq (by unfold packedJacobiRunReadStep; ring)
        have h := accumulated_bits (p := 0) (by simpa only [Nat.zero_add] using hPR) hR
        simpa only [Nat.zero_add] using h
      · have hW : (matrixTapePayload m m w+matrixTapePayload m m w)+
            (packedJacobiProfiledUpdate B U τ depth).writtenBits ≤ packedJacobiRunWriteStep m w :=
          (Nat.add_le_add_left hnW _).trans_eq (by unfold packedJacobiRunWriteStep; ring)
        exact accumulated_bits hPW hW
      · refine max_le hPP ?_
        unfold packedJacobiRunPeak
        have hnP' := Nat.add_le_add_left hnP
          (matrixTapePayload m m w+matrixTapePayload m m w+(matrixTapePayload m m w+matrixTapePayload m m w))
        exact hnP'.trans_eq (by ring)

/-- Use the packed-payload run at the actual nontrivial branch of the
retained-column call. The final staging reads are counted; diagonal
ordering uses the existing exact binary comparison executor. -/
def packedRetainedColumnsOn {m w : ℕ} (A : BinaryMatrix m m w) (K : ℕ) :
    SerialKernelWork (Option (BinaryMatrix m (min m K) w)) :=
  let τ := jacobiSweepTolerance K
  let depth := dyadicCount (64*(m:ℚ)/τ)
  let rounds := m^2*dyadicCount (4/τ^2)
  if h : m ≤ K then
    ⟨⟨some (fun i j => binaryIdentity m w i (finCongr (min_eq_left h) j)),0⟩,0,0,0⟩
  else
    let run := packedJacobiProfiledRun A (BinaryFraction.encodeRat w τ) depth rounds
    match run.arithmetic.value with
    | none => ⟨⟨none,run.arithmetic.gates⟩,run.readBits,run.writtenBits,run.peakRegisterBits⟩
    | some (B,U) =>
      let b := stageJacobiMatrix B
      let u := stageJacobiMatrix U
      let sorted := binaryColumnOrder b.value
      let coeff i (j : Fin (min m K)) := (sorted.value[j.val]?).map (u.value i) |>.getD (binaryFractionZero w)
      ⟨⟨some coeff,run.arithmetic.gates+sorted.gates⟩,
        run.readBits+(b.scanned+u.scanned),run.writtenBits+2*matrixTapePayload m m w,
        max run.peakRegisterBits (B.bits.length+U.bits.length+2*matrixTapePayload m m w)⟩

theorem packedRetainedColumnsOn_spec {m w : ℕ} (A : BinaryMatrix m m w) (K : ℕ) :
    let τ := jacobiSweepTolerance K
    let rounds := m^2*dyadicCount (4/τ^2)
    let out := packedRetainedColumnsOn A K
    out.arithmetic = binaryRetainedColumnsOn A K ∧
      out.readBits ≤ rounds*packedJacobiRunReadStep m w+2*(m*m*matrixTapePayload m m w) ∧
      out.writtenBits ≤ 4*matrixTapePayload m m w+rounds*packedJacobiRunWriteStep m w ∧
      out.peakRegisterBits ≤ packedJacobiRunPeak m w := by
  let τ := jacobiSweepTolerance K
  let depth := dyadicCount (64*(m:ℚ)/τ)
  let rounds := m^2*dyadicCount (4/τ^2)
  let binaryτ := BinaryFraction.encodeRat w τ
  let M := matrixTapePayload m m w
  by_cases h : m ≤ K
  · simp [packedRetainedColumnsOn,binaryRetainedColumnsOn,h]
  · obtain ⟨hV,hG,hR,hW,hP⟩ := packedJacobiProfiledRun_spec A binaryτ depth rounds
    cases hOut : (binaryJacobiRun A binaryτ depth rounds).value with
    | none =>
      have hMap : (packedJacobiProfiledRun A binaryτ depth rounds).arithmetic.value = none := by
        rw [hV,hOut,Option.map_none]
      dsimp only [packedRetainedColumnsOn,binaryRetainedColumnsOn]
      simp only [dif_neg h]
      rw [show (packedJacobiProfiledRun A (BinaryFraction.encodeRat w τ) depth rounds).arithmetic.value = none from hMap,
        show (binaryJacobiRun A (BinaryFraction.encodeRat w τ) depth rounds).value = none from hOut]
      refine ⟨?_,hR.trans (Nat.le_add_right _ _),?_,hP⟩
      · rw [show (packedJacobiProfiledRun A (BinaryFraction.encodeRat w τ) depth rounds).arithmetic.gates = _ from hG]
      · exact hW.trans (Nat.add_le_add_right (Nat.mul_le_mul_right M (by decide : 2 ≤ 4)) _)
    | some pair =>
      obtain ⟨B,U⟩ := pair
      have hMap : (packedJacobiProfiledRun A binaryτ depth rounds).arithmetic.value =
          some (packBinaryMatrix B,packBinaryMatrix U) := by rw [hV,hOut,Option.map_some]
      obtain ⟨hb,hbR⟩ := stageJacobiMatrix_spec B
      obtain ⟨hu,huR⟩ := stageJacobiMatrix_spec U
      dsimp only [packedRetainedColumnsOn,binaryRetainedColumnsOn]
      simp only [dif_neg h]
      rw [show (packedJacobiProfiledRun A (BinaryFraction.encodeRat w τ) depth rounds).arithmetic.value = _ from hMap,
        show (binaryJacobiRun A (BinaryFraction.encodeRat w τ) depth rounds).value = _ from hOut]
      refine ⟨?_,?_,?_,max_le hP ?_⟩
      · simp only [hb,hu]
        rw [show (packedJacobiProfiledRun A (BinaryFraction.encodeRat w τ) depth rounds).arithmetic.gates = _ from hG]
      · exact Nat.add_le_add hR ((Nat.add_le_add hbR huR).trans_eq (by ring))
      · apply (Nat.add_le_add_right hW _).trans_eq
        ring
      · rw [packBinaryMatrix_length,packBinaryMatrix_length]
        unfold packedJacobiRunPeak
        omega

end LeanPapers.LowRankCuts
