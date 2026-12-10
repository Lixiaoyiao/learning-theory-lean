import LeanPapers.LowRankCuts.SerialPackedPrefix
import LeanPapers.LowRankCuts.SerialPackedJacobiRetention
import LeanPapers.LowRankCuts.BinarySpectralScanCosts

/-! Charge packed feature traffic and packed diagonalization to an actual sampled prefix step. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators

def packedCovarianceDraw {n j d w : ℕ} (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → BinaryWork (BinaryFraction w)) (archive : PackedPrefixArchive w j d)
    (i k : Fin (2*d)) (z : CutSample n (j+1)) : BinaryWork (BinaryFraction w) :=
  let view := cutView order (j+1) hj
  let x := z.2.1
  let y := z.2.2
  let a := g (view (x,z.1))
  let b := g (view (y,z.1))
  let f := archive.evaluate (fun l => x l.castSucc)
  let h := archive.evaluate (fun l => y l.castSucc)
  let x₁ := packedExpansionRead f.arithmetic.value x i
  let y₁ := packedExpansionRead h.arithmetic.value y i
  let x₂ := packedExpansionRead f.arithmetic.value x k
  let y₂ := packedExpansionRead h.arithmetic.value y k
  let out := binarySuffixProduct a.value b.value x₁.value y₁.value x₂.value y₂.value
  let scans := f.readBits+h.readBits+x₁.scanned+y₁.scanned+x₂.scanned+y₂.scanned
  ⟨out.value,a.gates+b.gates+f.arithmetic.gates+h.arithmetic.gates+4+out.gates+
    (scans+f.writtenBits+h.writtenBits)⟩

def packedCovarianceExtraSteps (j K w : ℕ) : ℕ :=
  2*(j*packedPrefixLevelReads K w+(matrixTapePayload 1 1 w+j*packedPrefixLevelWrites K w)) +
    4*matrixTapePayload 1 K w

private theorem packedCovarianceDraw_extra {n j d K P w : ℕ} (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → BinaryWork (BinaryFraction w)) {archive : BinaryPrefixArchive w j d}
    {chain : PrefixChain j d} (ha : archive.Encodes chain) (hb : PrefixMapBounds K P chain) (hK : 0 < K)
    (i k : Fin (2*d)) (z : CutSample n (j+1)) :
    BinaryWork.Extra (packedCovarianceDraw order hj g (PackedPrefixArchive.pack archive) i k z)
      (binaryCovarianceDrawOn order hj g archive i k z) (packedCovarianceExtraSteps j K w) := by
  let x := z.2.1
  let y := z.2.2
  let v := archive.evaluate (fun l => x l.castSucc)
  let u := archive.evaluate (fun l => y l.castSucc)
  let f := (PackedPrefixArchive.pack archive).evaluate (fun l => x l.castSucc)
  let h := (PackedPrefixArchive.pack archive).evaluate (fun l => y l.castSucc)
  obtain ⟨hF,hFg,hFr,hFw,_⟩ := PackedPrefixArchive.evaluate_spec ha hb hK (fun l => x l.castSucc)
  obtain ⟨hH,hHg,hHr,hHw,_⟩ := PackedPrefixArchive.evaluate_spec ha hb hK (fun l => y l.castSucc)
  have hx (a : Fin (2*d)) : (packedExpansionRead f.arithmetic.value x a).value = binaryCandidateFrom v.value x a ∧
      (packedExpansionRead f.arithmetic.value x a).scanned ≤ matrixTapePayload 1 K w := by
    unfold f
    rw [hF]
    have h' := packedExpansionRead_spec v.value x a
    exact ⟨h'.1,h'.2.trans (by unfold matrixTapePayload; gcongr; exact hb.rank_le hK)⟩
  have hy (a : Fin (2*d)) : (packedExpansionRead h.arithmetic.value y a).value = binaryCandidateFrom u.value y a ∧
      (packedExpansionRead h.arithmetic.value y a).scanned ≤ matrixTapePayload 1 K w := by
    unfold h
    rw [hH]
    have h' := packedExpansionRead_spec u.value y a
    exact ⟨h'.1,h'.2.trans (by unfold matrixTapePayload; gcongr; exact hb.rank_le hK)⟩
  have hfg : f.arithmetic.gates = v.gates := hFg
  have hhg : h.arithmetic.gates = u.gates := hHg
  have scan : f.readBits+h.readBits+(packedExpansionRead f.arithmetic.value x i).scanned+
      (packedExpansionRead h.arithmetic.value y i).scanned+(packedExpansionRead f.arithmetic.value x k).scanned+
      (packedExpansionRead h.arithmetic.value y k).scanned+f.writtenBits+h.writtenBits ≤ packedCovarianceExtraSteps j K w := by
    have h₁ := (hx i).2
    have h₂ := (hy i).2
    have h₃ := (hx k).2
    have h₄ := (hy k).2
    change f.readBits ≤ _ at hFr
    change h.readBits ≤ _ at hHr
    change f.writtenBits ≤ _ at hFw
    change h.writtenBits ≤ _ at hHw
    unfold packedCovarianceExtraSteps
    omega
  let a := g (cutView order (j+1) hj (x,z.1))
  let b := g (cutView order (j+1) hj (y,z.1))
  let suffix := binarySuffixProduct a.value b.value (binaryCandidateFrom v.value x i)
    (binaryCandidateFrom u.value y i) (binaryCandidateFrom v.value x k) (binaryCandidateFrom u.value y k)
  have hEq : binarySuffixProduct a.value b.value (packedExpansionRead f.arithmetic.value x i).value
    (packedExpansionRead h.arithmetic.value y i).value (packedExpansionRead f.arithmetic.value x k).value
    (packedExpansionRead h.arithmetic.value y k).value = suffix := by rw [(hx i).1,(hy i).1,(hx k).1,(hy k).1]
  constructor
  · have hv := congrArg (fun z : BinaryWork (BinaryFraction w) => z.value) hEq
    exact hv
  · simp only [packedCovarianceDraw,binaryCovarianceDrawOn]
    change a.gates+b.gates+f.arithmetic.gates+h.arithmetic.gates+4+_+_ ≤ _
    rw [hEq,hfg,hhg]
    apply Nat.add_le_add_left
    simpa only [Nat.add_assoc] using scan

private theorem packedCharge_vectorGet {a : ℕ} {T : Type*} (f : Fin a → T) (i : Fin a) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

def packedStageCovariance {n j d w m b : ℕ} (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → BinaryWork (BinaryFraction w)) (archive : BinaryPrefixArchive w j d)
    (pool : CutPool n (j+1) m b) : BinaryWork (BinaryMatrix (2*d) (2*d) w) :=
  let packed := PackedPrefixArchive.pack archive
  let table := Vector.ofFn fun i => Vector.ofFn fun k =>
    binaryMedianOfSampledWork w (packedCovarianceDraw order hj g packed i k) m b pool
  let entry (i k : Fin (2*d)) := (table.get i).get k
  ⟨fun i k => (entry i k).value,2*packed.payloadBits+∑ i,∑ k, (entry i k).gates⟩

theorem packedStageCovariance_extra {n j d w m b K P : ℕ} (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → BinaryWork (BinaryFraction w)) {archive : BinaryPrefixArchive w j d}
    {chain : PrefixChain j d} (ha : archive.Encodes chain) (hb : PrefixMapBounds K P chain) (hK : 0 < K)
    (pool : CutPool n (j+1) m b) :
    BinaryWork.Extra (packedStageCovariance order hj g archive pool) (binaryStageCovarianceOn order hj g archive pool)
      (2*(j*matrixTapePayload (2*K) K w)+(2*K)^2*(b*(m*packedCovarianceExtraSteps j K w))) := by
  let base := binaryCovarianceDrawOn order hj g archive
  let charged := packedCovarianceDraw order hj g (PackedPrefixArchive.pack archive)
  let extra := b*(m*packedCovarianceExtraSteps j K w)
  let bc (i k : Fin (2*d)) := binaryMedianOfSampledWork w (base i k) m b pool
  let cc (i k : Fin (2*d)) := binaryMedianOfSampledWork w (charged i k) m b pool
  have h (i k : Fin (2*d)) : BinaryWork.Extra (cc i k) (bc i k) extra :=
    binaryMedianOfSampledWork_extra w m b _ (charged i k) (base i k) pool
      (packedCovarianceDraw_extra order hj g ha hb hK i k)
  have hSum : (∑ i,∑ k, (cc i k).gates) ≤ (∑ i,∑ k, (bc i k).gates)+(2*d)^2*extra := calc
    _ ≤ ∑ i,∑ k, ((bc i k).gates+extra) := Finset.sum_le_sum fun i _ => Finset.sum_le_sum (fun k _ => (h i k).cost)
    _ = _ := by simp [Finset.sum_add_distrib,pow_two,Nat.mul_assoc]
  have hwidth := hb.rank_le hK
  constructor
  · simp only [packedStageCovariance,binaryStageCovarianceOn,packedCharge_vectorGet]
    exact funext fun i => funext fun k => (h i k).value
  · simp only [packedStageCovariance,binaryStageCovarianceOn,packedCharge_vectorGet]
    change 2*(PackedPrefixArchive.pack archive).payloadBits+(∑ i,∑ k, (cc i k).gates) ≤ _
    have he := Nat.add_le_add (Nat.mul_le_mul_left 2 (PackedPrefixArchive.pack_payloadBits_le ha hb hK)) hSum
    have hm : (2*d)^2*extra ≤ (2*K)^2*extra := by gcongr
    exact he.trans (by change _ ≤ (∑ i,∑ k, (bc i k).gates) + (2*(j*matrixTapePayload (2*K) K w)+(2*K)^2*extra); omega)

def packedSpectralPrefixStepOn {n j d w m b : ℕ} (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → BinaryWork (BinaryFraction w)) (archive : BinaryPrefixArchive w j d)
    (pool : CutPool n (j+1) m b) (K : ℕ) : BinaryWork (Option (BinaryMatrix (2*d) (min (2*d) K) w)) :=
  let cov := packedStageCovariance order hj g archive pool
  let rot := packedRetainedColumnsOn cov.value K
  ⟨rot.arithmetic.value,cov.gates+rot.arithmetic.gates+rot.readBits+rot.writtenBits⟩

def packedRetainedExtraSteps (m w K : ℕ) : ℕ :=
  let rounds := m^2*dyadicCount (4/(jacobiSweepTolerance K)^2)
  rounds*packedJacobiRunReadStep m w+2*(m*m*matrixTapePayload m m w)+
    (4*matrixTapePayload m m w+rounds*packedJacobiRunWriteStep m w)

/-- One actual learner step includes packed prefix-feature scans and the
repeated packed Jacobi/column selection. Scalar estimator arithmetic is unchanged. -/
theorem packedSpectralPrefixStepOn_extra {n j d w m b K P : ℕ} (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → BinaryWork (BinaryFraction w)) {archive : BinaryPrefixArchive w j d}
    {chain : PrefixChain j d} (ha : archive.Encodes chain) (hb : PrefixMapBounds K P chain) (hK : 0 < K)
    (pool : CutPool n (j+1) m b) :
    BinaryWork.Extra (packedSpectralPrefixStepOn order hj g archive pool K)
      (binaryPrefixStepOn order hj g archive pool K)
      (2*(j*matrixTapePayload (2*K) K w)+(2*K)^2*(b*(m*packedCovarianceExtraSteps j K w))+
        packedRetainedExtraSteps (2*d) w K) := by
  let base := binaryStageCovarianceOn order hj g archive pool
  let rot := packedRetainedColumnsOn base.value K
  have hC := packedStageCovariance_extra order hj g ha hb hK pool
  obtain ⟨hV,hR,hW,_⟩ := packedRetainedColumnsOn_spec base.value K
  have hEq : rot.arithmetic = binaryRetainedColumnsOn base.value K := hV
  have hTotal : rot.readBits + rot.writtenBits ≤ packedRetainedExtraSteps (2*d) w K := Nat.add_le_add hR hW
  constructor
  · simp only [packedSpectralPrefixStepOn,binaryPrefixStepOn,hC.value]
    change rot.arithmetic.value = (binaryRetainedColumnsOn base.value K).value
    rw [hEq]
  · simp only [packedSpectralPrefixStepOn,binaryPrefixStepOn,hC.value]
    change (packedStageCovariance order hj g archive pool).gates + rot.arithmetic.gates +
      rot.readBits+rot.writtenBits ≤ _
    rw [hEq,add_assoc _ rot.readBits rot.writtenBits]
    exact (Nat.add_le_add (Nat.add_le_add_right hC.cost _) hTotal).trans_eq (by ring)

def packedPrefixExtraBudget (K w m b : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => packedPrefixExtraBudget K w m b j +
    (2*(j*matrixTapePayload (2*K) K w)+(2*K)^2*(b*(m*packedCovarianceExtraSteps j K w))+
      packedRetainedExtraSteps (2*retainedDimension K j) w K)

/-- Run the sampled spectral prefix loop with the packed covariance reads
and complete packed Jacobi step at every iteration. -/
def binarySampledPrefixWithPackedAccess {n K m b w : ℕ} (order : Equiv.Perm (Fin n))
    (g : Cube (Fin n) → BinaryWork (BinaryFraction w)) :
    (j : ℕ) → j ≤ n → PrefixTape n m b j → BinaryWork (Option (BinaryPrefixArchive w j (retainedDimension K j)))
  | 0, _, _ => ⟨some .start,0⟩
  | j+1,hj,z =>
    let prev := binarySampledPrefixWithPackedAccess order g j (by omega) z.1
    match prev.value with
    | none => ⟨none,prev.gates⟩
    | some a =>
      let next := packedSpectralPrefixStepOn order hj g a z.2 K
      ⟨next.value.map (a.extend ·),prev.gates+next.gates⟩

theorem binarySampledPrefixWithPackedAccess_extra {n K m b w G : ℕ} (order : Equiv.Perm (Fin n))
    (g : Cube (Fin n) → BinaryWork (BinaryFraction w)) (g₀ : Cube (Fin n) → ℚ)
    (hG : ∀ x, (g x).value.Valid ∧ (g x).value.interpret = g₀ x) (hg : ∀ x, |g₀ x| ≤ 1)
    (hK : 0 < K) (hm : 0 < m) (hGates : ∀ x, (g x).gates ≤ G)
    {E : ℤ} (hE : 0 < E) {u : ℕ} (hCap : E ≤ (2 : ℤ)^u) (hClear : ∀ x, ClearsDenominator E (g₀ x))
    (hw : binaryPrefixSweepWidth n K u m ≤ w)
    (j : ℕ) (hj : j ≤ n) (z : PrefixTape n m b j) :
    BinaryWork.Extra (binarySampledPrefixWithPackedAccess (K := K) order g j hj z)
      (binarySampledPrefix (K := K) order g j hj z) (packedPrefixExtraBudget K w m b j) := by
  induction j with
  | zero => exact ⟨rfl,Nat.le_refl _⟩
  | succ j ih =>
    have hj₀ : j ≤ n := by omega
    have hj₁ : j < n := by omega
    have hprev := ih hj₀ z.1
    obtain ⟨a,hSome,hEnc,_⟩ := binarySampledPrefix_polynomial order g g₀ hG hg hK hm
      hGates hE hCap hClear hw j hj₀ z.1
    have hA : (binarySampledPrefixWithPackedAccess (K := K) order g j hj₀ z.1).value = some a :=
      hprev.value.trans hSome
    have hBound := sampleRationalPrefix_mapBounds hK order g₀ j hj₀ z.1
    have hStep := packedSpectralPrefixStepOn_extra order hj₁ g hEnc hBound hK z.2
    constructor
    · simp only [binarySampledPrefixWithPackedAccess,binarySampledPrefix,hA,hSome,hStep.value]
    · simp only [binarySampledPrefixWithPackedAccess,binarySampledPrefix,hA,hSome,packedPrefixExtraBudget]
      exact add_cost_le hprev.cost hStep.cost

def packedRetainedExtraPolynomial (m w K : ℕ) : ℕ :=
  jacobiRoundsBound m K*packedJacobiRunReadStep m w+2*(m*m*matrixTapePayload m m w)+
    (4*matrixTapePayload m m w+jacobiRoundsBound m K*packedJacobiRunWriteStep m w)

private theorem packedRetainedExtraSteps_le {d m w K : ℕ} (hd : d ≤ m) :
    packedRetainedExtraSteps d w K ≤ packedRetainedExtraPolynomial m w K := by
  have hRounds : d^2*dyadicCount (4/(jacobiSweepTolerance K)^2) ≤ jacobiRoundsBound m K := by
    exact (jacobiRounds_polynomial d K).trans (by unfold jacobiRoundsBound; gcongr)
  have hRead : packedJacobiRunReadStep d w ≤ packedJacobiRunReadStep m w := by
    unfold packedJacobiRunReadStep packedJacobiUpdateReadBound packedMatrixEntryReadBound
      serialMatrixEntryReads serialMatrixEntryPayload matrixTapePayload
    gcongr
  have hWrite : packedJacobiRunWriteStep d w ≤ packedJacobiRunWriteStep m w := by
    unfold packedJacobiRunWriteStep packedJacobiUpdateWriteBound serialMatrixEntryPayload matrixTapePayload
    gcongr
  have hM : matrixTapePayload d d w ≤ matrixTapePayload m m w := by unfold matrixTapePayload; gcongr
  have hQ := Nat.mul_le_mul hd hd
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul hRounds hRead) (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hQ hM)))
    (Nat.add_le_add (Nat.mul_le_mul_left 4 hM) (Nat.mul_le_mul hRounds hWrite))

def packedPrefixExtraLevelPolynomial (n K w m b : ℕ) : ℕ :=
  2*(n*matrixTapePayload (2*K) K w)+(2*K)^2*(b*(m*packedCovarianceExtraSteps n K w))+
    packedRetainedExtraPolynomial (2*K) w K

theorem packedPrefixExtraBudget_polynomial {n j K w m b : ℕ} (hj : j ≤ n) (hK : 0 < K) :
    packedPrefixExtraBudget K w m b j ≤ j*packedPrefixExtraLevelPolynomial n K w m b := by
  induction j with
  | zero => simp [packedPrefixExtraBudget]
  | succ j ih =>
    have hPrev := ih (Nat.le_of_succ_le hj)
    have hRank := retainedDimension_bound hK j
    have hRet := packedRetainedExtraSteps_le (w := w) (K := K) (Nat.mul_le_mul_left 2 hRank)
    have hLevel : 2*(j*matrixTapePayload (2*K) K w)+(2*K)^2*(b*(m*packedCovarianceExtraSteps j K w))+
        packedRetainedExtraSteps (2*retainedDimension K j) w K ≤ packedPrefixExtraLevelPolynomial n K w m b := by
      unfold packedPrefixExtraLevelPolynomial packedCovarianceExtraSteps
      gcongr <;> omega
    simpa only [packedPrefixExtraBudget,Nat.succ_mul j] using Nat.add_le_add hPrev hLevel

end LeanPapers.LowRankCuts
