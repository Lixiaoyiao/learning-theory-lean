import LeanPapers.LowRankCuts.PackedHalfspaceInterface
import LeanPapers.LowRankCuts.BinaryBoostScanCosts

/-! Halfspace training with the implemented sequential label scans charged. -/

namespace LeanPapers.LowRankCuts

def binaryPackedLabelRead {n : ℕ} (w rows : ℕ) (tape : List Bool) (x : Cube (Fin n)) :
    BinaryWork (BinaryFraction w) :=
  let r := packedLabelScan (List.ofFn x) rows tape
  ⟨BinaryFraction.encodeRat w (rationalBit r.label), r.steps⟩

def binarySpectralPredictWithPackedReads (n R : ℕ) (ε : ℚ) (order : Equiv.Perm (Fin (n+1)))
    (cfg : RationalBoostParameters) (M : ℕ)
    (draws : Samples (RationalBoostRound (Cube (Fin (n+1))) (RationalSweepSeed n R ε) cfg) M)
    (rows : ℕ) (packed : List Bool) :=
  let w := binarySpectralBoostWidth n R ε cfg M
  binaryBoostPredictWithReads cfg (binarySpectralWeakModel n R ε order) (BinaryFraction.encodeRat w cfg.step)
    (binaryPackedLabelRead w rows packed) M draws

theorem binarySpectralPredictWithPackedReads_extra (n R : ℕ) (ε : ℚ) (order : Equiv.Perm (Fin (n+1)))
    (cfg : RationalBoostParameters) (M : ℕ)
    (draws : Samples (RationalBoostRound (Cube (Fin (n+1))) (RationalSweepSeed n R ε) cfg) M)
    (rows : ℕ) (packed : List Bool) (S : ℕ)
    (h : ∀ x : Cube (Fin (n+1)), (packedLabelScan (List.ofFn x) rows packed).steps ≤ S) :
    BinaryWork.Extra (binarySpectralPredictWithPackedReads n R ε order cfg M draws rows packed)
      (binarySpectralPredictFromPackedLabels n R ε order cfg M draws rows packed)
      (M*(binaryBoostLabelReadBudget cfg (binarySpectralLabelReads n R ε)*S)) :=
  binaryBoostPredictWithReads_extra cfg (binarySpectralWeakModel n R ε order)
    (fun _ _ h seed => binarySpectralWeakModel_label_reads n R ε order h seed)
    (BinaryFraction.encodeRat _ cfg.step) (binaryPackedLabelRead _ rows packed) h M draws

def binarySpectralLabelReadsPoly (n R L : ℕ) : ℕ :=
  let K := widthBound (n+1) R L
  let d := 2*K
  n*((2*K)^2*(sweepBlocksBound (n*d^2)*(covarianceSamplesBound K*2))) +
    (2*K)*(sweepBlocksBound d*terminalSamplesBound d L)

theorem binarySpectralLabelReads_le_poly (n : ℕ) {R R' : ℕ} (hr : R ≤ R') {ε : ℚ} (hε : 0 < ε) :
    binarySpectralLabelReads n R ε ≤ binarySpectralLabelReadsPoly n R' (inverseAccuracy ε) := by
  let L := inverseAccuracy ε
  let K := rationalSweepWidth (n+1) R ε
  let K' := widthBound (n+1) R' L
  let d := rationalSweepTerminalDim n R ε
  let d' := 2*K'
  have hk : K ≤ K' := (rationalSweepWidth_polynomial _ _ hε L (inverseAccuracy_le ε)).trans (by
    unfold K' widthBound
    gcongr)
  have hd : d ≤ d' := (rationalSweepTerminalDim_le n R ε).trans (Nat.mul_le_mul_left 2 hk)
  have hb : realPrefixBlocks n K ≤ sweepBlocksBound (n*d'^2) :=
    (sweepConfidenceBlocks_polynomial _).trans (by unfold d' sweepBlocksBound; gcongr)
  have hc : rationalBlockSamples (rationalCovTolerance K) ≤ covarianceSamplesBound K' :=
    (rationalCovarianceSamples_polynomial K).trans (by unfold covarianceSamplesBound; gcongr)
  have ht : rationalBlockSamples (rationalTerminalTolerance d ε) ≤ terminalSamplesBound d' L :=
    (rationalTerminalSamples_polynomial d hε L (inverseAccuracy_le ε)).trans (by unfold terminalSamplesBound; gcongr)
  have hs : sweepConfidenceBlocks d ≤ sweepBlocksBound d' :=
    (sweepConfidenceBlocks_polynomial d).trans (by unfold sweepBlocksBound; gcongr)
  change n*((2*K)^2*(realPrefixBlocks n K*(rationalBlockSamples (rationalCovTolerance K)*2))) +
    (2*K)*(sweepConfidenceBlocks d*rationalBlockSamples (rationalTerminalTolerance d ε)) ≤
    n*((2*K')^2*(sweepBlocksBound (n*d'^2)*(covarianceSamplesBound K'*2))) +
    (2*K')*(sweepBlocksBound d'*terminalSamplesBound d' L)
  gcongr

def halfspacePrefetchSteps (p : PackedPrefetchWork) : ℕ :=
  p.oracleCalls + p.queryBits + p.replyBits + p.writtenBits

def binarySpectralTrainWithSerialLabels (n R : ℕ) (ε : ℚ) (order : Equiv.Perm (Fin (n+1)))
    (f : Cube (Fin (n+1)) → Bool) (cfg : RationalBoostParameters) (M : ℕ)
    (draws : Samples (RationalBoostRound (Cube (Fin (n+1))) (RationalSweepSeed n R ε) cfg) M) :=
  let qs := rationalSpectralQueries n R ε order cfg M draws
  let p := packedPrefetchWork f qs
  let out := binarySpectralPredictWithPackedReads n R ε order cfg M draws qs.length p.records
  BinaryWork.mk out.value (halfspacePrefetchSteps p + out.gates)

macro "binaryHalfspaceTrainWithSerialLabels(" n:term "," ε:term "," order:term "," f:term "," draws:term ")" : term =>
  `(binarySpectralTrainWithSerialLabels $n (rationalHalfspaceRank ($n+1) $ε) $ε $order $f
     (rationalTrainingParameters $ε) (rationalTrainingRounds $ε) $draws)
def polynomialSpectralSerialLabelSteps (n R L e Q : ℕ) : ℕ :=
  let M := boostRoundsBound L
  let A := weakCallsBound M
  let V := validationBlocksBound M A
  let m := validationSamplesBound L
  Q + Q*(n+1) + Q + Q*(n+2) +
    (polynomialSpectralBoostTrainGates n R L e +
      M*((A*binarySpectralLabelReadsPoly n R L+(A+1)*(V*m))*(Q*(5*(n+1)+2))))

def polynomialHalfspaceSerialLabelSteps (n L e : ℕ) : ℕ :=
  polynomialSpectralSerialLabelSteps n (widthBound (n+1) 1 L) L e (halfspacePackedQueryBudget n L)

set_option maxHeartbeats 800000 in
theorem binarySpectralTrainWithSerialLabels_spec (n R R' Q : ℕ) (hRank : R ≤ R')
    {ε : ℚ} (hε : 0 < ε) (hε' : ε < 1/2)
    (order : Equiv.Perm (Fin (n+1))) (f : Cube (Fin (n+1)) → Bool)
    (draws : RationalTrainingTape n R ε)
    (hQueries : (rationalSpectralQueries n R ε order (rationalTrainingParameters ε)
      (rationalTrainingRounds ε) draws).length ≤ Q) :
    let cfg := rationalTrainingParameters ε
    let M := rationalTrainingRounds ε
    let L := inverseAccuracy ε
    let e := rationalInputDenBits ε
    let out := binarySpectralTrainWithSerialLabels n R ε order f cfg M draws
    out.gates ≤ polynomialSpectralSerialLabelSteps n R' L e Q ∧
      ∀ x, (out.value x).value.Valid ∧
        (out.value x).value.interpret = rationalSpectralPredict n R ε order (rationalBit ∘ f) cfg M draws x ∧
        (out.value x).gates ≤ polynomialSpectralBoostEvalGates n R' L e := by
  let cfg := rationalTrainingParameters ε
  let M := rationalTrainingRounds ε
  let L := inverseAccuracy ε
  let e := rationalInputDenBits ε
  let qs := rationalSpectralQueries n R ε order cfg M draws
  let p := packedPrefetchWork f qs
  let S := Q*(5*(n+1)+2)
  have hsmall : |cfg.step| ≤ 1 := by
    change |(ε / 8) ^ 2 / 2048| ≤ (1 : ℚ)
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by norm_num : (0 : ℚ) < 2048), one_mul]
    have hlo : 0 ≤ ε / 8 := by positivity
    have hhi : ε / 8 ≤ 1 := by linarith
    exact (pow_le_pow_left₀ hlo hhi 2).trans (by norm_num)
  have hblock : 0 < cfg.blockSize := by
    change 0 < ⌈64 / (rationalAgnosticBoostStep ε / 2) ^ 2⌉₊ + 1
    omega
  have hq : qs.length ≤ Q := hQueries
  have hprep : halfspacePrefetchSteps p ≤ Q+Q*(n+1)+Q+Q*(n+2) := by
    rw [show p = _ from packedPrefetchWork_spec f qs]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hq (Nat.mul_le_mul_right _ hq)) hq)
      (Nat.mul_le_mul_right _ hq)
  have hscan (x : Cube (Fin (n+1))) : (packedLabelScan (List.ofFn x) qs.length p.records).steps ≤ S := by
    rw [show p = _ from packedPrefetchWork_spec f qs]
    exact (packedLabelLookup_steps f qs x).trans (Nat.mul_le_mul_right _ hq)
  obtain ⟨ht, heval⟩ := binarySpectralBoostGateBounds_le_poly n hRank hε (inverseAccuracy_le ε)
    (show rationalInputDenBits ε ≤ e from le_rfl)
  obtain ⟨hb, hpred⟩ := binarySpectralPredictFromPackedLabels_spec n R ε order cfg M hsmall hblock draws f
  have hcharged := binarySpectralPredictWithPackedReads_extra n R ε order cfg M draws qs.length p.records S hscan
  let M' := boostRoundsBound L
  let A' := weakCallsBound M'
  let B' := validationBlocksBound M' A'
  let m' := validationSamplesBound L
  have hM : M ≤ M' := rationalTrainingRounds_polynomial hε L (inverseAccuracy_le ε)
  have hA : cfg.weakCalls ≤ A' := (rationalTrainingWeakCalls_polynomial ε).trans (by
    unfold A' weakCallsBound
    gcongr)
  have hB : cfg.blocks ≤ B' := (rationalTrainingBlocks_polynomial ε).trans (by
    unfold B' validationBlocksBound
    gcongr)
  have hm : cfg.blockSize ≤ m' := rationalTrainingBlockSize_polynomial hε L (inverseAccuracy_le ε)
  have hW : binarySpectralLabelReads n R ε ≤ binarySpectralLabelReadsPoly n R' L :=
    binarySpectralLabelReads_le_poly n hRank hε
  have hread : M*(binaryBoostLabelReadBudget cfg (binarySpectralLabelReads n R ε)*S) ≤
      M'*((A'*binarySpectralLabelReadsPoly n R' L+(A'+1)*(B'*m'))*S) := by
    unfold binaryBoostLabelReadBudget
    gcongr
  dsimp only [binarySpectralTrainWithSerialLabels]
  refine ⟨Nat.add_le_add hprep (hcharged.cost.trans (Nat.add_le_add (hb.trans ht) hread)), ?_⟩
  intro x
  rw [hcharged.value]
  exact ⟨(hpred x).1, (hpred x).2.1, (hpred x).2.2.trans heval⟩

theorem binaryHalfspaceTrainWithSerialLabels_spec (n : ℕ) {ε : ℚ} (hε : 0 < ε) (hε' : ε < 1/2)
    (order : Equiv.Perm (Fin (n+1))) (f : Cube (Fin (n+1)) → Bool)
    (draws : RationalTrainingTape n (rationalHalfspaceRank (n+1) ε) ε) :
    let R := rationalHalfspaceRank (n+1) ε
    let cfg := rationalTrainingParameters ε
    let M := rationalTrainingRounds ε
    let L := inverseAccuracy ε
    let e := rationalInputDenBits ε
    let out := binaryHalfspaceTrainWithSerialLabels(n,ε,order,f,draws)
    out.gates ≤ polynomialHalfspaceSerialLabelSteps n L e ∧
      ∀ x, (out.value x).value.Valid ∧
        (out.value x).value.interpret = rationalSpectralPredict n R ε order (rationalBit ∘ f) cfg M draws x ∧
        (out.value x).gates ≤ polynomialHalfspaceEvalGates n L e := by
  have hq := (halfspacePackedInputBounds n hε order f draws).2.1
  have hQ := hq
  rw [packedPrefetchWork_spec] at hQ
  exact binarySpectralTrainWithSerialLabels_spec n _ _ _
    (rationalHalfspaceRank_bound _ (Nat.succ_pos n) hε) hε hε' order f draws hQ

end LeanPapers.LowRankCuts


