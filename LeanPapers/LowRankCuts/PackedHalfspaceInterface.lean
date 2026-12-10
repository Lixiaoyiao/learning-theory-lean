import LeanPapers.LowRankCuts.PackedLabelScan
import LeanPapers.LowRankCuts.BinarySpectralTape

/-! Sequential reads, oracle prefetch, and classification on the packed input. -/

namespace LeanPapers.LowRankCuts

structure SerialBitRead where
  value : Bool
  inspected : ℕ

def serialBitRead : ℕ → List Bool → SerialBitRead
  | _, [] => ⟨false, 0⟩
  | 0, b :: _ => ⟨b, 1⟩
  | i+1, _ :: tape =>
    let r := serialBitRead i tape
    ⟨r.value, r.inspected + 1⟩

theorem serialBitRead_spec (i : ℕ) (tape : List Bool) (hi : i < tape.length) :
    serialBitRead i tape = ⟨tape[i], i+1⟩ := by
  induction i generalizing tape with
  | zero =>
    cases tape with
    | nil => simp at hi
    | cons b tape => rfl
  | succ i ih =>
    cases tape with
    | nil => simp at hi
    | cons b tape =>
      have h : i < tape.length := by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hi
      simp only [serialBitRead, ih tape h, List.getElem_cons_succ]

def serialInputBit {m : ℕ} (bits : Cube (Fin m)) (i : Fin m) : SerialBitRead :=
  serialBitRead i (List.ofFn bits)

theorem serialInputBit_spec {m : ℕ} (bits : Cube (Fin m)) (i : Fin m) :
    serialInputBit bits i = ⟨bits i, i.val+1⟩ := by
  unfold serialInputBit
  rw [serialBitRead_spec _ _ (by simpa only [List.length_ofFn] using i.isLt), List.getElem_ofFn]

structure PackedPrefetchWork where
  records : List Bool
  oracleCalls : ℕ
  queryBits : ℕ
  replyBits : ℕ
  writtenBits : ℕ

/-- Every oracle operation sends one complete key and reads its single-bit reply.
The immutable lookup tape stores each of those keys followed by its reply. -/
def packedPrefetchWork {n : ℕ} (f : Cube (Fin n) → Bool) : List (Cube (Fin n)) → PackedPrefetchWork
  | [] => ⟨[], 0, 0, 0, 0⟩
  | x :: tail =>
    let key := List.ofFn x
    let label := f x
    let rest := packedPrefetchWork f tail
    ⟨key ++ label :: rest.records, 1 + rest.oracleCalls, key.length + rest.queryBits,
      1 + rest.replyBits, key.length + 1 + rest.writtenBits⟩

theorem packedPrefetchWork_spec {n : ℕ} (f : Cube (Fin n) → Bool) (queries : List (Cube (Fin n))) :
    packedPrefetchWork f queries =
      ⟨packedLabelPrefetch f queries, queries.length, queries.length*n,
        queries.length, queries.length*(n+1)⟩ := by
  induction queries with
  | nil => simp [packedPrefetchWork, packedLabelPrefetch]
  | cons x tail ih =>
    simp only [packedPrefetchWork, packedLabelPrefetch, ih, List.length_ofFn, List.length_cons, Nat.succ_mul]
    congr 1 <;> omega

/-- The learner takes only the materialized tape and never receives the oracle. -/
def binarySpectralPredictFromPackedLabels (n R : ℕ) (ε : ℚ) (order : Equiv.Perm (Fin (n+1)))
    (cfg : RationalBoostParameters) (M : ℕ)
    (draws : Samples (RationalBoostRound (Cube (Fin (n+1))) (RationalSweepSeed n R ε) cfg) M)
    (rows : ℕ) (packed : List Bool) :=
  binarySpectralPredict n R ε order (fun x => (packedLabelScan (List.ofFn x) rows packed).label)
    cfg M draws

theorem binarySpectralPredictFromPackedLabels_spec (n R : ℕ) (ε : ℚ) (order : Equiv.Perm (Fin (n+1)))
    (cfg : RationalBoostParameters) (M : ℕ) (hsmall : |cfg.step| ≤ 1) (hblock : 0 < cfg.blockSize)
    (draws : Samples (RationalBoostRound (Cube (Fin (n+1))) (RationalSweepSeed n R ε) cfg) M)
    (f : Cube (Fin (n+1)) → Bool) :
    let qs := rationalSpectralQueries n R ε order cfg M draws
    let tape := packedPrefetchWork f qs
    let w := binarySpectralBoostWidth n R ε cfg M
    let B := binarySpectralBoostWeakTrainingBound n R ε M w
    let G := binarySpectralBoostEvaluationBound n R ε w
    let model := binarySpectralPredictFromPackedLabels n R ε order cfg M draws qs.length tape.records
    model.gates ≤ M * binaryBoostSelectionGateBound cfg M w B G ∧
    ∀ x, (model.value x).value.Valid ∧
      (model.value x).value.interpret = rationalSpectralPredict n R ε order (rationalBit ∘ f) cfg M draws x ∧
      (model.value x).gates ≤ M * binaryScoreMoveGateBound w G + binaryComparisonGateBound w + 1 := by
  let qs := rationalSpectralQueries n R ε order cfg M draws
  let tape := packedPrefetchWork f qs
  let ff := fun x : Cube (Fin (n+1)) => (packedLabelScan (List.ofFn x) qs.length tape.records).label
  have hh : ∀ x ∈ qs, (rationalBit ∘ ff) x = (rationalBit ∘ f) x := by
    intro x hx
    apply congrArg rationalBit
    change (packedLabelScan (List.ofFn x) qs.length tape.records).label = f x
    rw [show tape.records = packedLabelPrefetch f qs by unfold tape; rw [packedPrefetchWork_spec]]
    exact (packedLabelLookup_spec f qs x).1 hx
  have he := rationalSpectralPredict_congr_on n R ε order cfg M draws hh
  obtain ⟨hg, hx⟩ := binarySpectralPredict_spec n R ε order ff cfg M hsmall hblock draws
  refine ⟨hg, fun x => ⟨(hx x).1, ?_, (hx x).2.2⟩⟩
  exact (hx x).2.1.trans (congrFun he x)

def halfspacePackedQueryBudget (n L : ℕ) : ℕ :=
  learnerQueryPoly n (widthBound (n+1) 1 L) L

private theorem learnerQueryPoly_rank_mono (n L : ℕ) {R R' : ℕ} (h : R ≤ R') :
    learnerQueryPoly n R L ≤ learnerQueryPoly n R' L := by
  have hK : widthBound (n+1) R L ≤ widthBound (n+1) R' L := by
    unfold widthBound
    gcongr
  dsimp only [learnerQueryPoly, weakQueryPoly, sweepBlocksBound, covarianceSamplesBound, terminalSamplesBound]
  gcongr

private theorem halfspaceLearnerQueryPoly_le (n : ℕ) {ε : ℚ} (hε : 0 < ε) :
    learnerQueryPoly n (rationalHalfspaceRank (n+1) ε) (inverseAccuracy ε) ≤
      halfspacePackedQueryBudget n (inverseAccuracy ε) :=
  learnerQueryPoly_rank_mono n _ (rationalHalfspaceRank_bound (n+1) (Nat.succ_pos n) hε)
/-- Space for the immutable records and transmission through the oracle
interface. These are bit counts in the given serial access model. -/
theorem halfspacePackedInputBounds (n : ℕ) {ε : ℚ} (hε : 0 < ε)
    (order : Equiv.Perm (Fin (n+1))) (f : Cube (Fin (n+1)) → Bool)
    (draws : RationalTrainingTape n (rationalHalfspaceRank (n+1) ε) ε) :
    let R := rationalHalfspaceRank (n+1) ε
    let qs := rationalSpectralQueries n R ε order (rationalTrainingParameters ε) (rationalTrainingRounds ε) draws
    let prefetched := packedPrefetchWork f qs
    let Q := halfspacePackedQueryBudget n (inverseAccuracy ε)
    rationalTrainingTapeBitCount n R ε ≤ (n+1)*Q ∧
      prefetched.oracleCalls ≤ Q ∧ prefetched.replyBits ≤ Q ∧ prefetched.queryBits ≤ Q*(n+1) ∧
      prefetched.records.length ≤ Q*(n+2) ∧ prefetched.writtenBits ≤ Q*(n+2) ∧
      ∀ x : Cube (Fin (n+1)), (packedLabelScan (List.ofFn x) qs.length prefetched.records).steps ≤ Q*(5*(n+1)+2) := by
  let R := rationalHalfspaceRank (n+1) ε
  let qs := rationalSpectralQueries n R ε order (rationalTrainingParameters ε) (rationalTrainingRounds ε) draws
  let Q := halfspacePackedQueryBudget n (inverseAccuracy ε)
  have hq := (rationalSpectralQueries_polynomial n R hε order draws).trans (halfspaceLearnerQueryPoly_le n hε)
  have ht := (rationalTrainingTapeBitCount_le_poly n R hε).trans
    (Nat.mul_le_mul_left _ (halfspaceLearnerQueryPoly_le n hε))
  dsimp only
  rw [packedPrefetchWork_spec, packedLabelPrefetch_length]
  refine ⟨ht, hq, hq, Nat.mul_le_mul_right _ hq, Nat.mul_le_mul_right _ hq, Nat.mul_le_mul_right _ hq, ?_⟩
  intro x
  exact (packedLabelLookup_steps f qs x).trans (Nat.mul_le_mul_right _ hq)

end LeanPapers.LowRankCuts


