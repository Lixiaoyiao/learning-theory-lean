import LeanPapers.LowRankCuts.BinarySpectralScanCosts

/-! The binary booster with actual label reads charged at their call sites. -/

namespace LeanPapers.LowRankCuts

variable {Ω Seed : Type*}

def binaryBoostResidualWithReads {w : ℕ} (η : BinaryFraction w) (p : List (BinaryScoreMove Ω w))
    (read : Ω → BinaryWork (BinaryFraction w)) (x : Ω) : BinaryWork (BinaryFraction w) :=
  let label := read x
  let r := binaryBoostResidual η p (fun _ => label.value) x
  ⟨r.value, r.gates + label.gates⟩

def binaryValidationSampleWithReads {w : ℕ} (η : BinaryFraction w) (p : List (BinaryScoreMove Ω w))
    (read : Ω → BinaryWork (BinaryFraction w)) (move : BinaryScoreMove Ω w) (x : Ω) :
    BinaryWork (BinaryFraction w) :=
  let label := read x
  let r := binaryValidationSample η p (fun _ => label.value) move x
  ⟨r.value, r.gates + label.gates⟩

def binaryBoostTestWithReads {w : ℕ} (cfg : RationalBoostParameters) (η threshold : BinaryFraction w)
    (p : List (BinaryScoreMove Ω w)) (read : Ω → BinaryWork (BinaryFraction w))
    (pool : Samples (Samples Ω cfg.blockSize) cfg.blocks) (move : BinaryScoreMove Ω w) :
    BinaryWork Bool :=
  let est := binaryMedianOfSampledWork w (binaryValidationSampleWithReads η p read move)
    cfg.blockSize cfg.blocks pool
  let test := binaryFractionLt est.value threshold
  ⟨!test.value, est.gates + test.gates + 1⟩

def binaryBoostSelectionWithReads {w : ℕ} (cfg : RationalBoostParameters) (weak : BinaryWeakSearch Ω Seed w)
    (η : BinaryFraction w) (read : Ω → BinaryWork (BinaryFraction w)) (s : BinaryBoostState Ω w)
    (d : RationalBoostRound Ω Seed cfg) : BinaryWork (Option (BinaryScoreMove Ω w)) :=
  let residual := binaryBoostResidualWithReads η s.program read
  let trained := binaryBoostCandidates weak residual cfg.weakCalls d.1
  let threshold := binaryCheckedOperation .add η η
  let verdict := binaryFirstPassing (binaryBoostTestWithReads cfg η threshold.value s.program read d.2) trained.value
  ⟨verdict.value, trained.gates + threshold.gates + verdict.gates⟩

def binaryBoostStepWithReads {w : ℕ} (cfg : RationalBoostParameters) (weak : BinaryWeakSearch Ω Seed w)
    (η : BinaryFraction w) (read : Ω → BinaryWork (BinaryFraction w)) (s : BinaryBoostState Ω w)
    (d : RationalBoostRound Ω Seed cfg) : BinaryWork (BinaryBoostState Ω w) :=
  if s.stopped then ⟨s, 0⟩
  else
    let chosen := binaryBoostSelectionWithReads cfg weak η read s d
    ⟨match chosen.value with
      | none => ⟨s.program, true⟩
      | some move => ⟨move :: s.program, false⟩, chosen.gates⟩

def binaryBoostRunWithReads {w : ℕ} (cfg : RationalBoostParameters) (weak : BinaryWeakSearch Ω Seed w)
    (η : BinaryFraction w) (read : Ω → BinaryWork (BinaryFraction w)) :
    (rounds : ℕ) → BinaryBoostState Ω w →
      Samples (RationalBoostRound Ω Seed cfg) rounds → BinaryWork (BinaryBoostState Ω w)
  | 0, s, _ => ⟨s, 0⟩
  | k + 1, s, d =>
    let next := binaryBoostStepWithReads cfg weak η read s d.1
    let rest := binaryBoostRunWithReads cfg weak η read k next.value d.2
    ⟨rest.value, next.gates + rest.gates⟩

def binaryBoostPredictWithReads {w : ℕ} (cfg : RationalBoostParameters) (weak : BinaryWeakSearch Ω Seed w)
    (η : BinaryFraction w) (read : Ω → BinaryWork (BinaryFraction w)) (rounds : ℕ)
    (draws : Samples (RationalBoostRound Ω Seed cfg) rounds) :
    BinaryWork (Ω → BinaryWork (BinaryFraction w)) :=
  let trained := binaryBoostRunWithReads cfg weak η read rounds ⟨[], false⟩ draws
  ⟨fun x =>
    let score := binaryEvaluateScore η trained.value.program x
    let out := binarySigned score.value
    ⟨out.value, score.gates + out.gates⟩, trained.gates⟩

private theorem binaryBoostResidualWithReads_extra {w S : ℕ} (η : BinaryFraction w)
    (p : List (BinaryScoreMove Ω w)) (read : Ω → BinaryWork (BinaryFraction w)) (x : Ω)
    (h : (read x).gates ≤ S) :
    BinaryWork.Extra (binaryBoostResidualWithReads η p read x)
      (binaryBoostResidual η p (fun x => (read x).value) x) S :=
  ⟨rfl, Nat.add_le_add_left h _⟩

private theorem binaryValidationSampleWithReads_extra {w S : ℕ} (η : BinaryFraction w)
    (p : List (BinaryScoreMove Ω w)) (read : Ω → BinaryWork (BinaryFraction w))
    (move : BinaryScoreMove Ω w) (x : Ω) (h : (read x).gates ≤ S) :
    BinaryWork.Extra (binaryValidationSampleWithReads η p read move x)
      (binaryValidationSample η p (fun x => (read x).value) move x) S :=
  ⟨rfl, Nat.add_le_add_left h _⟩

private theorem binaryBoostTestWithReads_extra {w S : ℕ} (cfg : RationalBoostParameters)
    (η threshold : BinaryFraction w) (p : List (BinaryScoreMove Ω w))
    (read : Ω → BinaryWork (BinaryFraction w)) (h : ∀ x, (read x).gates ≤ S)
    (pool : Samples (Samples Ω cfg.blockSize) cfg.blocks) (move : BinaryScoreMove Ω w) :
    BinaryWork.Extra (binaryBoostTestWithReads cfg η threshold p read pool move)
      (binaryBoostTest cfg η threshold p (fun x => (read x).value) pool move)
      (cfg.blocks*(cfg.blockSize*S)) := by
  have hm := binaryMedianOfSampledWork_extra w cfg.blockSize cfg.blocks S
    (binaryValidationSampleWithReads η p read move)
    (binaryValidationSample η p (fun x => (read x).value) move) pool
    (fun x => binaryValidationSampleWithReads_extra η p read move x (h x))
  constructor
  · simp only [binaryBoostTestWithReads, binaryBoostTest, binaryBoostEstimate, hm.value]
  · simp only [binaryBoostTestWithReads, binaryBoostTest, binaryBoostEstimate, hm.value]
    have hb := hm.cost
    omega

private theorem binaryFirstPassing_extra {X : Type*} (f g : X → BinaryWork Bool) (S : ℕ) (xs : List X)
    (h : ∀ x, BinaryWork.Extra (f x) (g x) S) :
    BinaryWork.Extra (binaryFirstPassing f xs) (binaryFirstPassing g xs) (xs.length*S) := by
  induction xs with
  | nil => exact ⟨rfl, by simp [binaryFirstPassing]⟩
  | cons x xs ih =>
    have hx := h x
    cases hb : (g x).value with
    | false =>
      constructor
      · simp only [binaryFirstPassing, hx.value, hb, Bool.false_eq_true, if_false, ih.value]
      · simp only [binaryFirstPassing, hx.value, hb, Bool.false_eq_true, if_false, List.length_cons, Nat.succ_mul]
        exact (add_cost_le hx.cost ih.cost).trans_eq (by ring)
    | true =>
      constructor
      · simp only [binaryFirstPassing, hx.value, hb, if_true]
      · simp only [binaryFirstPassing, hx.value, hb, if_true, List.length_cons, Nat.succ_mul]
        have hc := hx.cost
        omega

private theorem binaryBoostCandidates_extra {w S : ℕ} (weak : BinaryWeakSearch Ω Seed w)
    {f g : Ω → BinaryWork (BinaryFraction w)} (a : ℕ) (seeds : Samples Seed a)
    (h : ∀ seed, BinaryWork.Extra (weak f seed) (weak g seed) S) :
    BinaryWork.Extra (binaryBoostCandidates weak f a seeds) (binaryBoostCandidates weak g a seeds) (a*S) := by
  constructor
  · have he : ((fun r => binaryWeakCandidate r.value) ∘ weak f) =
        ((fun r => binaryWeakCandidate r.value) ∘ weak g) :=
      funext (fun s => congrArg binaryWeakCandidate (h s).value)
    simp only [binaryBoostCandidates, sampleValues_map, he]
  · simp only [binaryBoostCandidates, sampleValues_map]
    exact sampledGateCount_extra _ _ _ _ _ (fun s => (h s).cost)

def binaryBoostLabelReadBudget (cfg : RationalBoostParameters) (weakReads : ℕ) : ℕ :=
  cfg.weakCalls*weakReads + (cfg.weakCalls+1)*(cfg.blocks*cfg.blockSize)

private theorem binaryBoostSelectionWithReads_extra {w S W : ℕ} (cfg : RationalBoostParameters)
    (weak : BinaryWeakSearch Ω Seed w)
    (hweak : ∀ f g, (∀ x, BinaryWork.Extra (f x) (g x) S) → ∀ seed,
      BinaryWork.Extra (weak f seed) (weak g seed) (W*S))
    (η : BinaryFraction w) (read : Ω → BinaryWork (BinaryFraction w)) (h : ∀ x, (read x).gates ≤ S)
    (s : BinaryBoostState Ω w) (d : RationalBoostRound Ω Seed cfg) :
    BinaryWork.Extra (binaryBoostSelectionWithReads cfg weak η read s d)
      (binaryBoostSelection cfg weak η (fun x => (read x).value) s d) (binaryBoostLabelReadBudget cfg W * S) := by
  let f := fun x => (read x).value
  let old := binaryBoostResidual η s.program f
  let new := binaryBoostResidualWithReads η s.program read
  let trained := binaryBoostCandidates weak old cfg.weakCalls d.1
  let th := (binaryCheckedOperation .add η η).value
  have hc := binaryBoostCandidates_extra weak cfg.weakCalls d.1
    (hweak new old (fun x => binaryBoostResidualWithReads_extra η s.program read x (h x)))
  have ht := binaryFirstPassing_extra
    (binaryBoostTestWithReads cfg η th s.program read d.2) (binaryBoostTest cfg η th s.program f d.2)
    (cfg.blocks*(cfg.blockSize*S)) trained.value (fun move => binaryBoostTestWithReads_extra cfg η th s.program read h d.2 move)
  have hlen : trained.value.length = cfg.weakCalls+1 := by
    simp only [trained, binaryBoostCandidates, List.length_cons, List.length_map, sampleValues_length]
  constructor
  · dsimp only [binaryBoostSelectionWithReads, binaryBoostSelection]
    rw [show (binaryBoostCandidates weak new cfg.weakCalls d.1).value = trained.value from hc.value]
    exact ht.value
  · dsimp only [binaryBoostSelectionWithReads, binaryBoostSelection]
    rw [show (binaryBoostCandidates weak new cfg.weakCalls d.1).value = trained.value from hc.value]
    exact (add_cost_le (Nat.add_le_add_right hc.cost _) ht.cost).trans_eq (by
      rw [hlen]
      unfold binaryBoostLabelReadBudget
      ring)

theorem binaryBoostRunWithReads_extra {w S W : ℕ} (cfg : RationalBoostParameters) (weak : BinaryWeakSearch Ω Seed w)
    (hweak : ∀ f g, (∀ x, BinaryWork.Extra (f x) (g x) S) → ∀ seed,
      BinaryWork.Extra (weak f seed) (weak g seed) (W*S))
    (η : BinaryFraction w) (read : Ω → BinaryWork (BinaryFraction w)) (h : ∀ x, (read x).gates ≤ S)
    (rounds : ℕ) (s : BinaryBoostState Ω w) (draws : Samples (RationalBoostRound Ω Seed cfg) rounds) :
    BinaryWork.Extra (binaryBoostRunWithReads cfg weak η read rounds s draws)
      (binaryBoostRun cfg weak η (fun x => (read x).value) rounds s draws) (rounds*(binaryBoostLabelReadBudget cfg W*S)) := by
  induction rounds generalizing s with
  | zero => exact ⟨rfl, by simp [binaryBoostRun, binaryBoostRunWithReads]⟩
  | succ rounds ih =>
    have hs : BinaryWork.Extra (binaryBoostStepWithReads cfg weak η read s draws.1)
        (binaryBoostStep cfg weak η (fun x => (read x).value) s draws.1) (binaryBoostLabelReadBudget cfg W*S) := by
      have hc := binaryBoostSelectionWithReads_extra cfg weak hweak η read h s draws.1
      cases hst : s.stopped
      · constructor
        · simp only [binaryBoostStepWithReads, binaryBoostStep, hst, Bool.false_eq_true, if_false, hc.value]
          cases (binaryBoostSelection cfg weak η (fun x => (read x).value) s draws.1).value <;> rfl
        · simpa only [binaryBoostStepWithReads, binaryBoostStep, hst, Bool.false_eq_true, if_false] using hc.cost
      · refine ⟨?_, ?_⟩ <;> simp [binaryBoostStepWithReads, binaryBoostStep, hst]
    have ht := ih (binaryBoostStep cfg weak η (fun x => (read x).value) s draws.1).value draws.2
    constructor
    · simp only [binaryBoostRunWithReads, binaryBoostRun, hs.value, ht.value]
    · simp only [binaryBoostRunWithReads, binaryBoostRun, hs.value]
      exact (add_cost_le hs.cost ht.cost).trans_eq (by ring)

theorem binaryBoostPredictWithReads_extra {w S W : ℕ} (cfg : RationalBoostParameters) (weak : BinaryWeakSearch Ω Seed w)
    (hweak : ∀ f g, (∀ x, BinaryWork.Extra (f x) (g x) S) → ∀ seed,
      BinaryWork.Extra (weak f seed) (weak g seed) (W*S))
    (η : BinaryFraction w) (read : Ω → BinaryWork (BinaryFraction w)) (h : ∀ x, (read x).gates ≤ S)
    (rounds : ℕ) (draws : Samples (RationalBoostRound Ω Seed cfg) rounds) :
    BinaryWork.Extra (binaryBoostPredictWithReads cfg weak η read rounds draws)
      (binaryBoostPredict cfg weak η (fun x => (read x).value) rounds draws)
      (rounds*(binaryBoostLabelReadBudget cfg W*S)) := by
  have hs := binaryBoostRunWithReads_extra cfg weak hweak η read h rounds ⟨[], false⟩ draws
  exact ⟨by simp only [binaryBoostPredictWithReads, binaryBoostPredict, hs.value], hs.cost⟩

end LeanPapers.LowRankCuts


