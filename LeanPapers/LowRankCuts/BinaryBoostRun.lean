import LeanPapers.LowRankCuts.BinaryBoostSelection

/-! The binary booster keeps one persistent score program across training rounds. -/

namespace LeanPapers.LowRankCuts

variable {Ω Seed : Type*}

def binaryBoostRun {w : ℕ} (cfg : RationalBoostParameters) (weak : BinaryWeakSearch Ω Seed w)
    (η : BinaryFraction w) (f : Ω → BinaryFraction w) :
    (rounds : ℕ) → BinaryBoostState Ω w →
      Samples (RationalBoostRound Ω Seed cfg) rounds → BinaryWork (BinaryBoostState Ω w)
  | 0, s, _ => ⟨s, 0⟩
  | k + 1, s, d =>
    let next := binaryBoostStep cfg weak η f s d.1
    let run := binaryBoostRun cfg weak η f k next.value d.2
    ⟨run.value, next.gates + run.gates⟩

theorem binaryBoostStep_program {w p q B G : ℕ} (cfg : RationalBoostParameters)
    (weak : BinaryWeakSearch Ω Seed w) (weak₀ : RationalWeakSearch Ω Seed)
    (η : BinaryFraction w) (f : Ω → BinaryFraction w) (s : BinaryBoostState Ω w)
    (d : RationalBoostRound Ω Seed cfg) (h : s.stopped = false → BinaryBoostReady cfg weak weak₀ η f s d p q B G) :
    let next := (binaryBoostStep cfg weak η f s d).value
    next.program = s.program ∨ ∃ move, next.program = move :: s.program ∧ move.Fits p G := by
  cases hs : s.stopped with
  | true => exact Or.inl (by simp [binaryBoostStep, hs])
  | false =>
    obtain ⟨_, _, hmove⟩ := binaryBoostSelection_spec cfg weak weak₀ η f s d (h hs)
    cases he : (binaryBoostSelection cfg weak η f s d).value with
    | none => exact Or.inl (by simp [binaryBoostStep, hs, he])
    | some move => exact Or.inr ⟨move, by simp [binaryBoostStep, hs, he], hmove _ he⟩

theorem binaryBoostSelectionGateBound_mono {length length' : ℕ} (cfg : RationalBoostParameters)
    (w B G : ℕ) (h : length ≤ length') :
    binaryBoostSelectionGateBound cfg length w B G ≤ binaryBoostSelectionGateBound cfg length' w B G := by
  unfold binaryBoostSelectionGateBound binaryValidationSampleBound binaryMedianSampledWorkGateBound
  gcongr

/-- The predicate supplies local arithmetic certificates on the visited states.
The execution and gate accounting do not inspect the predicate. -/
theorem binaryBoostRun_spec {w p q B G M : ℕ} (cfg : RationalBoostParameters)
    (weak : BinaryWeakSearch Ω Seed w) (weak₀ : RationalWeakSearch Ω Seed)
    (η : BinaryFraction w) (f : Ω → BinaryFraction w)
    (Inv : ℕ → BinaryBoostState Ω w → Prop)
    (ready : ∀ k s d, k < M → Inv k s → s.stopped = false → BinaryBoostReady cfg weak weak₀ η f s d p q B G)
    (advance : ∀ k s d, k < M → Inv k s → Inv (k + 1) (binaryBoostStep cfg weak η f s d).value)
    (length_le : ∀ k s, Inv k s → s.program.length ≤ M)
    (rounds k : ℕ) (s : BinaryBoostState Ω w) (hs : Inv k s)
    (draws : Samples (RationalBoostRound Ω Seed cfg) rounds) (hbudget : k + rounds ≤ M) :
    let out := binaryBoostRun cfg weak η f rounds s draws
    out.value.erase = runAdaptive (rationalBoostStep cfg weak₀ (fun x => (f x).interpret)) rounds s.erase draws ∧
      Inv (k + rounds) out.value ∧ out.gates ≤ rounds * binaryBoostSelectionGateBound cfg M w B G := by
  induction rounds generalizing k s with
  | zero => exact ⟨rfl, by simpa only [Nat.add_zero] using hs, by simp [binaryBoostRun]⟩
  | succ rounds ih =>
    have hk : k < M := by omega
    let next := binaryBoostStep cfg weak η f s draws.1
    obtain ⟨he, hg⟩ := binaryBoostStep_spec cfg weak weak₀ η f s draws.1 (ready k s draws.1 hk hs)
    obtain ⟨hre, hInv, hrg⟩ := ih (k + 1) next.value (advance k s draws.1 hk hs) draws.2 (by omega)
    refine ⟨?_, ?_, ?_⟩
    · change (binaryBoostRun cfg weak η f rounds next.value draws.2).value.erase =
        runAdaptive (rationalBoostStep cfg weak₀ (fun x => (f x).interpret)) rounds
          (rationalBoostStep cfg weak₀ (fun x => (f x).interpret) s.erase draws.1) draws.2
      rw [hre, show next.value.erase = _ from he]
    · simpa only [binaryBoostRun, Nat.add_assoc, Nat.add_comm 1 rounds] using hInv
    · have hh := hg.trans (binaryBoostSelectionGateBound_mono cfg w B G (length_le k s hs))
      exact (Nat.add_le_add hh hrg).trans_eq (by rw [Nat.succ_mul, Nat.add_comm])

def binaryBoostPredict {w : ℕ} (cfg : RationalBoostParameters) (weak : BinaryWeakSearch Ω Seed w)
    (η : BinaryFraction w) (f : Ω → BinaryFraction w) (rounds : ℕ)
    (draws : Samples (RationalBoostRound Ω Seed cfg) rounds) :
    BinaryWork (Ω → BinaryWork (BinaryFraction w)) :=
  let train := binaryBoostRun cfg weak η f rounds ⟨[], false⟩ draws
  ⟨fun x =>
    let score := binaryEvaluateScore η train.value.program x
    let pred := binarySigned score.value
    ⟨pred.value, score.gates + pred.gates⟩, train.gates⟩

theorem binaryBoostPredict_spec {w p q B G M : ℕ} (cfg : RationalBoostParameters)
    (weak : BinaryWeakSearch Ω Seed w) (weak₀ : RationalWeakSearch Ω Seed)
    (η : BinaryFraction w) (f : Ω → BinaryFraction w)
    (Inv : ℕ → BinaryBoostState Ω w → Prop) (init : Inv 0 ⟨[], false⟩)
    (ready : ∀ k s d, k < M → Inv k s → s.stopped = false → BinaryBoostReady cfg weak weak₀ η f s d p q B G)
    (advance : ∀ k s d, k < M → Inv k s → Inv (k + 1) (binaryBoostStep cfg weak η f s d).value)
    (length_le : ∀ k s, Inv k s → s.program.length ≤ M)
    (moves : ∀ k s, Inv k s → ∀ m ∈ s.program, m.Fits p G)
    (scores : ∀ k s, Inv k s → ∀ suffix, suffix <:+ s.program → ∀ x,
      RationalWordFits p (evaluateRationalScore η.interpret (suffix.map BinaryScoreMove.erase) x))
    (hη : η.Valid) (hηe : η.interpret = cfg.step) (hηp : RationalWordFits p η.interpret)
    (hp : 2 ≤ p) (hw : fractionWidth (fractionWidth p) ≤ w)
    (rounds : ℕ) (draws : Samples (RationalBoostRound Ω Seed cfg) rounds) (hrounds : rounds ≤ M) :
    let model := binaryBoostPredict cfg weak η f rounds draws
    model.gates ≤ rounds * binaryBoostSelectionGateBound cfg M w B G ∧
      ∀ x, (model.value x).value.Valid ∧ (model.value x).value.interpret =
        rationalBoostPredict cfg weak₀ (fun x => (f x).interpret) rounds draws x ∧
        (model.value x).gates ≤ M * binaryScoreMoveGateBound w G + binaryComparisonGateBound w + 1 := by
  let train := binaryBoostRun cfg weak η f rounds ⟨[], false⟩ draws
  obtain ⟨he, hs, hg⟩ := binaryBoostRun_spec cfg weak weak₀ η f Inv ready advance length_le rounds 0
    ⟨[], false⟩ init draws (by simpa using hrounds)
  have hI : Inv rounds train.value := by simpa only [Nat.zero_add] using hs
  refine ⟨hg, fun x => ?_⟩
  let score := binaryEvaluateScore η train.value.program x
  obtain ⟨hav, hae, hag⟩ := binaryEvaluateScore_spec η hη hηp hp hw train.value.program
    (moves _ _ hI) (scores _ _ hI) x
  obtain ⟨hv, hval, hcost⟩ := binarySigned_spec score.value hav (by unfold fractionWidth at hw; omega)
  have he' := congrArg RationalBoostState.program he
  change train.value.program.map BinaryScoreMove.erase =
    (runAdaptive (rationalBoostStep cfg weak₀ (fun x => (f x).interpret)) rounds ⟨[], false⟩ draws).program at he'
  refine ⟨hv, ?_, ?_⟩
  · change (binarySigned score.value).value.interpret = _
    rw [hval, show score.value.interpret = _ from hae, hηe, he']
    rfl
  · exact (Nat.add_le_add (hag.trans (Nat.mul_le_mul_right _ (length_le _ _ hI))) hcost).trans_eq (by ring)

end LeanPapers.LowRankCuts
