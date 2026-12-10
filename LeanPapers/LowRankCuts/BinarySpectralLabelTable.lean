import LeanPapers.LowRankCuts.BinarySpectralPolynomial

/-! A finite table of labels for the precomputed schedule. -/

namespace LeanPapers.LowRankCuts

def scheduledLabelBits {Ω : Type*} (queries : List Ω) (f : Ω → Bool) :
    Cube (Fin queries.length) :=
  fun i => f (queries.get i)

def labelTable {Ω : Type*} [DecidableEq Ω] (queries : List Ω) (bits : Cube (Fin queries.length)) (x : Ω) : Bool :=
  if h : queries.idxOf x < queries.length then bits ⟨queries.idxOf x, h⟩ else false

theorem labelTable_agrees {Ω : Type*} [DecidableEq Ω] (queries : List Ω) (f : Ω → Bool) {x : Ω}
    (hx : x ∈ queries) : labelTable queries (scheduledLabelBits queries f) x = f x := by
  have h := List.idxOf_lt_length_of_mem hx
  rw [labelTable, dif_pos h, scheduledLabelBits]
  exact congrArg f (List.getElem_idxOf h)

def binarySpectralPredictFromLabelTable (n R : ℕ) (ε : ℚ) (order : Equiv.Perm (Fin (n + 1)))
    (cfg : RationalBoostParameters) (M : ℕ)
    (draws : Samples (RationalBoostRound (Cube (Fin (n + 1))) (RationalSweepSeed n R ε) cfg) M)
    (bits : Cube (Fin (rationalSpectralQueries n R ε order cfg M draws).length)) :=
  binarySpectralPredict n R ε order (labelTable (rationalSpectralQueries n R ε order cfg M draws) bits) cfg M draws

theorem binarySpectralPredictFromLabelTable_spec (n R : ℕ) (ε : ℚ) (order : Equiv.Perm (Fin (n + 1)))
    (cfg : RationalBoostParameters) (M : ℕ) (hsmall : |cfg.step| ≤ 1) (hblock : 0 < cfg.blockSize)
    (draws : Samples (RationalBoostRound (Cube (Fin (n + 1))) (RationalSweepSeed n R ε) cfg) M)
    (f : Cube (Fin (n + 1)) → Bool) :
    let queries := rationalSpectralQueries n R ε order cfg M draws
    let model := binarySpectralPredictFromLabelTable n R ε order cfg M draws (scheduledLabelBits queries f)
    ∀ x, (model.value x).value.Valid ∧
      (model.value x).value.interpret = rationalSpectralPredict n R ε order (rationalBit ∘ f) cfg M draws x := by
  let queries := rationalSpectralQueries n R ε order cfg M draws
  let f' := labelTable queries (scheduledLabelBits queries f)
  have hf : ∀ x ∈ queries, (rationalBit ∘ f') x = (rationalBit ∘ f) x :=
    fun _ hx => congrArg rationalBit (labelTable_agrees queries f hx)
  have he := rationalSpectralPredict_congr_on n R ε order cfg M draws hf
  have hs := (binarySpectralPredict_spec n R ε order f' cfg M hsmall hblock draws).2
  dsimp only
  intro x
  exact ⟨(hs x).1, (hs x).2.1.trans (congrFun he x)⟩

/-- One stored label bit per scheduled query suffices, including duplicate queries. -/
theorem binaryTrainingLabelBitCount_le_poly (n R : ℕ) {ε : ℚ} (hε : 0 < ε)
    (order : Equiv.Perm (Fin (n + 1))) (draws : RationalTrainingTape n R ε) :
    (rationalSpectralQueries n R ε order (rationalTrainingParameters ε)
      (rationalTrainingRounds ε) draws).length ≤ learnerQueryPoly n R (inverseAccuracy ε) :=
  rationalSpectralQueries_polynomial n R hε order draws

end LeanPapers.LowRankCuts
