import LeanPapers.LowRankCuts.RationalSampling

/-! Exact rational boosting and its agreement with the real probability model. -/

namespace LeanPapers.LowRankCuts

def rationalSigned (x : ℚ) : ℚ := if 0 ≤ x then 1 else -1

theorem rationalSigned_cast (x : ℚ) : (rationalSigned x : ℝ) = signed x := by
  unfold rationalSigned signed
  by_cases h : 0 ≤ x
  · have hr : 0 ≤ (x : ℝ) := by exact_mod_cast h
    simp [h, hr]
  · have hr : ¬0 ≤ (x : ℝ) := by exact_mod_cast h
    simp [h, hr]

def rationalResidual {Ω : Type*} (f a : Ω → ℚ) : Ω → ℚ := fun x => (f x - a x) / 2

theorem rationalResidual_cast {Ω : Type*} (f a : Ω → ℚ) :
    realCast (rationalResidual f a) = residual (realCast f) (realCast a) := by
  funext x
  simp [rationalResidual, residual]

inductive RationalScoreMove (Ω : Type*)
  | weak (score : Ω → ℚ)
  | correctSign

variable {Ω Seed : Type*}

def RationalScoreMove.direction (m : RationalScoreMove Ω) (a : Ω → ℚ) : Ω → ℚ :=
  match m with
  | .weak h => h
  | .correctSign => fun x => -rationalSigned (a x)

def RationalScoreMove.toReal (m : RationalScoreMove Ω) : ScoreMove Ω :=
  match m with
  | .weak h => .weak (realCast h)
  | .correctSign => .correctSign

theorem RationalScoreMove.direction_cast (m : RationalScoreMove Ω) (a : Ω → ℚ) :
    realCast (m.direction a) = m.toReal.direction (realCast a) := by
  cases m with
  | weak _ => rfl
  | correctSign =>
    funext x
    simp [RationalScoreMove.direction, RationalScoreMove.toReal, ScoreMove.direction, signCorrection,
      rationalSigned_cast]

def evaluateRationalScore (η : ℚ) : List (RationalScoreMove Ω) → Ω → ℚ
  | [], _ => 0
  | m :: earlier, x =>
    let score := evaluateRationalScore η earlier x
    rationalClip (score + η * m.direction (fun _ => score) x)

theorem evaluateRationalScore_cast (η : ℚ) (p : List (RationalScoreMove Ω)) :
    realCast (evaluateRationalScore η p) = evaluateScore (η : ℝ) (p.map RationalScoreMove.toReal) := by
  induction p with
  | nil => funext x; simp [evaluateRationalScore, evaluateScore]
  | cons m p ih =>
    let a := evaluateRationalScore η p
    have hdir := RationalScoreMove.direction_cast m a
    funext x
    have hlocal : m.direction (fun _ => a x) x = m.direction a x := by cases m <;> rfl
    change (rationalClip (a x + η * m.direction (fun _ => a x) x) : ℝ) =
      clip (evaluateScore (η : ℝ) (p.map RationalScoreMove.toReal) x +
        (η : ℝ) * m.toReal.direction (evaluateScore (η : ℝ) (p.map RationalScoreMove.toReal)) x)
    rw [hlocal, ← ih, rationalClip_cast, Rat.cast_add, Rat.cast_mul, ← hdir]
    rfl

structure RationalBoostParameters where
  step : ℚ
  weakCalls : ℕ
  blockSize : ℕ
  blocks : ℕ

def RationalBoostParameters.toReal (cfg : RationalBoostParameters) : BoostParameters :=
  ⟨cfg.step, cfg.weakCalls, cfg.blockSize, cfg.blocks⟩

structure RationalBoostState (Ω : Type*) where
  program : List (RationalScoreMove Ω)
  stopped : Bool

def RationalBoostState.toReal (s : RationalBoostState Ω) : BoostState Ω :=
  ⟨s.program.map RationalScoreMove.toReal, s.stopped⟩

abbrev RationalBoostRound (Ω Seed : Type*) (cfg : RationalBoostParameters) :=
  Samples Seed cfg.weakCalls × Samples (Samples Ω cfg.blockSize) cfg.blocks

abbrev RationalWeakSearch (Ω Seed : Type*) := (Ω → ℚ) → Seed → Ω → ℚ

def rationalBoostCandidates (cfg : RationalBoostParameters) (weak : RationalWeakSearch Ω Seed)
    (g : Ω → ℚ) (draws : Samples Seed cfg.weakCalls) : List (RationalScoreMove Ω) :=
  .correctSign :: (sampleValues (weak g) cfg.weakCalls draws).map RationalScoreMove.weak

theorem rationalBoostCandidates_cast (cfg : RationalBoostParameters) (weak : RationalWeakSearch Ω Seed)
    (w : WeakSearch Ω Seed) (g : Ω → ℚ) (d : Samples Seed cfg.weakCalls)
    (h : ∀ seed, realCast (weak g seed) = w (realCast g) seed) :
    (rationalBoostCandidates cfg weak g d).map RationalScoreMove.toReal =
      boostCandidates cfg.toReal w (realCast g) d := by
  unfold rationalBoostCandidates boostCandidates
  simp only [List.map_cons, RationalScoreMove.toReal, List.map_map, RationalBoostParameters.toReal]
  change ScoreMove.correctSign :: (sampleValues (weak g) cfg.weakCalls d).map
    (ScoreMove.weak ∘ realCast) = _
  have hs : (sampleValues (weak g) cfg.weakCalls d).map realCast =
      sampleValues (w (realCast g)) cfg.weakCalls d := by
    rw [sampleValues_map (weak g) realCast]
    exact congrArg (fun funs : Seed → Ω → ℝ => sampleValues funs cfg.weakCalls d) (funext h)
  simpa only [List.map_map] using congrArg (fun l => ScoreMove.correctSign :: l.map ScoreMove.weak) hs

def rationalBoostEstimate (cfg : RationalBoostParameters) (g a : Ω → ℚ)
    (pool : Samples (Samples Ω cfg.blockSize) cfg.blocks) (move : RationalScoreMove Ω) : ℚ :=
  rationalMedianOfMeans (fun z => g z * move.direction a z) cfg.blockSize cfg.blocks pool

theorem rationalBoostEstimate_cast (cfg : RationalBoostParameters) (g a : Ω → ℚ)
    (pool : Samples (Samples Ω cfg.blockSize) cfg.blocks) (move : RationalScoreMove Ω) :
    (rationalBoostEstimate cfg g a pool move : ℝ) =
      boostEstimate cfg.toReal (realCast g) (realCast a) pool move.toReal := by
  unfold rationalBoostEstimate boostEstimate
  rw [rationalMedianOfMeans_cast]
  congr 1
  funext z
  rw [← move.direction_cast]
  simp

def rationalBoostSelection (cfg : RationalBoostParameters) (weak : RationalWeakSearch Ω Seed)
    (f : Ω → ℚ) (s : RationalBoostState Ω) (d : RationalBoostRound Ω Seed cfg) :
    Option (RationalScoreMove Ω) :=
  let a := evaluateRationalScore cfg.step s.program
  let g := rationalResidual f a
  (rationalBoostCandidates cfg weak g d.1).find? (fun h =>
    decide (2 * cfg.step ≤ rationalBoostEstimate cfg g a d.2 h))

theorem rationalBoostSelection_cast (cfg : RationalBoostParameters) (weak : RationalWeakSearch Ω Seed)
    (w : WeakSearch Ω Seed) (h : ∀ g seed, realCast (weak g seed) = w (realCast g) seed)
    (f : Ω → ℚ) (s : RationalBoostState Ω) (d : RationalBoostRound Ω Seed cfg) :
    (rationalBoostSelection cfg weak f s d).map RationalScoreMove.toReal =
      boostSelection cfg.toReal w (realCast f) s.toReal d := by
  let a := evaluateRationalScore cfg.step s.program
  let g := rationalResidual f a
  have ha : evaluateScore cfg.toReal.step s.toReal.program = realCast a :=
    (evaluateRationalScore_cast cfg.step s.program).symm
  have hg : residual (realCast f) (realCast a) = realCast g := (rationalResidual_cast f a).symm
  dsimp only [rationalBoostSelection, boostSelection]
  rw [ha, hg, ← rationalBoostCandidates_cast cfg weak w g d.1 (h g), List.find?_map]
  change ((rationalBoostCandidates cfg weak g d.1).find? _).map _ =
    ((rationalBoostCandidates cfg weak g d.1).find? _).map _
  congr 2
  funext m
  change decide (2 * cfg.step ≤ rationalBoostEstimate cfg g a d.2 m) =
    decide (2 * (cfg.step : ℝ) ≤ boostEstimate cfg.toReal (realCast g) (realCast a) d.2 m.toReal)
  rw [decide_eq_decide, ← rationalBoostEstimate_cast]
  exact_mod_cast (Iff.rfl : (2 * cfg.step ≤ rationalBoostEstimate cfg g a d.2 m) ↔ _)

def rationalBoostStep (cfg : RationalBoostParameters) (weak : RationalWeakSearch Ω Seed)
    (f : Ω → ℚ) (s : RationalBoostState Ω) (d : RationalBoostRound Ω Seed cfg) : RationalBoostState Ω :=
  if s.stopped then s else
    match rationalBoostSelection cfg weak f s d with
    | none => ⟨s.program, true⟩
    | some move => ⟨move :: s.program, false⟩

theorem rationalBoostStep_cast (cfg : RationalBoostParameters) (weak : RationalWeakSearch Ω Seed)
    (w : WeakSearch Ω Seed) (h : ∀ g seed, realCast (weak g seed) = w (realCast g) seed)
    (f : Ω → ℚ) (s : RationalBoostState Ω) (d : RationalBoostRound Ω Seed cfg) :
    (rationalBoostStep cfg weak f s d).toReal = boostStep cfg.toReal w (realCast f) s.toReal d := by
  rw [rationalBoostStep, boostStep, ← rationalBoostSelection_cast cfg weak w h]
  change (if s.stopped then s else _).toReal = if s.stopped then s.toReal else _
  split
  · rfl
  · cases rationalBoostSelection cfg weak f s d <;> rfl

def rationalBoostPredict (cfg : RationalBoostParameters) (weak : RationalWeakSearch Ω Seed)
    (f : Ω → ℚ) (rounds : ℕ) (draws : Samples (RationalBoostRound Ω Seed cfg) rounds) : Ω → ℚ :=
  let s := runAdaptive (rationalBoostStep cfg weak f) rounds ⟨[], false⟩ draws
  rationalSigned ∘ evaluateRationalScore cfg.step s.program

theorem rationalBoostPredict_cast (cfg : RationalBoostParameters) (weak : RationalWeakSearch Ω Seed)
    (w : WeakSearch Ω Seed) (h : ∀ g seed, realCast (weak g seed) = w (realCast g) seed)
    (f : Ω → ℚ) (rounds : ℕ) (draws : Samples (RationalBoostRound Ω Seed cfg) rounds) :
    realCast (rationalBoostPredict cfg weak f rounds draws) =
      boostPredict cfg.toReal w (realCast f) rounds draws := by
  have hrun (s : RationalBoostState Ω) :
      (runAdaptive (rationalBoostStep cfg weak f) rounds s draws).toReal =
        runAdaptive (boostStep cfg.toReal w (realCast f)) rounds s.toReal draws := by
    induction rounds generalizing s with
    | zero => rfl
    | succ n ih =>
      change (runAdaptive (rationalBoostStep cfg weak f) n (rationalBoostStep cfg weak f s draws.1) draws.2).toReal =
        runAdaptive (boostStep cfg.toReal w (realCast f)) n (boostStep cfg.toReal w (realCast f) s.toReal draws.1) draws.2
      rw [ih, rationalBoostStep_cast cfg weak w h]
  funext x
  dsimp only [rationalBoostPredict, boostPredict, Function.comp_apply, realCast_apply]
  have hs := hrun ⟨[], false⟩
  change _ = runAdaptive (boostStep cfg.toReal w (realCast f)) rounds ⟨[], false⟩ draws at hs
  rw [rationalSigned_cast, ← hs]
  change signed ((evaluateRationalScore cfg.step _ x : ℝ)) =
    signed (evaluateScore (cfg.step : ℝ) (List.map RationalScoreMove.toReal _) x)
  congr 1
  exact congrFun (evaluateRationalScore_cast cfg.step _) x

def rationalBoostCap (η : ℚ) : ℕ := ⌈4 / η ^ 2⌉₊ + 1

def rationalAgnosticBoostStep (ε : ℚ) : ℚ := (ε / 8) ^ 2 / 2048

def rationalLogarithmicBoostParameters (η : ℚ) : RationalBoostParameters :=
  let M := rationalBoostCap η
  let A := Nat.log 2 (6 * M) + 1
  ⟨η, A, ⌈64 / (η / 2) ^ 2⌉₊ + 1, 2 * (Nat.log 2 (6 * M * (A + 1)) + 1)⟩

theorem rationalBoostCap_eq (η : ℚ) : rationalBoostCap η = boostCap (η : ℝ) := by
  unfold rationalBoostCap boostCap
  congr 1
  rw [← ratNatCeil_cast]
  congr 1
  push_cast
  rfl

theorem rationalAgnosticBoostStep_cast (ε : ℚ) :
    (rationalAgnosticBoostStep ε : ℝ) = agnosticBoostStep (ε : ℝ) := by
  unfold rationalAgnosticBoostStep agnosticBoostStep
  push_cast
  rfl

theorem rationalLogarithmicBoostParameters_eq (η : ℚ) :
    (rationalLogarithmicBoostParameters η).toReal = logarithmicBoostParameters (η : ℝ) := by
  unfold rationalLogarithmicBoostParameters RationalBoostParameters.toReal logarithmicBoostParameters
  simp only [rationalBoostCap_eq]
  have h : ⌈64 / (η / 2) ^ 2⌉₊ = ⌈64 / ((η : ℝ) / 2) ^ 2⌉₊ := by
    rw [← ratNatCeil_cast]
    congr 1
    push_cast
    rfl
  rw [h]

end LeanPapers.LowRankCuts
