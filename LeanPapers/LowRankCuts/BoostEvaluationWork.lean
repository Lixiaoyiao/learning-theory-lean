import LeanPapers.LowRankCuts.RationalPrimitiveWork
import LeanPapers.LowRankCuts.RationalBoosting

/-! Rational operation bounds of computing stored boosting scores. -/

namespace LeanPapers.LowRankCuts

inductive WorkScoreMove (Ω : Type*)
  | weak (score : Ω → RationalWork ℚ)
  | correctSign

variable {Ω : Type*}

def WorkScoreMove.erase : WorkScoreMove Ω → RationalScoreMove Ω
  | .weak f => .weak fun x => (f x).value
  | .correctSign => .correctSign

def WorkScoreMove.direction (move : WorkScoreMove Ω) (a : ℚ) (x : Ω) : RationalWork ℚ :=
  match move with
  | .weak f => f x
  | .correctSign => ⟨-rationalSigned a, 2⟩

def workEvaluateScore (η : ℚ) : List (WorkScoreMove Ω) → Ω → RationalWork ℚ
  | [], _ => ⟨0, 0⟩
  | move :: p, x =>
    let prev := workEvaluateScore η p x
    let dir := move.direction prev.value x
    ⟨rationalClip (prev.value + η * dir.value), prev.steps + dir.steps + 4⟩

theorem workEvaluateScore_value (η : ℚ) (p : List (WorkScoreMove Ω)) (x : Ω) :
    (workEvaluateScore η p x).value = evaluateRationalScore η (p.map WorkScoreMove.erase) x := by
  induction p with
  | nil => rfl
  | cons move p ih =>
    cases move <;> simp only [workEvaluateScore, WorkScoreMove.direction, WorkScoreMove.erase,
      List.map_cons, evaluateRationalScore, RationalScoreMove.direction, ih]

def WorkScoreMove.Bounded (C : ℕ) (move : WorkScoreMove Ω) : Prop :=
  ∀ a x, (move.direction a x).steps ≤ C

theorem workEvaluateScore_steps_le (η : ℚ) (p : List (WorkScoreMove Ω)) (x : Ω)
    (C : ℕ) (hC : ∀ move ∈ p, move.Bounded C) :
    (workEvaluateScore η p x).steps ≤ p.length * (C + 4) := by
  induction p with
  | nil => simp [workEvaluateScore]
  | cons move p ih =>
    have hmove := hC move List.mem_cons_self (workEvaluateScore η p x).value x
    have hp := ih (fun v hv => hC v (List.mem_cons_of_mem _ hv))
    change (workEvaluateScore η p x).steps +
      (move.direction (workEvaluateScore η p x).value x).steps + 4 ≤ _
    rw [List.length_cons, Nat.succ_mul]
    exact (Nat.add_le_add_right (Nat.add_le_add hp hmove) 4).trans_eq (by ring)

def workBoostResidual (η : ℚ) (p : List (WorkScoreMove Ω)) (f : Ω → ℚ) (x : Ω) :
    RationalWork ℚ :=
  let score := workEvaluateScore η p x
  ⟨(f x - score.value) / 2, score.steps + 2⟩

theorem workBoostResidual_value (η : ℚ) (p : List (WorkScoreMove Ω)) (f : Ω → ℚ) (x : Ω) :
    (workBoostResidual η p f x).value = rationalResidual f (evaluateRationalScore η (p.map WorkScoreMove.erase)) x := by
  simp only [workBoostResidual, rationalResidual, workEvaluateScore_value]

theorem workBoostResidual_steps_le (η : ℚ) (p : List (WorkScoreMove Ω)) (f : Ω → ℚ) (x : Ω)
    (C : ℕ) (hC : ∀ move ∈ p, move.Bounded C) :
    (workBoostResidual η p f x).steps ≤ p.length * (C + 4) + 2 :=
  Nat.add_le_add_right (workEvaluateScore_steps_le η p x C hC) 2

def workValidationSample (η : ℚ) (p : List (WorkScoreMove Ω)) (f : Ω → ℚ)
    (move : WorkScoreMove Ω) (x : Ω) : RationalWork ℚ :=
  let score := workEvaluateScore η p x
  let g := (f x - score.value) / 2
  let dir := move.direction score.value x
  ⟨g * dir.value, score.steps + dir.steps + 3⟩

theorem workValidationSample_value (η : ℚ) (p : List (WorkScoreMove Ω)) (f : Ω → ℚ)
    (move : WorkScoreMove Ω) (x : Ω) :
    (workValidationSample η p f move x).value =
      rationalResidual f (evaluateRationalScore η (p.map WorkScoreMove.erase)) x *
        move.erase.direction (evaluateRationalScore η (p.map WorkScoreMove.erase)) x := by
  cases move <;> simp only [workValidationSample, rationalResidual, workEvaluateScore_value,
    WorkScoreMove.direction, WorkScoreMove.erase, RationalScoreMove.direction]

theorem workValidationSample_steps_le (η : ℚ) (p : List (WorkScoreMove Ω)) (f : Ω → ℚ)
    (move : WorkScoreMove Ω) (x : Ω) (C : ℕ) (hC : ∀ dir ∈ p, dir.Bounded C)
    (hmove : move.Bounded C) :
    (workValidationSample η p f move x).steps ≤ p.length * (C + 4) + C + 3 :=
  Nat.add_le_add_right (Nat.add_le_add (workEvaluateScore_steps_le η p x C hC) (hmove _ _)) 3

theorem workBoostValidation_spec (cfg : RationalBoostParameters) (p : List (WorkScoreMove Ω))
    (f : Ω → ℚ) (move : WorkScoreMove Ω) (pool : Samples (Samples Ω cfg.blockSize) cfg.blocks)
    (C : ℕ) (hC : ∀ dir ∈ p, dir.Bounded C) (hmove : move.Bounded C) :
    let estimate := workMedianOfMeans (workValidationSample cfg.step p f move) cfg.blockSize cfg.blocks pool
    let score := evaluateRationalScore cfg.step (p.map WorkScoreMove.erase)
    estimate.value = rationalBoostEstimate cfg (rationalResidual f score) score pool move.erase ∧
      estimate.steps ≤ cfg.blocks * (cfg.blockSize * (p.length * (C + 4) + C + 4) + 1) + cfg.blocks ^ 2 := by
  dsimp only
  have h := workMedianOfMeans_spec (workValidationSample cfg.step p f move) cfg.blockSize cfg.blocks
    pool _ (fun x => workValidationSample_steps_le cfg.step p f move x C hC hmove)
  exact ⟨by rw [h.1]; simp only [rationalBoostEstimate, workValidationSample_value], h.2⟩

end LeanPapers.LowRankCuts
