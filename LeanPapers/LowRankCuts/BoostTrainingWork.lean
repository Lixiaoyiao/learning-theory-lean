import LeanPapers.LowRankCuts.BoostEvaluationWork

/-! Composition of costed weak learners and the rational validation loop. -/

namespace LeanPapers.LowRankCuts

variable {Ω Seed : Type*}

abbrev WorkWeakSearch (Ω Seed : Type*) :=
  (Ω → RationalWork ℚ) → Seed → RationalWork (Ω → RationalWork ℚ)

def workFind {X : Type*} (p : X → RationalWork Bool) : List X → RationalWork (Option X)
  | [] => ⟨none, 0⟩
  | x :: xs =>
    let test := p x
    if test.value then ⟨some x, test.steps⟩
    else let next := workFind p xs; ⟨next.value, test.steps + next.steps⟩

theorem workFind_spec {X : Type*} (p : X → RationalWork Bool) (xs : List X) (C : ℕ)
    (hC : ∀ x ∈ xs, (p x).steps ≤ C) :
    (workFind p xs).value = xs.find? (fun x => (p x).value) ∧
      (workFind p xs).steps ≤ xs.length * C := by
  induction xs with
  | nil => simp [workFind]
  | cons x xs ih =>
    obtain ⟨hv, hs⟩ := ih (fun y hy => hC y (List.mem_cons_of_mem _ hy))
    have h := hC x List.mem_cons_self
    cases hx : (p x).value
    · simp only [workFind, List.find?_cons, hx, Bool.false_eq_true, if_false, hv,
        List.length_cons, Nat.succ_mul, true_and]
      exact (Nat.add_le_add h hs).trans_eq (Nat.add_comm _ _)
    · simp only [workFind, List.find?_cons, hx, if_true, List.length_cons, Nat.succ_mul, true_and]
      exact h.trans (Nat.le_add_left _ _)

theorem sampledWork_sum_bound {X Y : Type*} (f : X → RationalWork Y) (a : ℕ) (z : Samples X a)
    (C : ℕ) (hC : ∀ x, (f x).steps ≤ C) :
    ((sampleValues f a z).map RationalWork.steps).sum ≤ a * C := by
  induction a with
  | zero => simp [sampleValues]
  | succ a ih =>
    change (f z.1).steps + ((sampleValues f a z.2).map RationalWork.steps).sum ≤ _
    rw [Nat.succ_mul]
    exact (Nat.add_le_add (hC z.1) (ih z.2)).trans_eq (Nat.add_comm _ _)

structure WorkBoostState (Ω : Type*) where
  program : List (WorkScoreMove Ω)
  stopped : Bool

def WorkBoostState.erase (s : WorkBoostState Ω) : RationalBoostState Ω :=
  ⟨s.program.map WorkScoreMove.erase, s.stopped⟩

def workBoostCandidates (cfg : RationalBoostParameters) (weak : WorkWeakSearch Ω Seed)
    (g : Ω → RationalWork ℚ) (z : Samples Seed cfg.weakCalls) : RationalWork (List (WorkScoreMove Ω)) :=
  let runs := sampleValues (weak g) cfg.weakCalls z
  ⟨.correctSign :: runs.map (fun x => .weak x.value), (runs.map RationalWork.steps).sum⟩

theorem workBoostCandidates_value (cfg : RationalBoostParameters) (weak : WorkWeakSearch Ω Seed)
    (w : RationalWeakSearch Ω Seed)
    (hw : ∀ g s x, ((weak g s).value x).value = w (fun x => (g x).value) s x)
    (g : Ω → RationalWork ℚ) (z : Samples Seed cfg.weakCalls) :
    (workBoostCandidates cfg weak g z).value.map WorkScoreMove.erase =
      rationalBoostCandidates cfg w (fun x => (g x).value) z := by
  have hf : (fun s x => ((weak g s).value x).value) = w (fun x => (g x).value) := by
    funext s x
    exact hw g s x
  have hs :
      (sampleValues (weak g) cfg.weakCalls z).map (fun r x => (r.value x).value) =
        sampleValues (w (fun x => (g x).value)) cfg.weakCalls z := by
    rw [sampleValues_map]
    exact congrArg (fun f => sampleValues f cfg.weakCalls z) hf
  simpa only [workBoostCandidates, rationalBoostCandidates, List.map_cons, List.map_map,
    Function.comp_def, WorkScoreMove.erase] using congrArg
      (fun l => RationalScoreMove.correctSign :: l.map RationalScoreMove.weak) hs

theorem workBoostCandidates_length (cfg : RationalBoostParameters) (weak : WorkWeakSearch Ω Seed)
    (g : Ω → RationalWork ℚ) (z : Samples Seed cfg.weakCalls) :
    (workBoostCandidates cfg weak g z).value.length = cfg.weakCalls + 1 := by
  simp only [workBoostCandidates, List.length_cons, List.length_map, sampleValues_length]

def workValidationTest (cfg : RationalBoostParameters) (f : Ω → ℚ) (p : List (WorkScoreMove Ω))
    (pool : Samples (Samples Ω cfg.blockSize) cfg.blocks) (move : WorkScoreMove Ω) : RationalWork Bool :=
  let h := workMedianOfMeans (workValidationSample cfg.step p f move) cfg.blockSize cfg.blocks pool
  ⟨decide (2 * cfg.step ≤ h.value), h.steps + 2⟩

def workBoostChoice (cfg : RationalBoostParameters) (weak : WorkWeakSearch Ω Seed)
    (f : Ω → ℚ) (p : List (WorkScoreMove Ω)) (d : RationalBoostRound Ω Seed cfg) :
    RationalWork (Option (WorkScoreMove Ω)) :=
  let g := workBoostResidual cfg.step p f
  let candidates := workBoostCandidates cfg weak g d.1
  let selected := workFind (workValidationTest cfg f p d.2) candidates.value
  ⟨selected.value, candidates.steps + selected.steps⟩

theorem workBoostChoice_value (cfg : RationalBoostParameters) (weak : WorkWeakSearch Ω Seed)
    (w : RationalWeakSearch Ω Seed)
    (hw : ∀ g s x, ((weak g s).value x).value = w (fun x => (g x).value) s x)
    (f : Ω → ℚ) (p : List (WorkScoreMove Ω)) (d : RationalBoostRound Ω Seed cfg) :
    (workBoostChoice cfg weak f p d).value.map WorkScoreMove.erase =
      rationalBoostSelection cfg w f ⟨p.map WorkScoreMove.erase, false⟩ d := by
  let a := evaluateRationalScore cfg.step (p.map WorkScoreMove.erase)
  let g := workBoostResidual cfg.step p f
  let cs := workBoostCandidates cfg weak g d.1
  let test := workValidationTest cfg f p d.2
  have hg : (fun x => (g x).value) = rationalResidual f a := funext (workBoostResidual_value cfg.step p f)
  have hc := workBoostCandidates_value cfg weak w hw g d.1
  change cs.value.map WorkScoreMove.erase = _ at hc
  rw [hg] at hc
  have hv : (workFind test cs.value).value = cs.value.find? (fun x => (test x).value) := by
    -- The value property is independent of work. The following recurrence proves it directly.
    generalize cs.value = xs
    induction xs with
    | nil => rfl
    | cons move xs ih =>
      cases he : (test move).value <;>
        simp only [workFind, List.find?_cons, he, Bool.false_eq_true, if_false, if_true, ih]
  change (workFind test cs.value).value.map WorkScoreMove.erase =
    (rationalBoostCandidates cfg w (rationalResidual f a) d.1).find?
      (fun m => decide (2 * cfg.step ≤ rationalBoostEstimate cfg (rationalResidual f a) a d.2 m))
  rw [hv, ← hc, List.find?_map]
  congr 1
  apply find?_congr_on
  intro m _
  change decide (2 * cfg.step ≤
    (workMedianOfMeans (workValidationSample cfg.step p f m) cfg.blockSize cfg.blocks d.2).value) =
      decide (2 * cfg.step ≤ rationalBoostEstimate cfg (rationalResidual f a) a d.2 m.erase)
  rw [decide_eq_decide]
  -- Prove the sampling value by comparing its scalar inputs, independently of their cost.
  have hmean : ∀ (data : Samples Ω cfg.blockSize),
      (workSampleMean (workValidationSample cfg.step p f m) cfg.blockSize data).value =
        rationalSampleMean (fun x => rationalResidual f a x * m.erase.direction a x) cfg.blockSize data := by
    intro data
    change (workSampleSum (workValidationSample cfg.step p f m) cfg.blockSize data).value / _ = _
    unfold rationalSampleMean
    congr 1
    generalize cfg.blockSize = k at data ⊢
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [workSampleSum, rationalSampleSum, workValidationSample_value, a, ih]
  have hmap : (sampleValues (workSampleMean (workValidationSample cfg.step p f m) cfg.blockSize)
      cfg.blocks d.2).map RationalWork.value =
        sampleValues (rationalSampleMean (fun x => rationalResidual f a x * m.erase.direction a x)
          cfg.blockSize) cfg.blocks d.2 := by
    rw [sampleValues_map]
    exact congrArg (fun test => sampleValues test cfg.blocks d.2) (funext hmean)
  dsimp only [workMedianOfMeans, rationalBoostEstimate, rationalMedianOfMeans, median]
  rw [(workMergeSort_spec _ _).1, hmap, sampleValues_length]

def workBoostStep (cfg : RationalBoostParameters) (weak : WorkWeakSearch Ω Seed)
    (f : Ω → ℚ) (s : WorkBoostState Ω) (d : RationalBoostRound Ω Seed cfg) :
    RationalWork (WorkBoostState Ω) :=
  if s.stopped then ⟨s, 0⟩
  else
    let selected := workBoostChoice cfg weak f s.program d
    let next := match selected.value with
      | none => ⟨s.program, true⟩
      | some move => ⟨move :: s.program, false⟩
    ⟨next, selected.steps⟩

theorem workBoostStep_value (cfg : RationalBoostParameters) (weak : WorkWeakSearch Ω Seed)
    (w : RationalWeakSearch Ω Seed)
    (hw : ∀ g s x, ((weak g s).value x).value = w (fun x => (g x).value) s x)
    (f : Ω → ℚ) (s : WorkBoostState Ω) (d : RationalBoostRound Ω Seed cfg) :
    (workBoostStep cfg weak f s d).value.erase = rationalBoostStep cfg w f s.erase d := by
  let p := s.program
  have h := workBoostChoice_value cfg weak w hw f p d
  change _ = rationalBoostSelection cfg w f s.erase d at h
  unfold workBoostStep rationalBoostStep
  change WorkBoostState.erase (RationalWork.value (if s.stopped then _ else _)) =
    if s.stopped then _ else _
  rw [← h]
  split
  · rfl
  · change WorkBoostState.erase (match (workBoostChoice cfg weak f p d).value with
      | none => ⟨p, true⟩
      | some move => ⟨move :: p, false⟩) = _
    cases (workBoostChoice cfg weak f p d).value <;> rfl

theorem workBoostCandidates_bounded (cfg : RationalBoostParameters) (weak : WorkWeakSearch Ω Seed)
    (g : Ω → RationalWork ℚ) (z : Samples Seed cfg.weakCalls) (D : ℕ) (hD : 2 ≤ D)
    (hEval : ∀ seed x, ((weak g seed).value x).steps ≤ D) :
    ∀ move ∈ (workBoostCandidates cfg weak g z).value, move.Bounded D := by
  intro move hm
  change move ∈ WorkScoreMove.correctSign ::
    (sampleValues (weak g) cfg.weakCalls z).map (fun r => WorkScoreMove.weak r.value) at hm
  rcases List.mem_cons.mp hm with rfl | hm
  · intro _ _
    exact hD
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
    have hmapped := sampleValues_map id (weak g) cfg.weakCalls z
    rw [Function.comp_id] at hmapped
    rw [← hmapped] at hr
    obtain ⟨seed, _, rfl⟩ := List.mem_map.mp hr
    intro _ x
    exact hEval seed x

def boostRoundWorkPoly (cfg : RationalBoostParameters) (M D training : ℕ) : ℕ :=
  cfg.weakCalls * training +
    (cfg.weakCalls + 1) * (cfg.blocks * (cfg.blockSize * (M * (D + 4) + D + 4) + 1) +
      cfg.blocks ^ 2 + 2)

theorem workBoostStep_budget (cfg : RationalBoostParameters) (weak : WorkWeakSearch Ω Seed)
    (f : Ω → ℚ) (s : WorkBoostState Ω) (d : RationalBoostRound Ω Seed cfg)
    (M D training : ℕ) (hD : 2 ≤ D) (hlen : s.program.length ≤ M)
    (hprog : ∀ move ∈ s.program, move.Bounded D)
    (hTrain : ∀ g seed, (∀ x, (g x).steps ≤ M * (D + 4) + 2) → (weak g seed).steps ≤ training)
    (hEval : ∀ g seed x, ((weak g seed).value x).steps ≤ D) :
    let run := workBoostStep cfg weak f s d
    run.steps ≤ boostRoundWorkPoly cfg M D training ∧ run.value.program.length ≤ s.program.length + 1 ∧
      (∀ move ∈ run.value.program, move.Bounded D) := by
  dsimp only [workBoostStep]
  split
  · exact ⟨Nat.zero_le _, Nat.le_succ _, hprog⟩
  · let g := workBoostResidual cfg.step s.program f
    let cs := workBoostCandidates cfg weak g d.1
    let test := workValidationTest cfg f s.program d.2
    let out := workFind test cs.value
    have hg (x : Ω) : (g x).steps ≤ M * (D + 4) + 2 :=
      (workBoostResidual_steps_le cfg.step s.program f x D hprog).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) _)
    have hc : cs.steps ≤ cfg.weakCalls * training :=
      sampledWork_sum_bound (weak g) cfg.weakCalls d.1 training (fun seed => hTrain g seed hg)
    have hb : ∀ move ∈ cs.value, move.Bounded D :=
      workBoostCandidates_bounded cfg weak g d.1 D hD (hEval g)
    let V := cfg.blocks * (cfg.blockSize * (M * (D + 4) + D + 4) + 1) + cfg.blocks ^ 2 + 2
    have hv (move) (hm : move ∈ cs.value) : (test move).steps ≤ V := by
      have h := (workBoostValidation_spec cfg s.program f move d.2 D hprog (hb move hm)).2
      apply (Nat.add_le_add_right h 2).trans
      unfold V
      gcongr
    obtain ⟨ho, hw⟩ := workFind_spec test cs.value V hv
    rw [workBoostCandidates_length] at hw
    change cs.steps + out.steps ≤ boostRoundWorkPoly cfg M D training ∧ _
    refine ⟨Nat.add_le_add hc hw, ?_⟩
    change (match out.value with
        | none => (⟨s.program, true⟩ : WorkBoostState Ω)
        | some m => ⟨m :: s.program, false⟩).program.length ≤ s.program.length + 1 ∧
      ∀ move ∈ (match out.value with
        | none => (⟨s.program, true⟩ : WorkBoostState Ω)
        | some m => ⟨m :: s.program, false⟩).program, move.Bounded D
    cases he : out.value with
    | none => exact ⟨Nat.le_succ _, hprog⟩
    | some move =>
      have he' : cs.value.find? (fun m => (test m).value) = some move := ho.symm.trans he
      have hm := List.mem_of_find?_eq_some he'
      exact ⟨le_rfl, fun u hu => (List.mem_cons.mp hu).elim
        (fun h => h ▸ hb move hm) (hprog u)⟩

def workBoostRun (cfg : RationalBoostParameters) (weak : WorkWeakSearch Ω Seed) (f : Ω → ℚ) :
    (k : ℕ) → WorkBoostState Ω → Samples (RationalBoostRound Ω Seed cfg) k → RationalWork (WorkBoostState Ω)
  | 0, s, _ => ⟨s, 0⟩
  | k + 1, s, draws =>
    let next := workBoostStep cfg weak f s draws.1
    let rest := workBoostRun cfg weak f k next.value draws.2
    ⟨rest.value, next.steps + rest.steps⟩

theorem workBoostRun_spec (cfg : RationalBoostParameters) (weak : WorkWeakSearch Ω Seed)
    (w : RationalWeakSearch Ω Seed)
    (hw : ∀ g s x, ((weak g s).value x).value = w (fun x => (g x).value) s x)
    (f : Ω → ℚ) (M D training : ℕ) (hD : 2 ≤ D)
    (hTrain : ∀ g seed, (∀ x, (g x).steps ≤ M * (D + 4) + 2) → (weak g seed).steps ≤ training)
    (hEval : ∀ g seed x, ((weak g seed).value x).steps ≤ D)
    (k : ℕ) (s : WorkBoostState Ω) (draws : Samples (RationalBoostRound Ω Seed cfg) k)
    (hlen : s.program.length + k ≤ M) (hprog : ∀ move ∈ s.program, move.Bounded D) :
    let run := workBoostRun cfg weak f k s draws
    run.value.erase = runAdaptive (rationalBoostStep cfg w f) k s.erase draws ∧
      run.steps ≤ k * boostRoundWorkPoly cfg M D training := by
  induction k generalizing s with
  | zero => simp [workBoostRun, runAdaptive]
  | succ k ih =>
    let next := workBoostStep cfg weak f s draws.1
    let rest := workBoostRun cfg weak f k next.value draws.2
    obtain ⟨hq, hlen', hp⟩ := workBoostStep_budget cfg weak f s draws.1 M D training hD (by omega)
      hprog hTrain hEval
    change next.value.program.length ≤ s.program.length + 1 at hlen'
    obtain ⟨hv, hs⟩ := ih next.value draws.2 (by omega) hp
    constructor
    · change rest.value.erase = runAdaptive (rationalBoostStep cfg w f) k
        (rationalBoostStep cfg w f s.erase draws.1) draws.2
      exact hv.trans (by rw [workBoostStep_value cfg weak w hw])
    · change next.steps + rest.steps ≤ _
      rw [Nat.succ_mul k (boostRoundWorkPoly cfg M D training)]
      exact (Nat.add_le_add hq hs).trans_eq (Nat.add_comm _ _)

end LeanPapers.LowRankCuts
