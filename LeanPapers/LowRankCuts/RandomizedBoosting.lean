import LeanPapers.LowRankCuts.Boosting
import LeanPapers.LowRankCuts.Median

/-!
Appendix A.2 as an adaptive training procedure. Weak calls use independent seeds
and all candidates in a round use a fresh shared validation pool.
-/

namespace LeanPapers.LowRankCuts

noncomputable section

structure BoostParameters where
  step : ℝ
  weakCalls : ℕ
  blockSize : ℕ
  blocks : ℕ

structure BoostState (Ω : Type*) where
  program : List (ScoreMove Ω)
  stopped : Bool

abbrev BoostRound (Ω Seed : Type*) (cfg : BoostParameters) :=
  Samples Seed cfg.weakCalls × Samples (Samples Ω cfg.blockSize) cfg.blocks

abbrev WeakSearch (Ω Seed : Type*) := (Ω → ℝ) → Seed → Ω → ℝ

variable {Ω Seed : Type*}

def boostCandidates (cfg : BoostParameters) (weak : WeakSearch Ω Seed)
    (g : Ω → ℝ) (draws : Samples Seed cfg.weakCalls) : List (ScoreMove Ω) :=
  .correctSign :: (sampleValues (weak g) cfg.weakCalls draws).map ScoreMove.weak

theorem boostCandidates_length (cfg : BoostParameters) (weak : WeakSearch Ω Seed)
    (g : Ω → ℝ) (draws : Samples Seed cfg.weakCalls) :
    (boostCandidates cfg weak g draws).length = cfg.weakCalls + 1 := by
  simp [boostCandidates, sampleValues_length]

def boostEstimate (cfg : BoostParameters) (g a : Ω → ℝ)
    (pool : Samples (Samples Ω cfg.blockSize) cfg.blocks) (move : ScoreMove Ω) : ℝ :=
  medianOfMeans (fun z => g z * move.direction a z) cfg.blockSize cfg.blocks pool

/-- Any direction meeting the validation threshold suffices for the update. -/
def boostSelection (cfg : BoostParameters) (weak : WeakSearch Ω Seed)
    (f : Ω → ℝ) (s : BoostState Ω) (d : BoostRound Ω Seed cfg) : Option (ScoreMove Ω) :=
  let a := evaluateScore cfg.step s.program
  let g := residual f a
  (boostCandidates cfg weak g d.1).find? (fun h => decide (2 * cfg.step ≤ boostEstimate cfg g a d.2 h))

def boostStep (cfg : BoostParameters) (weak : WeakSearch Ω Seed)
    (f : Ω → ℝ) (s : BoostState Ω) (d : BoostRound Ω Seed cfg) : BoostState Ω :=
  if s.stopped then s else
    match boostSelection cfg weak f s d with
    | none => ⟨s.program, true⟩
    | some move => ⟨move :: s.program, false⟩

def runAdaptive {State Draw : Type*} (step : State → Draw → State) :
    (rounds : ℕ) → State → Samples Draw rounds → State
  | 0, s, _ => s
  | n + 1, s, d => runAdaptive step n (step s d.1) d.2

def boostPredict (cfg : BoostParameters) (weak : WeakSearch Ω Seed) (f : Ω → ℝ)
    (rounds : ℕ) (draws : Samples (BoostRound Ω Seed cfg) rounds) : Ω → ℝ :=
  let s := runAdaptive (boostStep cfg weak f) rounds ⟨[], false⟩ draws
  signed ∘ evaluateScore cfg.step s.program

def boostValidationFails [Fintype Ω] (cfg : BoostParameters) (weak : WeakSearch Ω Seed)
    (f : Ω → ℝ) (s : BoostState Ω) (d : BoostRound Ω Seed cfg) : Prop :=
  let a := evaluateScore cfg.step s.program
  let g := residual f a
  ∃ h ∈ boostCandidates cfg weak g d.1,
    cfg.step / 4 < |boostEstimate cfg g a d.2 h - correlation g (h.direction a)|

def boostSearchFails [Fintype Ω] (cfg : BoostParameters) (weak : WeakSearch Ω Seed)
    (C : Set (Ω → ℝ)) (γ β : ℝ) (f : Ω → ℝ)
    (s : BoostState Ω) (draws : Samples Seed cfg.weakCalls) : Prop :=
  let g := residual f (evaluateScore cfg.step s.program)
  (∃ c ∈ C, γ ≤ correlation g c) ∧
    ∀ h ∈ sampleValues (weak g) cfg.weakCalls draws, correlation g h < β

def boostRoundFails [Fintype Ω] (cfg : BoostParameters) (weak : WeakSearch Ω Seed)
    (C : Set (Ω → ℝ)) (γ β : ℝ) (f : Ω → ℝ)
    (s : BoostState Ω) (d : BoostRound Ω Seed cfg) : Prop :=
  boostSearchFails cfg weak C γ β f s d.1 ∨ boostValidationFails cfg weak f s d

def BoostCorrect [Fintype Ω] (cfg : BoostParameters) (C : Set (Ω → ℝ)) (γ : ℝ)
    (f : Ω → ℝ) (p : List (ScoreMove Ω)) : Prop :=
  ∀ c ∈ C, signedError f (signed ∘ evaluateScore cfg.step p) ≤ signedError f c + 2 * γ

theorem boostCandidate_bounded (cfg : BoostParameters) (weak : WeakSearch Ω Seed)
    (hweak : ∀ g ω, IsBounded g → IsBounded (weak g ω))
    (g a : Ω → ℝ) (hg : IsBounded g) (draws : Samples Seed cfg.weakCalls)
    {h : ScoreMove Ω} (hh : h ∈ boostCandidates cfg weak g draws) :
    IsBounded (h.direction a) := by
  have hs (n : ℕ) (z : Samples Seed n) :
      ∀ f ∈ sampleValues (weak g) n z, IsBounded f := by
    induction n with
    | zero => simp [sampleValues]
    | succ n IH =>
      change ∀ f ∈ weak g z.1 :: sampleValues (weak g) n z.2, IsBounded f
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact hweak _ _ hg
      · exact IH z.2 f hf
  rcases List.mem_cons.mp hh with rfl | hh
  · exact signCorrection_bounded _
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hh
    exact hs _ draws f hf

theorem boostStep_sound [Fintype Ω] [Nonempty Ω] (cfg : BoostParameters) (weak : WeakSearch Ω Seed)
    (hweak : ∀ g ω, IsBounded g → IsBounded (weak g ω))
    (C : Set (Ω → ℝ)) (hC : ∀ c ∈ C, IsBounded c)
    (f : Ω → ℝ) (hf : IsBounded f) (s : BoostState Ω) (d : BoostRound Ω Seed cfg)
    {γ β : ℝ} (hη : 0 ≤ cfg.step) (hηγ : 9 * cfg.step / 4 ≤ γ) (hηβ : 9 * cfg.step / 4 ≤ β)
    (hst : s.stopped = false) (hgood : ¬ boostRoundFails cfg weak C γ β f s d) :
    let s' := boostStep cfg weak f s d
    (s'.stopped = true ∧ BoostCorrect cfg C γ f s'.program) ∨
      (s'.stopped = false ∧ squaredLoss f (evaluateScore cfg.step s'.program) ≤
        squaredLoss f (evaluateScore cfg.step s.program) - 3 * cfg.step ^ 2) := by
  let a := evaluateScore cfg.step s.program
  let g := residual f a
  let choices := boostCandidates cfg weak g d.1
  let estimate := boostEstimate cfg g a d.2
  have hv (h : ScoreMove Ω) (hh : h ∈ choices) :
      |estimate h - correlation g (h.direction a)| ≤ cfg.step / 4 :=
    le_of_not_gt (fun ha => hgood (Or.inr ⟨h, hh, ha⟩))
  have hh (h : ScoreMove Ω) (hh : h ∈ choices) :
      IsBounded (h.direction a) :=
    boostCandidate_bounded cfg weak hweak g a (residual_bounded hf (evaluateScore_bounded _ _)) d.1 hh
  cases he : boostSelection cfg weak f s d with
  | none =>
    simp only [boostStep, hst, Bool.false_eq_true, if_false, he]
    left
    refine ⟨True.intro, ?_⟩
    have hnone : choices.find? (fun h => decide (2 * cfg.step ≤ estimate h)) = none := he
    have hblocked (h : ScoreMove Ω) (hh : h ∈ choices) :
        ¬ (9 * cfg.step / 4 ≤ correlation g (h.direction a)) := by
      intro hedge
      have hreject := List.find?_eq_none.mp hnone h hh
      exact hreject (decide_eq_true (validation_passes_strong_direction (hv h hh) hedge))
    have hsign : correlation g (signCorrection a) ≤ γ := by
      have h := hblocked (.correctSign) (List.mem_cons_self)
      exact (le_of_lt (lt_of_not_ge h)).trans hηγ
    have hclass : ¬∃ c ∈ C, γ ≤ correlation g c := by
      intro hc
      apply hgood
      left
      refine ⟨hc, ?_⟩
      intro h hm
      have hmem : ScoreMove.weak h ∈ choices :=
        List.mem_cons_of_mem _ (List.mem_map_of_mem hm)
      exact lt_of_not_ge fun h' => hblocked _ hmem (hηβ.trans h')
    intro c hc
    exact excess_of_residual_certificate (hC c hc)
      (le_of_lt (lt_of_not_ge fun h => hclass ⟨c, hc, h⟩)) hsign
  | some h =>
    simp only [boostStep, hst, Bool.false_eq_true, if_false, he]
    right
    refine ⟨True.intro, ?_⟩
    have hsome : choices.find? (fun h => decide (2 * cfg.step ≤ estimate h)) = some h := he
    have hmem := List.mem_of_find?_eq_some hsome
    have ht := List.find?_some
      (p := fun m : ScoreMove Ω => decide (2 * cfg.step ≤ estimate m)) hsome
    have haccept : 2 * cfg.step ≤ estimate h := of_decide_eq_true ht
    exact squaredLoss_clippedUpdate hf (hh h hmem) hη
      (validation_accepts_soundly hη (hv h hmem) haccept)

theorem runAdaptive_of_stable {State Draw : Type*} (step : State → Draw → State) (s : State)
    (hs : ∀ d, step s d = s) (rounds : ℕ) (z : Samples Draw rounds) :
    runAdaptive step rounds s z = s := by
  induction rounds with
  | zero => rfl
  | succ n ih =>
    change runAdaptive step n (step s z.1) z.2 = s
    rw [hs, ih]

theorem boostRun_progress [Fintype Ω] [Nonempty Ω] (cfg : BoostParameters) (weak : WeakSearch Ω Seed)
    (hweak : ∀ g ω, IsBounded g → IsBounded (weak g ω))
    (C : Set (Ω → ℝ)) (hC : ∀ c ∈ C, IsBounded c)
    (f : Ω → ℝ) (hf : IsBounded f) {γ β : ℝ}
    (hη : 0 ≤ cfg.step) (hηγ : 9 * cfg.step / 4 ≤ γ) (hηβ : 9 * cfg.step / 4 ≤ β)
    (rounds : ℕ) (s : BoostState Ω) (z : Samples (BoostRound Ω Seed cfg) rounds)
    (hs : s.stopped = true → BoostCorrect cfg C γ f s.program)
    (hz : ¬ anyAdaptiveFailure (boostStep cfg weak f) (boostRoundFails cfg weak C γ β f) rounds s z) :
    let s' := runAdaptive (boostStep cfg weak f) rounds s z
    (s'.stopped = true ∧ BoostCorrect cfg C γ f s'.program) ∨
      (s'.stopped = false ∧ squaredLoss f (evaluateScore cfg.step s'.program) ≤
        squaredLoss f (evaluateScore cfg.step s.program) - (rounds : ℝ) * (3 * cfg.step ^ 2)) := by
  induction rounds generalizing s with
  | zero =>
    change (s.stopped = true ∧ BoostCorrect cfg C γ f s.program) ∨ _
    cases h : s.stopped
    · exact Or.inr ⟨h, by simp [runAdaptive]⟩
    · exact Or.inl ⟨rfl, hs h⟩
  | succ n ih =>
    let step := boostStep cfg weak f
    let bad := boostRoundFails cfg weak C γ β f
    let s₁ := step s z.1
    change ¬(bad s z.1 ∨ anyAdaptiveFailure step bad n s₁ z.2) at hz
    have hround : ¬bad s z.1 := fun h => hz (Or.inl h)
    have htail : ¬anyAdaptiveFailure step bad n s₁ z.2 := fun h => hz (Or.inr h)
    let final := runAdaptive step n s₁ z.2
    change (final.stopped = true ∧ BoostCorrect cfg C γ f final.program) ∨
      (final.stopped = false ∧ squaredLoss f (evaluateScore cfg.step final.program) ≤ _) 
    have hterminal (s : BoostState Ω) (hs : s.stopped = true) (zs : Samples (BoostRound Ω Seed cfg) n) :
        runAdaptive step n s zs = s :=
      runAdaptive_of_stable step s (fun _ => by simp [step, boostStep, hs]) n zs
    cases h : s.stopped
    · rcases boostStep_sound cfg weak hweak C hC f hf s z.1 hη hηγ hηβ h hround with h₁ | h₁
      · have he : final = s₁ := hterminal s₁ h₁.1 z.2
        rw [he]
        exact Or.inl h₁
      · have hnot : s₁.stopped = true → BoostCorrect cfg C γ f s₁.program := by
          rw [h₁.1]
          simp
        rcases ih s₁ z.2 hnot htail with h₂ | h₂
        · exact Or.inl h₂
        · refine Or.inr ⟨h₂.1, ?_⟩
          change squaredLoss f (evaluateScore cfg.step final.program) ≤ _
          push_cast
          linarith [h₁.2, h₂.2]
    · have hfix : s₁ = s := by simp [s₁, step, boostStep, h]
      have he : final = s := (hterminal s₁ (hfix.symm ▸ h) z.2).trans hfix
      rw [he]
      exact Or.inl ⟨h, hs h⟩

theorem boostPredict_correct_of_good [Fintype Ω] [Nonempty Ω] (cfg : BoostParameters)
    (weak : WeakSearch Ω Seed) (hweak : ∀ g ω, IsBounded g → IsBounded (weak g ω))
    (C : Set (Ω → ℝ)) (hC : ∀ c ∈ C, IsBounded c) (f : Ω → ℝ) (hf : IsBounded f)
    {γ β : ℝ} (hη : 0 < cfg.step) (hηγ : 9 * cfg.step / 4 ≤ γ) (hηβ : 9 * cfg.step / 4 ≤ β)
    (rounds : ℕ) (hr : 4 / cfg.step ^ 2 < (rounds : ℝ))
    (z : Samples (BoostRound Ω Seed cfg) rounds)
    (hz : ¬ anyAdaptiveFailure (boostStep cfg weak f) (boostRoundFails cfg weak C γ β f)
      rounds ⟨[], false⟩ z) :
    ∀ c ∈ C, signedError f (boostPredict cfg weak f rounds z) ≤ signedError f c + 2 * γ := by
  rcases boostRun_progress cfg weak hweak C hC f hf hη.le hηγ hηβ rounds ⟨[], false⟩ z
      (by simp) hz with h|h
  · exact h.2
  · have hstart := squaredLoss_zero_le_four hf
    have hnon := squaredLoss_nonneg f
      (evaluateScore cfg.step (runAdaptive (boostStep cfg weak f) rounds ⟨[], false⟩ z).program)
    have hh := (div_lt_iff₀ (show 0 < cfg.step ^ 2 by positivity)).mp hr
    have hdrop := h.2
    change _ ≤ squaredLoss f (fun _ => 0) - _ at hdrop
    exfalso
    linarith

end

end LeanPapers.LowRankCuts
