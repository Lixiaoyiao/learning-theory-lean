import LeanPapers.LowRankCuts.RationalLearner
import LeanPapers.LowRankCuts.LearnerQueries

/-! The rational routine uses only labels at its prescribed tape positions. -/

namespace LeanPapers.LowRankCuts

theorem rationalMedianOfMeans_congr_on {X : Type*} (f g : X → ℚ) (m b : ℕ) (z : Samples (Samples X m) b)
    (h : ∀ x ∈ poolDraws m b z, f x = g x) :
    rationalMedianOfMeans f m b z = rationalMedianOfMeans g m b z := by
  have he : (rationalMedianOfMeans f m b z : ℝ) = (rationalMedianOfMeans g m b z : ℝ) := by
    rw [rationalMedianOfMeans_cast, rationalMedianOfMeans_cast]
    exact medianOfMeans_congr_on _ _ _ _ _ (fun x hx => congrArg (Rat.cast : ℚ → ℝ) (h x hx))
  exact_mod_cast he

theorem rationalStageCovariance_congr_on {n j d m b : ℕ} (order : Equiv.Perm (Fin n)) (hj : j < n)
    {g h : Cube (Fin n) → ℚ} (p : PrefixChain j d) (z : CutPool n (j + 1) m b)
    (he : ∀ x ∈ covarianceQueryPoints order hj z, g x = h x) :
    rationalStageCovariance order hj g p z = rationalStageCovariance order hj h p z := by
  ext i j
  unfold rationalStageCovariance
  apply rationalMedianOfMeans_congr_on
  intro t ht
  have h₁ := he (cutView order (_ + 1) hj (t.2.1, t.1))
    (List.mem_flatMap.mpr ⟨t, ht, by simp⟩)
  have h₂ := he (cutView order (_ + 1) hj (t.2.2, t.1))
    (List.mem_flatMap.mpr ⟨t, ht, by simp⟩)
  simp only [rationalSymmetricSuffix, Function.comp_apply, h₁, h₂]

theorem sampleRationalPrefix_congr_on {n K m b : ℕ} (order : Equiv.Perm (Fin n))
    {g h : Cube (Fin n) → ℚ} (j : ℕ) (hj : j ≤ n) (z : PrefixTape n m b j)
    (hquery : ∀ x ∈ prefixQueryPoints order j hj z, g x = h x) :
    sampleRationalPrefix n K m b order g j hj z = sampleRationalPrefix n K m b order h j hj z := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hjs : j < n := by omega
    let p := sampleRationalPrefix n K m b order h j (by omega) z.1
    have hp : sampleRationalPrefix n K m b order g j (by omega) z.1 = p :=
      ih (by omega) z.1 (fun x hx => hquery x (List.mem_append_left _ hx))
    simp only [sampleRationalPrefix, hp]
    rw [rationalStageCovariance_congr_on order hjs p z.2 (fun x hx => hquery x (List.mem_append_right _ hx))]

def rationalSpectralWeakQueries (n R : ℕ) (ε : ℚ) (order : Equiv.Perm (Fin (n + 1)))
    (seed : RationalSweepSeed n R ε) : List (Cube (Fin (n + 1))) :=
  prefixQueryPoints order n (Nat.le_succ n) seed.1 ++
    poolDraws (rationalBlockSamples (rationalTerminalTolerance (rationalSweepTerminalDim n R ε) ε))
      (sweepConfidenceBlocks (rationalSweepTerminalDim n R ε)) seed.2

theorem rationalSpectralWeakQueries_length (n R : ℕ) (ε : ℚ) (order : Equiv.Perm (Fin (n + 1)))
    (seed : RationalSweepSeed n R ε) :
    (rationalSpectralWeakQueries n R ε order seed).length = realWeakQueryCount n R (ε : ℝ) := by
  unfold rationalSpectralWeakQueries realWeakQueryCount
  rw [List.length_append, prefixQueryPoints_length, poolDraws_length]
  simp only [rationalBlockSamples_eq, rationalTerminalTolerance_cast, rationalCovTolerance_cast,
    rationalSweepTerminalDim, realSweepTerminalDim, rationalSweepWidth_eq]

theorem rationalSpectralWeak_congr_on (n R : ℕ) (ε : ℚ) (order : Equiv.Perm (Fin (n + 1)))
    {g h : Cube (Fin (n + 1)) → ℚ} (seed : RationalSweepSeed n R ε)
    (he : ∀ x ∈ rationalSpectralWeakQueries n R ε order seed, g x = h x) :
    rationalSpectralWeak n R ε order g seed = rationalSpectralWeak n R ε order h seed := by
  let K := rationalSweepWidth (n + 1) R ε
  have hp := sampleRationalPrefix_congr_on (K := K) order n (Nat.le_succ n) seed.1
    (fun x hx => he x (List.mem_append_left _ hx))
  unfold rationalSpectralWeak
  dsimp only [rationalTerminalFinalize]
  rw [hp]
  have hc : ∀ i, rationalMedianOfMeans (fun x => g x * rationalTerminalBasis order
      (sampleRationalPrefix (n + 1) K _ _ order h n (Nat.le_succ n) seed.1) i x) _ _ seed.2 =
      rationalMedianOfMeans (fun x => h x * rationalTerminalBasis order
      (sampleRationalPrefix (n + 1) K _ _ order h n (Nat.le_succ n) seed.1) i x) _ _ seed.2 := by
    intro i
    apply rationalMedianOfMeans_congr_on
    intro x hx
    rw [he x (List.mem_append_right _ hx)]
  simp only [hc]
  rfl

section Boost

variable {Ω Seed : Type*}

def rationalBoostRoundQueries (cfg : RationalBoostParameters) (q : Seed → List Ω)
    (d : RationalBoostRound Ω Seed cfg) : List Ω :=
  collectQueries q cfg.weakCalls d.1 ++ poolDraws cfg.blockSize cfg.blocks d.2

def rationalBoostQueryTape (cfg : RationalBoostParameters) (q : Seed → List Ω) (rounds : ℕ)
    (draws : Samples (RationalBoostRound Ω Seed cfg) rounds) : List Ω :=
  collectQueries (rationalBoostRoundQueries cfg q) rounds draws

private theorem rationalBoostSelection_congr_on (cfg : RationalBoostParameters) (weak : RationalWeakSearch Ω Seed)
    (q : Seed → List Ω)
    (hweak : ∀ (g g' : Ω → ℚ) (seed : Seed), (∀ x ∈ q seed, g x = g' x) →
      weak g seed = weak g' seed)
    {f f' : Ω → ℚ} (state : RationalBoostState Ω) (d : RationalBoostRound Ω Seed cfg)
    (h : ∀ x ∈ rationalBoostRoundQueries cfg q d, f x = f' x) :
    rationalBoostSelection cfg weak f state d = rationalBoostSelection cfg weak f' state d := by
  let a := evaluateRationalScore cfg.step state.program
  let g := rationalResidual f a
  let g' := rationalResidual f' a
  have hr (x : Ω) (hx : x ∈ rationalBoostRoundQueries cfg q d) : g x = g' x := by
    simp only [g, g', rationalResidual, h x hx]
  have hc : rationalBoostCandidates cfg weak g d.1 = rationalBoostCandidates cfg weak g' d.1 := by
    unfold rationalBoostCandidates
    rw [sampleValues_congr_on (weak g) (weak g') cfg.weakCalls d.1]
    intro seed hs
    apply hweak
    intro x hx
    exact hr x (List.mem_append_left _ (mem_collectQueries_of_seed q _ d.1 hs hx))
  change (rationalBoostCandidates cfg weak g d.1).find? (fun h =>
      decide (2 * cfg.step ≤ rationalBoostEstimate cfg g a d.2 h)) =
    (rationalBoostCandidates cfg weak g' d.1).find? (fun h =>
      decide (2 * cfg.step ≤ rationalBoostEstimate cfg g' a d.2 h))
  rw [hc]
  apply find?_congr_on
  intro move _
  have hv : rationalBoostEstimate cfg g a d.2 move = rationalBoostEstimate cfg g' a d.2 move := by
    unfold rationalBoostEstimate
    apply rationalMedianOfMeans_congr_on
    intro x hx
    rw [hr x (List.mem_append_right _ hx)]
  simp only [hv]

private theorem rationalBoostStep_congr_on (cfg : RationalBoostParameters) (weak : RationalWeakSearch Ω Seed)
    (q : Seed → List Ω)
    (hweak : ∀ (g g' : Ω → ℚ) (seed : Seed), (∀ x ∈ q seed, g x = g' x) →
      weak g seed = weak g' seed)
    {f f' : Ω → ℚ} (state : RationalBoostState Ω) (d : RationalBoostRound Ω Seed cfg)
    (h : ∀ x ∈ rationalBoostRoundQueries cfg q d, f x = f' x) :
    rationalBoostStep cfg weak f state d = rationalBoostStep cfg weak f' state d := by
  simp only [rationalBoostStep, rationalBoostSelection_congr_on cfg weak q hweak state d h]

theorem runAdaptive_congr_on_tape {State Draw X : Type*} (step step' : State → Draw → State)
    (queries : Draw → List X) (P : X → Prop)
    (hlocal : ∀ s d, (∀ x ∈ queries d, P x) → step s d = step' s d)
    (rounds : ℕ) (draws : Samples Draw rounds) (s : State)
    (h : ∀ x ∈ collectQueries queries rounds draws, P x) :
    runAdaptive step rounds s draws = runAdaptive step' rounds s draws := by
  induction rounds generalizing s with
  | zero => rfl
  | succ n ih =>
    change runAdaptive step n (step s draws.1) draws.2 =
      runAdaptive step' n (step' s draws.1) draws.2
    rw [hlocal s draws.1 (fun x hx => h x (List.mem_append_left _ hx))]
    exact ih draws.2 _ (fun x hx => h x (List.mem_append_right _ hx))

theorem rationalBoostPredict_congr_on (cfg : RationalBoostParameters) (weak : RationalWeakSearch Ω Seed)
    (q : Seed → List Ω)
    (hweak : ∀ (g g' : Ω → ℚ) (seed : Seed), (∀ x ∈ q seed, g x = g' x) →
      weak g seed = weak g' seed)
    {f f' : Ω → ℚ} (rounds : ℕ) (draws : Samples (RationalBoostRound Ω Seed cfg) rounds)
    (h : ∀ x ∈ rationalBoostQueryTape cfg q rounds draws, f x = f' x) :
    rationalBoostPredict cfg weak f rounds draws = rationalBoostPredict cfg weak f' rounds draws := by
  have aux := runAdaptive_congr_on_tape (rationalBoostStep cfg weak f) (rationalBoostStep cfg weak f')
    (rationalBoostRoundQueries cfg q) (fun x => f x = f' x)
    (rationalBoostStep_congr_on cfg weak q hweak) rounds draws ⟨[], false⟩ h
  exact congrArg (fun s : RationalBoostState Ω => rationalSigned ∘ evaluateRationalScore cfg.step s.program)
    aux

end Boost

def rationalSpectralQueries (n R : ℕ) (ε : ℚ) (order : Equiv.Perm (Fin (n + 1)))
    (cfg : RationalBoostParameters) (rounds : ℕ)
    (draws : Samples (RationalBoostRound (Cube (Fin (n + 1))) (RationalSweepSeed n R ε) cfg) rounds) :
    List (Cube (Fin (n + 1))) :=
  rationalBoostQueryTape cfg (rationalSpectralWeakQueries n R ε order) rounds draws

theorem rationalSpectralQueries_length (n R : ℕ) (ε : ℚ) (order : Equiv.Perm (Fin (n + 1)))
    (cfg : RationalBoostParameters) (rounds : ℕ)
    (draws : Samples (RationalBoostRound (Cube (Fin (n + 1))) (RationalSweepSeed n R ε) cfg) rounds) :
    (rationalSpectralQueries n R ε order cfg rounds draws).length = rounds *
      (cfg.weakCalls * realWeakQueryCount n R (ε : ℝ) + cfg.blocks * cfg.blockSize) := by
  unfold rationalSpectralQueries rationalBoostQueryTape
  apply collectQueries_length
  intro d
  unfold rationalBoostRoundQueries
  rw [List.length_append, collectQueries_length _ _ (rationalSpectralWeakQueries_length n R ε order),
    poolDraws_length]

theorem rationalSpectralPredict_congr_on (n R : ℕ) (ε : ℚ) (order : Equiv.Perm (Fin (n + 1)))
    (cfg : RationalBoostParameters) (rounds : ℕ)
    (draws : Samples (RationalBoostRound (Cube (Fin (n + 1))) (RationalSweepSeed n R ε) cfg) rounds)
    {f f' : Cube (Fin (n + 1)) → ℚ}
    (h : ∀ x ∈ rationalSpectralQueries n R ε order cfg rounds draws, f x = f' x) :
    rationalSpectralPredict n R ε order f cfg rounds draws =
      rationalSpectralPredict n R ε order f' cfg rounds draws :=
  rationalBoostPredict_congr_on cfg _ (rationalSpectralWeakQueries n R ε order)
    (fun _ _ seed => rationalSpectralWeak_congr_on n R ε order seed) rounds draws h

def readLabelTable {X : Type*} [DecidableEq X] (labels : List (X × ℚ)) (x : X) : ℚ :=
  ((labels.find? fun p => decide (p.1 = x)).map Prod.snd).getD 0

theorem readLabelTable_prefetch {X : Type*} [DecidableEq X] (points : List X) (f : X → ℚ)
    (x : X) (hx : x ∈ points) :
    readLabelTable (points.map fun p => (p, f p)) x = f x := by
  induction points with
  | nil => simp at hx
  | cons p l ih =>
    by_cases h : p = x
    · subst p
      simp [readLabelTable]
    · rw [List.mem_cons] at hx
      have ht : x ∈ l := hx.resolve_left (Ne.symm h)
      simpa [readLabelTable, List.find?_cons, h] using ih ht

def rationalPredictPrefetched (n R : ℕ) (ε : ℚ) (order : Equiv.Perm (Fin (n + 1)))
    (f : Cube (Fin (n + 1)) → ℚ) (cfg : RationalBoostParameters) (rounds : ℕ)
    (draws : Samples (RationalBoostRound (Cube (Fin (n + 1))) (RationalSweepSeed n R ε) cfg) rounds) :
    Cube (Fin (n + 1)) → ℚ :=
  let points := rationalSpectralQueries n R ε order cfg rounds draws
  let labels := points.map fun p => (p, f p)
  rationalSpectralPredict n R ε order (readLabelTable labels) cfg rounds draws

theorem rationalPredictPrefetched_eq (n R : ℕ) (ε : ℚ) (order : Equiv.Perm (Fin (n + 1)))
    (f : Cube (Fin (n + 1)) → ℚ) (cfg : RationalBoostParameters) (rounds : ℕ)
    (draws : Samples (RationalBoostRound (Cube (Fin (n + 1))) (RationalSweepSeed n R ε) cfg) rounds) :
    rationalPredictPrefetched n R ε order f cfg rounds draws = rationalSpectralPredict n R ε order f cfg rounds draws := by
  apply rationalSpectralPredict_congr_on
  intro x hx
  exact readLabelTable_prefetch _ _ x hx

end LeanPapers.LowRankCuts
