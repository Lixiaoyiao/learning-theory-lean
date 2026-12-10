import LeanPapers.LowRankCuts.SweepQueries

/-! An explicit finite membership-query tape for the whole exact-spectral learner. -/

namespace LeanPapers.LowRankCuts

noncomputable section

def realSpectralWeakQueries (n R : ℕ) (ε : ℝ) (order : Equiv.Perm (Fin (n + 1)))
    (seed : RealSweepSeed n R ε) : List (Cube (Fin (n + 1))) :=
  prefixQueryPoints order n (Nat.le_succ n) seed.1 ++
    poolDraws (blockSamples (realTerminalTolerance (realSweepTerminalDim n R ε) ε))
      (sweepConfidenceBlocks (realSweepTerminalDim n R ε)) seed.2

def realWeakQueryCount (n R : ℕ) (ε : ℝ) : ℕ :=
  let K := realSweepWidth (n + 1) R ε
  let d := realSweepTerminalDim n R ε
  n * (realPrefixBlocks n K * blockSamples (realCovTolerance K) * 2) +
    sweepConfidenceBlocks d * blockSamples (realTerminalTolerance d ε)

theorem realSpectralWeakQueries_length (n R : ℕ) (ε : ℝ)
    (order : Equiv.Perm (Fin (n + 1))) (seed : RealSweepSeed n R ε) :
    (realSpectralWeakQueries n R ε order seed).length = realWeakQueryCount n R ε := by
  unfold realSpectralWeakQueries realWeakQueryCount
  rw [List.length_append, prefixQueryPoints_length, poolDraws_length]

theorem realSpectralWeak_congr_on (n R : ℕ) (ε : ℝ) (order : Equiv.Perm (Fin (n + 1)))
    {g h : Cube (Fin (n + 1)) → ℝ} (seed : RealSweepSeed n R ε)
    (he : ∀ x ∈ realSpectralWeakQueries n R ε order seed, g x = h x) :
    realSpectralWeak n R ε order g seed = realSpectralWeak n R ε order h seed := by
  let K := realSweepWidth (n + 1) R ε
  let d := realSweepTerminalDim n R ε
  let m := blockSamples (realCovTolerance K)
  let b := realPrefixBlocks n K
  let t := blockSamples (realTerminalTolerance d ε)
  let s := sweepConfidenceBlocks d
  let run := generatedPrefixRun n K m b order
  have hbasis : (run g seed.1).basis = (run h seed.1).basis := by
    have hp := samplePrefix_basis_congr_on (K := K) order n (Nat.le_succ n) seed.1
      (fun x hx => he x (List.mem_append_left _ hx))
    change (samplePrefix (n + 1) K m b order g n (Nat.le_succ n) seed.1).basis =
      (samplePrefix (n + 1) K m b order h n (Nat.le_succ n) seed.1).basis at hp
    unfold run generatedPrefixRun
    simp only [hp]
  have hcoeff :
      terminalMedian g (run g seed.1).basis t s seed.2 =
        terminalMedian h (run h seed.1).basis t s seed.2 := by
    rw [hbasis]
    funext i
    unfold terminalMedian
    apply medianOfMeans_congr_on
    intro x hx
    rw [he x (List.mem_append_right _ hx)]
  funext x
  change finalizesPrefixSweep run t s g seed x = finalizesPrefixSweep run t s h seed x
  dsimp only [finalizesPrefixSweep]
  rw [hcoeff, hbasis]

section Boost

variable {Ω Seed : Type*}

def collectQueries (q : Seed → List Ω) : (a : ℕ) → Samples Seed a → List Ω
  | 0, _ => []
  | a + 1, draws => q draws.1 ++ collectQueries q a draws.2

theorem collectQueries_length (q : Seed → List Ω) (count : ℕ)
    (h : ∀ s, (q s).length = count) (a : ℕ) (z : Samples Seed a) :
    (collectQueries q a z).length = a * count := by
  induction a with
  | zero => simp [collectQueries]
  | succ a ih =>
    change (q z.1 ++ collectQueries q a z.2).length = _
    rw [List.length_append, h, ih, Nat.succ_mul, Nat.add_comm]

theorem mem_collectQueries_of_seed (q : Seed → List Ω) (a : ℕ) (z : Samples Seed a)
    {s : Seed} (hs : s ∈ sampleValues id a z) {x : Ω} (hx : x ∈ q s) :
    x ∈ collectQueries q a z := by
  induction a with
  | zero => simp [sampleValues] at hs
  | succ a ih =>
    change s ∈ z.1 :: sampleValues id a z.2 at hs
    change x ∈ q z.1 ++ collectQueries q a z.2
    rcases List.mem_cons.mp hs with rfl | hh
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (ih z.2 hh)

def boostRoundQueries (cfg : BoostParameters) (q : Seed → List Ω)
    (d : BoostRound Ω Seed cfg) : List Ω :=
  collectQueries q cfg.weakCalls d.1 ++ poolDraws cfg.blockSize cfg.blocks d.2

def boostQueryTape (cfg : BoostParameters) (q : Seed → List Ω) (rounds : ℕ)
    (draws : Samples (BoostRound Ω Seed cfg) rounds) : List Ω :=
  collectQueries (boostRoundQueries cfg q) rounds draws

theorem boostQueryTape_length (cfg : BoostParameters) (q : Seed → List Ω) (count : ℕ)
    (h : ∀ s, (q s).length = count) (rounds : ℕ) (draws : Samples (BoostRound Ω Seed cfg) rounds) :
    (boostQueryTape cfg q rounds draws).length =
      rounds * (cfg.weakCalls * count + cfg.blocks * cfg.blockSize) := by
  apply collectQueries_length
  intro d
  unfold boostRoundQueries
  rw [List.length_append, collectQueries_length q count h, poolDraws_length]

theorem find?_congr_on {A : Type*} (f g : A → Bool) (l : List A)
    (h : ∀ x ∈ l, f x = g x) : l.find? f = l.find? g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.find?_cons, h x List.mem_cons_self]
    rw [ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem boostSelection_congr_on (cfg : BoostParameters) (weak : WeakSearch Ω Seed)
    (q : Seed → List Ω)
    (hweak : ∀ (g g' : Ω → ℝ) (seed : Seed), (∀ x ∈ q seed, g x = g' x) →
      weak g seed = weak g' seed)
    {f f' : Ω → ℝ} (state : BoostState Ω) (d : BoostRound Ω Seed cfg)
    (h : ∀ x ∈ boostRoundQueries cfg q d, f x = f' x) :
    boostSelection cfg weak f state d = boostSelection cfg weak f' state d := by
  let a := evaluateScore cfg.step state.program
  let g := residual f a
  let g' := residual f' a
  have hr (x : Ω) (hx : x ∈ boostRoundQueries cfg q d) : g x = g' x := by
    simp only [g, g', residual, h x hx]
  have hc : boostCandidates cfg weak g d.1 = boostCandidates cfg weak g' d.1 := by
    unfold boostCandidates
    rw [sampleValues_congr_on (weak g) (weak g') cfg.weakCalls d.1]
    intro seed hs
    apply hweak
    intro x hx
    exact hr x (List.mem_append_left _ (mem_collectQueries_of_seed q _ d.1 hs hx))
  change (boostCandidates cfg weak g d.1).find? (fun h =>
      decide (2 * cfg.step ≤ boostEstimate cfg g a d.2 h)) =
    (boostCandidates cfg weak g' d.1).find? (fun h =>
      decide (2 * cfg.step ≤ boostEstimate cfg g' a d.2 h))
  rw [hc]
  apply find?_congr_on
  intro move _
  have hv : boostEstimate cfg g a d.2 move = boostEstimate cfg g' a d.2 move := by
    unfold boostEstimate
    apply medianOfMeans_congr_on
    intro x hx
    rw [hr x (List.mem_append_right _ hx)]
  simp only [hv]

private theorem boostStep_congr_on (cfg : BoostParameters) (weak : WeakSearch Ω Seed)
    (q : Seed → List Ω)
    (hweak : ∀ (g g' : Ω → ℝ) (seed : Seed), (∀ x ∈ q seed, g x = g' x) →
      weak g seed = weak g' seed)
    {f f' : Ω → ℝ} (state : BoostState Ω) (d : BoostRound Ω Seed cfg)
    (h : ∀ x ∈ boostRoundQueries cfg q d, f x = f' x) :
    boostStep cfg weak f state d = boostStep cfg weak f' state d := by
  simp only [boostStep, boostSelection_congr_on cfg weak q hweak state d h]

theorem boostPredict_congr_on (cfg : BoostParameters) (weak : WeakSearch Ω Seed)
    (q : Seed → List Ω)
    (hweak : ∀ (g g' : Ω → ℝ) (seed : Seed), (∀ x ∈ q seed, g x = g' x) →
      weak g seed = weak g' seed)
    {f f' : Ω → ℝ} (rounds : ℕ) (draws : Samples (BoostRound Ω Seed cfg) rounds)
    (h : ∀ x ∈ boostQueryTape cfg q rounds draws, f x = f' x) :
    boostPredict cfg weak f rounds draws = boostPredict cfg weak f' rounds draws := by
  have aux (state : BoostState Ω) :
      runAdaptive (boostStep cfg weak f) rounds state draws =
        runAdaptive (boostStep cfg weak f') rounds state draws := by
    induction rounds generalizing state with
    | zero => rfl
    | succ n ih =>
      change runAdaptive (boostStep cfg weak f) n (boostStep cfg weak f state draws.1) draws.2 =
        runAdaptive (boostStep cfg weak f') n (boostStep cfg weak f' state draws.1) draws.2
      have he : boostStep cfg weak f state draws.1 = boostStep cfg weak f' state draws.1 :=
        boostStep_congr_on cfg weak q hweak state draws.1
          (fun x hx => h x (List.mem_append_left _ hx))
      rw [he]
      exact ih draws.2 (fun x hx => h x (List.mem_append_right _ hx)) _
  unfold boostPredict
  rw [aux ⟨[], false⟩]

end Boost

/-- All target queries may be issued at the points of this tape before the
real exact-spectral computation begins. Repeated points are counted. -/
def realSpectralQueries (n R : ℕ) (ε : ℝ) (order : Equiv.Perm (Fin (n + 1)))
    (draws : Samples (BoostRound (Cube (Fin (n + 1))) (RealSweepSeed n R ε)
      (logarithmicBoostParameters (agnosticBoostStep ε))) (boostCap (agnosticBoostStep ε))) :
    List (Cube (Fin (n + 1))) :=
  boostQueryTape (logarithmicBoostParameters (agnosticBoostStep ε))
    (realSpectralWeakQueries n R ε order) (boostCap (agnosticBoostStep ε)) draws

theorem realSpectralQueries_length (n R : ℕ) (ε : ℝ) (order : Equiv.Perm (Fin (n + 1)))
    (draws : Samples (BoostRound (Cube (Fin (n + 1))) (RealSweepSeed n R ε)
      (logarithmicBoostParameters (agnosticBoostStep ε))) (boostCap (agnosticBoostStep ε))) :
    let cfg := logarithmicBoostParameters (agnosticBoostStep ε)
    (realSpectralQueries n R ε order draws).length = boostCap (agnosticBoostStep ε) *
      (cfg.weakCalls * realWeakQueryCount n R ε + cfg.blocks * cfg.blockSize) := by
  exact boostQueryTape_length _ _ _ (realSpectralWeakQueries_length n R ε order) _ draws

theorem realSpectralPredict_congr_on (n R : ℕ) (ε : ℝ) (order : Equiv.Perm (Fin (n + 1)))
    (draws : Samples (BoostRound (Cube (Fin (n + 1))) (RealSweepSeed n R ε)
      (logarithmicBoostParameters (agnosticBoostStep ε))) (boostCap (agnosticBoostStep ε)))
    {f f' : Cube (Fin (n + 1)) → ℝ}
    (h : ∀ x ∈ realSpectralQueries n R ε order draws, f x = f' x) :
    realSpectralPredict n R ε order f draws = realSpectralPredict n R ε order f' draws :=
  boostPredict_congr_on _ _ (realSpectralWeakQueries n R ε order)
    (fun _ _ seed => realSpectralWeak_congr_on n R ε order seed) _ draws h

end
end LeanPapers.LowRankCuts
