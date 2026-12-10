import LeanPapers.LowRankCuts.DNFGraphResource
import LeanPapers.LowRankCuts.RationalDNFAgnostic
import LeanPapers.LowRankCuts.RationalQueries

/-! Actual adaptive oracle queries of the rational DNF learner. The graph
and resulting variable orders are recomputed at each current residual. -/

namespace LeanPapers.LowRankCuts

private def dnfTrialOrder {n : ℕ} (bag : Fin (n+1) → Finset (Fin (n+1)))
    (draw : Fin (n+1) → Bool) : Equiv.Perm (Fin (n+1)) :=
  (executableBagOrder bag (Finset.univ.filter (fun v => draw v = true))).symm

private theorem rationalValidatedTrials_congr_queries {Ω Seed : Type*} {g g' : Ω → ℚ} (w w' : Seed → Ω → ℚ)
    (γ : ℚ) (a m b : ℕ) (t : Samples Seed a) (v : Samples (Samples Ω m) b)
    (hw : ∀ z ∈ sampleValues id a t, w z = w' z) (hg : ∀ x ∈ poolDraws m b v, g x = g' x) :
    rationalValidatedTrials w g γ a m b t v = rationalValidatedTrials w' g' γ a m b t v := by
  have hw' := sampleValues_congr_on w w' a t hw
  unfold rationalValidatedTrials rationalTrialChoice
  rw [hw']
  congr 1
  apply find?_congr_on
  intro h _
  have h : rationalTrialEstimate g h m b v = rationalTrialEstimate g' h m b v := by
    unfold rationalTrialEstimate
    apply rationalMedianOfMeans_congr_on
    intro x hx
    rw [hg x hx]
  rw [h]

noncomputable def rationalDNFScoreQueries {n rank a m b graphSamples : ℕ} (s r k : ℕ) (γ sweepε : ℚ)
    (f : Cube (Fin (n+1)) → ℚ)
    (z : EnergyTape (Fin (n+1)) graphSamples × EnergyTape (Fin (n+1)) graphSamples)
    (t : Samples ((Fin (n+1) → Bool) × RationalSweepSeed n rank sweepε) a)
    (pool : Samples (Samples (Cube (Fin (n+1))) m) b) : List (Cube (Fin (n+1))) :=
  let bag := rationalCommonDNFBags (n+1) s r k γ f z
  energyQueryTape z.1 z.2 ++ collectQueries (fun z =>
    rationalSpectralWeakQueries n rank sweepε (dnfTrialOrder bag z.1) z.2) a t ++ poolDraws m b pool

theorem rationalDNFScoreQueries_length {n rank a m b graphSamples : ℕ} (s r k : ℕ) (γ sweepε : ℚ)
    (f : Cube (Fin (n+1)) → ℚ)
    (z : EnergyTape (Fin (n+1)) graphSamples × EnergyTape (Fin (n+1)) graphSamples)
    (t : Samples ((Fin (n+1) → Bool) × RationalSweepSeed n rank sweepε) a)
    (pool : Samples (Samples (Cube (Fin (n+1))) m) b) :
    (rationalDNFScoreQueries s r k γ sweepε f z t pool).length =
      graphSamples*(4*(n+1)+8*(n+1)^2)+a*realWeakQueryCount n rank sweepε+m*b := by
  unfold rationalDNFScoreQueries
  simp only [List.length_append,energyQueryTape_length,Fintype.card_fin,poolDraws_length]
  let query (u : (Fin (n+1) → Bool) × RationalSweepSeed n rank sweepε) :=
    rationalSpectralWeakQueries n rank sweepε (dnfTrialOrder (rationalCommonDNFBags (n+1) s r k γ f z) u.1) u.2
  have he := collectQueries_length query (realWeakQueryCount n rank sweepε)
    (fun u => rationalSpectralWeakQueries_length n rank sweepε _ u.2) a t
  change graphSamples * (4*(n+1)+8*(n+1)^2) + (collectQueries query a t).length + b*m = _
  rw [he]
  ac_rfl

theorem rationalDNFScoreFromTapes_congr_on {n rank a m b graphSamples : ℕ} (s r k : ℕ)
    (γ sweepε δ : ℚ) {f g : Cube (Fin (n+1)) → ℚ}
    (z : EnergyTape (Fin (n+1)) graphSamples × EnergyTape (Fin (n+1)) graphSamples)
    (t : Samples ((Fin (n+1) → Bool) × RationalSweepSeed n rank sweepε) a)
    (pool : Samples (Samples (Cube (Fin (n+1))) m) b)
    (h : ∀ x ∈ rationalDNFScoreQueries s r k γ sweepε f z t pool, f x = g x) :
    rationalDNFScoreFromTapes s r k γ sweepε δ f z t pool = rationalDNFScoreFromTapes s r k γ sweepε δ g z t pool := by
  let bag := rationalCommonDNFBags (n+1) s r k γ f z
  let q (x : (Fin (n+1) → Bool) × RationalSweepSeed n rank sweepε) :=
    rationalSpectralWeakQueries n rank sweepε (dnfTrialOrder bag x.1) x.2
  have h' : ∀ x ∈ (energyQueryTape z.1 z.2 ++ (collectQueries q a t ++ poolDraws m b pool)), f x = g x := by
    intro x hx
    apply h x
    simpa only [rationalDNFScoreQueries,List.append_assoc] using hx
  have hbag : bag = rationalCommonDNFBags (n+1) s r k γ g z :=
    (rationalCommonDNFBags_queries (n+1) s r k γ z).2 f g (fun x hx => h' x (List.mem_append_left _ hx))
  unfold rationalDNFScoreFromTapes
  rw [← hbag]
  unfold rationalDNFWeakFromBags
  refine rationalValidatedTrials_congr_queries _ _ δ a m b t pool (fun seed hs => ?_) (fun x hx => ?_)
  · apply rationalSpectralWeak_congr_on
    intro x hx
    exact h' x (List.mem_append_right _ (List.mem_append_left _ (mem_collectQueries_of_seed q _ t hs hx)))
  · exact h' x (List.mem_append_right _ (List.mem_append_right _ hx))

section Adaptive

variable {State Draw Ω Seed : Type*}

/-- Accumulate the queries issued along the actual state trajectory. -/
def adaptiveQueryTape (step : State → Draw → State) (queries : State → Draw → List Ω) :
    (rounds : ℕ) → State → Samples Draw rounds → List Ω
  | 0, _, _ => []
  | n+1, s, draws => queries s draws.1 ++ adaptiveQueryTape step queries n (step s draws.1) draws.2

theorem adaptiveQueryTape_length (step : State → Draw → State) (queries : State → Draw → List Ω)
    (count : ℕ) (h : ∀ s d, (queries s d).length = count)
    (rounds : ℕ) (s : State) (draws : Samples Draw rounds) :
    (adaptiveQueryTape step queries rounds s draws).length = rounds*count := by
  induction rounds generalizing s with
  | zero => simp [adaptiveQueryTape]
  | succ n ih => simp [adaptiveQueryTape,h,ih,Nat.succ_mul,Nat.add_comm]

theorem runAdaptive_congr_on_adaptiveTape (step step' : State → Draw → State)
    (queries : State → Draw → List Ω) (P : Ω → Prop)
    (hlocal : ∀ s d, (∀ x ∈ queries s d, P x) → step s d = step' s d)
    (rounds : ℕ) (s : State) (draws : Samples Draw rounds)
    (h : ∀ x ∈ adaptiveQueryTape step queries rounds s draws, P x) :
    runAdaptive step rounds s draws = runAdaptive step' rounds s draws := by
  induction rounds generalizing s with
  | zero => rfl
  | succ n ih =>
    change runAdaptive step n (step s draws.1) draws.2 = runAdaptive step' n (step' s draws.1) draws.2
    have hl := hlocal s draws.1 (fun x hx => h x (List.mem_append_left _ hx))
    rw [← hl]
    exact ih _ _ (fun x hx => h x (List.mem_append_right _ hx))

def rationalAdaptiveBoostRoundQueries (cfg : RationalBoostParameters) (q : (Ω → ℚ) → Seed → List Ω)
    (f : Ω → ℚ) (s : RationalBoostState Ω) (d : RationalBoostRound Ω Seed cfg) : List Ω :=
  collectQueries (q (rationalResidual f (evaluateRationalScore cfg.step s.program))) cfg.weakCalls d.1 ++
    poolDraws cfg.blockSize cfg.blocks d.2

private theorem adaptiveBoostStep_congr_on (cfg : RationalBoostParameters) (weak : RationalWeakSearch Ω Seed)
    (q : (Ω → ℚ) → Seed → List Ω)
    (hweak : ∀ (g g' : Ω → ℚ) (seed : Seed), (∀ x ∈ q g seed, g x = g' x) → weak g seed = weak g' seed)
    {f f' : Ω → ℚ} (s : RationalBoostState Ω) (d : RationalBoostRound Ω Seed cfg)
    (h : ∀ x ∈ rationalAdaptiveBoostRoundQueries cfg q f s d, f x = f' x) :
    rationalBoostStep cfg weak f s d = rationalBoostStep cfg weak f' s d := by
  let a := evaluateRationalScore cfg.step s.program
  let g := rationalResidual f a
  let g' := rationalResidual f' a
  have hr (x : Ω) (hx : x ∈ rationalAdaptiveBoostRoundQueries cfg q f s d) : g x = g' x := by
    simp only [g,g',rationalResidual,h x hx]
  have hc : rationalBoostCandidates cfg weak g d.1 = rationalBoostCandidates cfg weak g' d.1 := by
    unfold rationalBoostCandidates
    rw [sampleValues_congr_on (weak g) (weak g') cfg.weakCalls d.1]
    intro seed hs
    apply hweak
    intro x hx
    exact hr x (List.mem_append_left _ (mem_collectQueries_of_seed (q g) _ d.1 hs hx))
  have hsel : rationalBoostSelection cfg weak f s d = rationalBoostSelection cfg weak f' s d := by
    change (rationalBoostCandidates cfg weak g d.1).find? (fun h =>
        decide (2*cfg.step ≤ rationalBoostEstimate cfg g a d.2 h)) =
      (rationalBoostCandidates cfg weak g' d.1).find? (fun h =>
        decide (2*cfg.step ≤ rationalBoostEstimate cfg g' a d.2 h))
    rw [hc]
    apply find?_congr_on
    intro move _
    have hE : rationalBoostEstimate cfg g a d.2 move = rationalBoostEstimate cfg g' a d.2 move := by
      unfold rationalBoostEstimate
      apply rationalMedianOfMeans_congr_on
      intro x hx
      rw [hr x (List.mem_append_right _ hx)]
    simp only [hE]
  simp only [rationalBoostStep,hsel]

def rationalAdaptiveBoostQueryTape (cfg : RationalBoostParameters) (weak : RationalWeakSearch Ω Seed)
    (q : (Ω → ℚ) → Seed → List Ω) (f : Ω → ℚ) (rounds : ℕ)
    (draws : Samples (RationalBoostRound Ω Seed cfg) rounds) : List Ω :=
  adaptiveQueryTape (rationalBoostStep cfg weak f) (rationalAdaptiveBoostRoundQueries cfg q f) rounds ⟨[],false⟩ draws

theorem rationalAdaptiveBoostPredict_congr_on (cfg : RationalBoostParameters) (weak : RationalWeakSearch Ω Seed)
    (q : (Ω → ℚ) → Seed → List Ω)
    (hweak : ∀ (g g' : Ω → ℚ) (seed : Seed), (∀ x ∈ q g seed, g x = g' x) → weak g seed = weak g' seed)
    {f f' : Ω → ℚ} (rounds : ℕ) (draws : Samples (RationalBoostRound Ω Seed cfg) rounds)
    (h : ∀ x ∈ rationalAdaptiveBoostQueryTape cfg weak q f rounds draws, f x = f' x) :
    rationalBoostPredict cfg weak f rounds draws = rationalBoostPredict cfg weak f' rounds draws := by
  have h' := runAdaptive_congr_on_adaptiveTape (rationalBoostStep cfg weak f) (rationalBoostStep cfg weak f')
    (rationalAdaptiveBoostRoundQueries cfg q f) (fun x => f x = f' x)
    (adaptiveBoostStep_congr_on cfg weak q hweak) rounds ⟨[],false⟩ draws h
  exact congrArg (fun s : RationalBoostState Ω => rationalSigned ∘ evaluateRationalScore cfg.step s.program) h'

theorem rationalAdaptiveBoostQueryTape_length (cfg : RationalBoostParameters) (weak : RationalWeakSearch Ω Seed)
    (q : (Ω → ℚ) → Seed → List Ω) (count : ℕ) (h : ∀ g z, (q g z).length = count)
    (f : Ω → ℚ) (rounds : ℕ) (draws : Samples (RationalBoostRound Ω Seed cfg) rounds) :
    (rationalAdaptiveBoostQueryTape cfg weak q f rounds draws).length =
      rounds*(cfg.weakCalls*count+cfg.blockSize*cfg.blocks) := by
  unfold rationalAdaptiveBoostQueryTape
  apply adaptiveQueryTape_length _ _ _ (fun s d => ?_)
  unfold rationalAdaptiveBoostRoundQueries
  rw [List.length_append,poolDraws_length,collectQueries_length _ _ (h _)]
  ac_rfl

end Adaptive

end LeanPapers.LowRankCuts
