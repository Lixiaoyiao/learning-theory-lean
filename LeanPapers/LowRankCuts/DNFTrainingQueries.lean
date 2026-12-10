import LeanPapers.LowRankCuts.DNFAdaptiveQueries
import LeanPapers.LowRankCuts.DNFQueryGrowth

/-! Query count and oracle dependence for the actual normalized DNF learner. -/

namespace LeanPapers.LowRankCuts

noncomputable abbrev rationalDNFWeakQueryTape (n s r k : ℕ) (γ : ℚ) (f : Cube (Fin (n+1)) → ℚ)
    (z : RationalDNFWeakSeed n s r k γ) : List (Cube (Fin (n+1))) :=
  rationalDNFScoreQueries s r k γ (8*(commonDNFHit k γ/rationalCommonDNFNorm s r k γ)) f z.1 z.2.1 z.2.2

noncomputable abbrev rationalDNFTrainingQueries (n s r k : ℕ) (ε : ℚ) (f : Cube (Fin (n+1)) → ℚ)
    (t : RationalDNFTrainingTape n s r k ε) : List (Cube (Fin (n+1))) :=
  let η := rationalDNFAgnosticStep s r k ε
  rationalAdaptiveBoostQueryTape (rationalLogarithmicBoostParameters η)
    (fun g z => rationalDNFScore n s r k (ε/8) g z.1 z.2.1 z.2.2)
    (rationalDNFWeakQueryTape n s r k (ε/8)) f (rationalBoostCap η) t

set_option maxHeartbeats 1000000 in
theorem rationalDNFTrainingQueries_congr_on (n s r k : ℕ) (ε : ℚ) {f g : Cube (Fin (n+1)) → ℚ}
    (t : RationalDNFTrainingTape n s r k ε) (h : ∀ x ∈ rationalDNFTrainingQueries n s r k ε f t, f x = g x) :
    rationalDNFPredict n s r k ε f t = rationalDNFPredict n s r k ε g t := by
  let η := rationalDNFAgnosticStep s r k ε
  let γ : ℚ := ε/8
  let σ := 8*(commonDNFHit k γ/rationalCommonDNFNorm s r k γ)
  let δ := rationalCommonDNFTrialScore s r k γ
  let weak : RationalWeakSearch (Cube (Fin (n+1))) (RationalDNFWeakSeed n s r k γ) :=
    fun g z => rationalDNFScore n s r k γ g z.1 z.2.1 z.2.2
  let q := rationalDNFWeakQueryTape n s r k γ
  have hw (g g' : Cube (Fin (n+1)) → ℚ) (z : RationalDNFWeakSeed n s r k γ)
      (hz : ∀ y ∈ q g z, g y = g' y) : weak g z = weak g' z :=
    rationalDNFScoreFromTapes_congr_on (n := n) (rank := rationalCommonDNFRank (n+1) s r k γ)
      (a := rationalDNFTrialCount s r k γ) (m := rationalBlockSamples (δ/2))
      (b := validationBlockCount (rationalDNFTrialCount s r k γ))
      (graphSamples := rationalCommonDNFGraphSamples (n+1) s r k γ) s r k γ σ δ z.1 z.2.1 z.2.2 hz
  exact rationalAdaptiveBoostPredict_congr_on (rationalLogarithmicBoostParameters η) weak q hw
    (rationalBoostCap η) t h

theorem rationalDNFTrainingQueries_length (n s r k : ℕ) {ε : ℚ} (hε : 0 < ε)
    (f : Cube (Fin (n+1)) → ℚ) (t : RationalDNFTrainingTape n s r k ε) :
    (rationalDNFTrainingQueries n s r k ε f t).length =
      dnfTrainingQueryCount r ⟨n+1,s,k,ε/8,by positivity⟩ := by
  let x : DNFResourceInput := ⟨n+1,s,k,ε/8,by positivity⟩
  let η := rationalDNFAgnosticStep s r k ε
  let cfg := rationalLogarithmicBoostParameters η
  let weak : RationalWeakSearch (Cube (Fin (n+1))) (RationalDNFWeakSeed n s r k (ε/8)) :=
    fun g z => rationalDNFScore n s r k (ε/8) g z.1 z.2.1 z.2.2
  let q := rationalDNFWeakQueryTape n s r k (ε/8)
  have h : ∀ g z, (q g z).length = dnfWeakQueryCount r x := by
    intro g z
    have hs := rationalDNFScoreQueries_length s r k (ε/8)
      (8*(commonDNFHit k (ε/8)/rationalCommonDNFNorm s r k (ε/8))) g z.1 z.2.1 z.2.2
    change (q g z).length = _ at hs
    unfold dnfWeakQueryCount dnfSweepAccuracy
    exact hs.trans (by simp only [x,Nat.add_sub_cancel])
  exact rationalAdaptiveBoostQueryTape_length cfg weak q (dnfWeakQueryCount r x) h f (rationalBoostCap η) t

theorem rationalDNFTrainingQueries_quasipolynomial (r : ℕ) : ∃ c : ℕ, ∀ n s k : ℕ, ∀ ε : ℚ, 0 < ε →
    ∀ (f : Cube (Fin (n+1)) → ℚ) (t : RationalDNFTrainingTape n s r k ε),
      (rationalDNFTrainingQueries n s r k ε f t).length ≤ 2^(c*(2*(rationalDNFLogPrecision (ε/8))^2 +
        4*(k+dnfWidthInputLog s+1)+rationalDyadicLogCap (((n+1:ℕ):ℚ)+1))) := by
  obtain ⟨c,hc⟩ := dnfTrainingQueryCount_quasipolynomial r
  refine ⟨c,fun n s k ε hε f t => ?_⟩
  rw [rationalDNFTrainingQueries_length n s r k hε f t]
  exact hc ⟨n+1,s,k,ε/8,by positivity⟩

end LeanPapers.LowRankCuts
