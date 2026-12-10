import LeanPapers.LowRankCuts.CommonDNFTrialParameters

/-! The common center experiment and actual validated weak score. -/

namespace LeanPapers.LowRankCuts
open scoped BigOperators Classical
open LeanPapers.DirectSums.Risk (Law)

/-- Propose a score by drawing centers and running the rational spectral
search in the resulting full-variable order. The bag data and all
numeric schedules are inputs to this executable function. -/
def rationalDNFWeakFromBags {n rank a m b : ℕ} (sweepε validationEdge : ℚ)
    (f : Cube (Fin (n+1)) → ℚ) (bag : Fin (n+1) → Finset (Fin (n+1)))
    (trials : Samples ((Fin (n+1) → Bool) × RationalSweepSeed n rank sweepε) a)
    (pool : Samples (Samples (Cube (Fin (n+1))) m) b) : Cube (Fin (n+1)) → ℚ :=
  rationalValidatedTrials (fun z : (Fin (n+1) → Bool) × RationalSweepSeed n rank sweepε =>
    rationalSpectralWeak n rank sweepε
      (executableBagOrder bag (Finset.univ.filter (fun v => z.1 v = true))).symm f z.2)
    f validationEdge a m b trials pool

noncomputable section

abbrev CommonDNFTrialSeed (n s r k : ℕ) (γ : ℚ) :=
  (Fin (n+1) → Bool) × RationalSweepSeed n (commonDNFRank (n+1) s r k γ)
    (8*(commonDNFHit k γ/commonDNFNorm s r k γ))

abbrev CommonDNFTrialTape (n s r k : ℕ) (γ : ℚ) :=
  Samples (CommonDNFTrialSeed n s r k γ) (commonDNFTrialCount s r k γ)

abbrev CommonDNFValidationTape (n s r k : ℕ) (γ : ℚ) :=
  Samples (Samples (Cube (Fin (n+1))) (commonDNFValidationSamples s r k γ))
    (commonDNFValidationBlocks s r k γ)

def commonDNFTrialLaw (n s r k : ℕ) (γ : ℚ) : Law (CommonDNFTrialTape n s r k γ) :=
  let q := commonDNFCenterRate s r k γ
  let hq := commonDNFCenterRate_budgets s r k γ
  sampleLaw ((Law.pi (fun _ : Fin (n+1) => dnfCenterLaw q hq.1.le hq.2.1)).prod
    (trialUniformLaw (RationalSweepSeed n (commonDNFRank (n+1) s r k γ)
      (8*(commonDNFHit k γ/commonDNFNorm s r k γ))))) (commonDNFTrialCount s r k γ)

def commonDNFWeakScore (n s r k : ℕ) (γ : ℚ) (f : Cube (Fin (n+1)) → ℚ)
    (bag : Fin (n+1) → Finset (Fin (n+1))) (t : CommonDNFTrialTape n s r k γ)
    (pool : CommonDNFValidationTape n s r k γ) : Cube (Fin (n+1)) → ℚ :=
  rationalDNFWeakFromBags (8*(commonDNFHit k γ/commonDNFNorm s r k γ))
    (commonDNFTrialScore s r k γ) f bag t pool

set_option maxHeartbeats 1800000 in
/-- The complete validated search, on the graph computed from the actual
tapes, has constant success probability for the original comparator class
on the event that all graph estimates meet their common tolerance. -/
theorem commonDNFWeakScore_failure_quarter {n s r k samples : ℕ} (hr : 0 < r) (γ : ℚ)
    (hγ : 0 < (γ:ℝ)) (hγ₁ : (γ:ℝ) ≤ 1/16)
    (f : Cube (Fin (n+1)) → ℚ) (hf : IsBounded (realCast f))
    (c : Cube (Fin (n+1)) → ℝ) (hc : c ∈ boundedReadClass (n+1) s r k)
    (hedge : (γ:ℝ) ≤ correlation (realCast f) c)
    (z w : EnergyTape (Fin (n+1)) samples) :
    let α := commonDNFNoise s r k γ
    let τ := commonDNFThreshold s r k γ
    let η := commonDNFPrecision (n+1) s r k γ
    let g := realCast f
    let bag := observedClosedBag g z w η τ
    (∀ i, |vertexEstimate g z i - vertexEnergy α g i| ≤ η) →
    (∀ i j, |pairEstimate g w i j - pairEnergy (α^2) g i j| ≤ η) →
    ((commonDNFTrialLaw n s r k γ).prod (trialUniformLaw (CommonDNFValidationTape n s r k γ))).expect
      (indicator (fun p => correlation g (realCast (commonDNFWeakScore n s r k γ f bag p.1 p.2)) <
        (commonDNFTrialScore s r k γ:ℝ)/2)) ≤ 1/4 := by
  let α := commonDNFNoise s r k γ
  let τ := commonDNFThreshold s r k γ
  let η := commonDNFPrecision (n+1) s r k γ
  let g := realCast f
  let bag := observedClosedBag g z w η τ
  let adj := observePair (graphUpper g z η) (graphLower g w η) τ
  let d := commonDNFBagDegree s r k γ
  let q := commonDNFCenterRate s r k γ
  let K := commonDNFComponentCap (n+1) s r k γ
  let hit := commonDNFHit k γ
  let norm := commonDNFNorm s r k γ
  let δ := commonDNFTrialScore s r k γ
  let a := commonDNFTrialCount s r k γ
  let m := commonDNFValidationSamples s r k γ
  let b := commonDNFValidationBlocks s r k γ
  dsimp only
  intro hz hw
  obtain ⟨t,ht,C,head,hh,hread,rfl⟩ := hc
  let e := headTailLayout head
  let tail := fun i => tailConjunction head (C i)
  let U := activeHeadTerms head C
  have hrc := tailConjunction_read head C hread
  have hcorr := hedge
  rw [correlation_headTail head] at hcorr
  simp_rw [headTail_dnfSign] at hcorr
  have hfiber := commonDNFGraph_goodFiber hr e (by simpa only [Fintype.card_fin] using ht)
    (by simpa only [Fintype.card_coe] using hh) hγ hγ₁ tail U hrc g hf hcorr z w hz hw
  obtain ⟨h,hhit⟩ := hfiber
  have hdeg := commonDNFObservedDegree (s := s) (r := r) (k := k) hγ g z w hz hw
  have hbag (v : Fin (n+1)) : Fintype.card {u // bagIntersects bag v u} ≤ d :=
    observedBagIntersection_degree g z w η τ _ hdeg v
  have hself (v : Fin (n+1)) : v ∈ bag v := Finset.mem_insert_self _ _
  have hneighbor (u v : Fin (n+1)) (hEdge : adj u v) : v ∈ bag u := by
    apply Finset.mem_insert.mpr
    by_cases he : v = u
    · exact Or.inl he
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨he,Finset.mem_univ _⟩,hEdge⟩)
  have hq := commonDNFCenterRate_budgets s r k γ
  have hK := commonDNFComponentCap_budget (Nat.succ_pos n) s r k hγ
  have hδ : (hit:ℝ) = dyadicMass k*(γ:ℝ)/8 := commonDNFHit_cast k γ
  have hhpos : 0 < (hit:ℝ) := by rw [hδ]; exact div_pos (mul_pos (dyadicMass_pos k) hγ) (by norm_num)
  have hSize : 64 / (((hit:ℝ)/(norm:ℝ))^2/64/2)^2 ≤ (m:ℝ) := by
    have hh := rationalBlockSamples_le (δ / 2)
    change 64 / ((δ / 2 : ℚ):ℝ)^2 ≤ (m:ℝ) at hh
    simpa only [δ,commonDNFTrialScore,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using hh
  have hblocks : 0 < b := by unfold b commonDNFValidationBlocks validationBlockCount; omega
  have hf₁ : (γ:ℝ) ≤ 1 := hγ₁.trans (by norm_num)
  have hh := rationalPreparedDNFTrials_failure_of_fiber e h tail (U h) (by simpa only [Fintype.card_fin] using ht)
    hr (by simpa only [Fintype.card_coe] using hh) hγ hf₁ hrc f hf adj bag hself hneighbor hhit d K hbag
    hq.1 hq.2.1 hq.2.2 hK.1 hK.2 hit norm hhpos (by rw [hδ]) (commonDNFNorm_bound s r k γ)
    a (rationalBlockSamples_pos _) hblocks hSize
  have hTrial := commonDNFTrialCount_budget s r k hγ hf₁
  have hFinal : (1 - commonDNFTrialProbability s r k γ)^a+(a:ℝ)*(19/32:ℝ)^b ≤ 1/4 := by
    have h1 := trialCount_bound a (commonDNFTrialProbability s r k γ) hTrial.1.le hTrial.2.1 hTrial.2.2
    have h2 := validationBlockCount_bound a
    change (a:ℝ)*(19/32:ℝ)^b ≤ 1/8 at h2
    linarith
  exact hh.trans hFinal

end
end LeanPapers.LowRankCuts
