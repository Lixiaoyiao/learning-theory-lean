import LeanPapers.LowRankCuts.RationalDNFWitnessSchedule
import LeanPapers.LowRankCuts.CommonDNFWeak

/-! The actual rational graph, centers, spectral trials and validation. -/

namespace LeanPapers.LowRankCuts
open LeanPapers.DirectSums.Risk (Law)
open scoped Classical

def rationalCommonDNFNorm (s r k : ℕ) (γ : ℚ) : ℚ :=
  rationalDNFWitnessNorm r γ (rationalDNFMarkRadius s r k γ)

def rationalDNFComponentCap (n s r k : ℕ) (γ : ℚ) : ℕ :=
  rationalDyadicLogCap ((n:ℚ)*rationalDNFCenterRate s r k γ*2*rationalCommonDNFNorm s r k γ/commonDNFHit k γ)

@[irreducible] def rationalCommonDNFRank (n s r k : ℕ) (γ : ℚ) : ℕ :=
  rationalDNFWitnessRank s r γ (rationalDNFSweepCutoff n r (rationalDNFComponentCap n s r k γ) γ
    (rationalDNFMarkRadius s r k γ) (commonDNFHit k γ))

def rationalCommonDNFTrialScore (s r k : ℕ) (γ : ℚ) : ℚ :=
  (commonDNFHit k γ/rationalCommonDNFNorm s r k γ)^2/64

@[irreducible] def rationalDNFTrialCount (s r k : ℕ) (γ : ℚ) : ℕ :=
  ⌈7/(15*commonDNFHit k γ/(8*rationalCommonDNFNorm s r k γ))⌉₊+1

abbrev RationalDNFTrialTape (n s r k : ℕ) (γ : ℚ) :=
  Samples ((Fin (n+1) → Bool) × RationalSweepSeed n (rationalCommonDNFRank (n+1) s r k γ)
    (8*(commonDNFHit k γ/rationalCommonDNFNorm s r k γ))) (rationalDNFTrialCount s r k γ)

abbrev RationalDNFValidationTape (n s r k : ℕ) (γ : ℚ) :=
  Samples (Samples (Cube (Fin (n+1))) (rationalBlockSamples (rationalCommonDNFTrialScore s r k γ / 2)))
    (validationBlockCount (rationalDNFTrialCount s r k γ))

theorem rationalDNFCenterRate_budgets (s r k : ℕ) (γ : ℚ) :
    0 < (rationalDNFCenterRate s r k γ:ℝ) ∧ (rationalDNFCenterRate s r k γ:ℝ) ≤ 1 ∧
      4*(rationalDNFCenterRate s r k γ:ℝ)*(rationalDNFBagDegree s r k γ:ℝ) ≤ 1/2 := by
  let d : ℝ := rationalDNFBagDegree s r k γ
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have h : 0 < 8*(d+1) := by positivity
  unfold rationalDNFCenterRate
  push_cast
  change 0 < 1/(8*(d+1)) ∧ 1/(8*(d+1)) ≤ 1 ∧ 4*(1/(8*(d+1)))*d ≤ 1/2
  refine ⟨by positivity,(div_le_one₀ h).mpr (by linarith),?_⟩
  rw [show 4*(1/(8*(d+1)))*d = (4*d)/(8*(d+1)) by ring]
  exact (div_le_iff₀ h).mpr (by linarith)

noncomputable def rationalDNFTrialLaw (n s r k : ℕ) (γ : ℚ) : Law (RationalDNFTrialTape n s r k γ) :=
  let q : ℝ := rationalDNFCenterRate s r k γ
  let hq := rationalDNFCenterRate_budgets s r k γ
  sampleLaw ((Law.pi (fun _ : Fin (n+1) => dnfCenterLaw q hq.1.le hq.2.1)).prod
    (trialUniformLaw (RationalSweepSeed n (rationalCommonDNFRank (n+1) s r k γ)
      (8*(commonDNFHit k γ/rationalCommonDNFNorm s r k γ))))) (rationalDNFTrialCount s r k γ)

def rationalDNFScoreFromTapes {n rank a m b graphSamples : ℕ} (s r k : ℕ)
    (γ sweepε validationEdge : ℚ) (f : Cube (Fin (n+1)) → ℚ)
    (z : EnergyTape (Fin (n+1)) graphSamples × EnergyTape (Fin (n+1)) graphSamples)
    (t : Samples ((Fin (n+1) → Bool) × RationalSweepSeed n rank sweepε) a)
    (pool : Samples (Samples (Cube (Fin (n+1))) m) b) : Cube (Fin (n+1)) → ℚ :=
  rationalDNFWeakFromBags (n := n) (rank := rank) (a := a) (m := m) (b := b) sweepε validationEdge
    f (rationalCommonDNFBags (n+1) s r k γ f z) t pool

noncomputable abbrev rationalDNFScore (n s r k : ℕ) (γ : ℚ) (f : Cube (Fin (n+1)) → ℚ)
    (z : RationalCommonDNFGraphTape (n+1) s r k γ) (t : RationalDNFTrialTape n s r k γ)
    (pool : RationalDNFValidationTape n s r k γ) : Cube (Fin (n+1)) → ℚ :=
  rationalDNFScoreFromTapes (n := n) (rank := rationalCommonDNFRank (n+1) s r k γ)
    (a := rationalDNFTrialCount s r k γ) (m := rationalBlockSamples (rationalCommonDNFTrialScore s r k γ/2))
    (b := validationBlockCount (rationalDNFTrialCount s r k γ))
    s r k γ (8*(commonDNFHit k γ/rationalCommonDNFNorm s r k γ)) (rationalCommonDNFTrialScore s r k γ)
    f z t pool

theorem rationalDNFMarkRadius_cast (s r k : ℕ) (γ : ℚ) :
    (rationalDNFMarkRadius s r k γ:ℝ) = 4/(rationalDNFCenterRate s r k γ:ℝ) := by
  simp [rationalDNFMarkRadius]

theorem rationalCommonDNFNorm_bound (s r k : ℕ) {γ : ℚ}
    (hγ : 0 < (γ:ℝ)) (hγ₁ : (γ:ℝ) ≤ 1) :
    preparedWitnessNormBudget r γ (4/(rationalDNFCenterRate s r k γ:ℝ)) ≤ (rationalCommonDNFNorm s r k γ:ℝ) := by
  rw [← rationalDNFMarkRadius_cast]
  apply preparedWitnessNorm_le_rational r hγ hγ₁
  rw [rationalDNFMarkRadius_cast]
  have h := rationalDNFCenterRate_budgets s r k γ
  exact (le_div_iff₀ h.1).mpr (by linarith [h.2.1])

private theorem rationalDNFComponentCap_budget (n s r k : ℕ) {γ : ℚ}
    (hγ : 0 < (γ:ℝ)) (hγ₁ : (γ:ℝ) ≤ 1) :
    let q : ℝ := rationalDNFCenterRate s r k γ
    let K := rationalDNFComponentCap n s r k γ
    0 < K ∧ (n:ℝ)*q*dyadicMass K ≤ (dyadicMass k*(γ:ℝ))/(16*preparedWitnessNormBudget r γ (4/q)) := by
  let q : ℝ := rationalDNFCenterRate s r k γ
  let norm : ℝ := rationalCommonDNFNorm s r k γ
  let hit : ℝ := commonDNFHit k γ
  let K := rationalDNFComponentCap n s r k γ
  have hp := rationalDNFCenterRate_budgets s r k γ
  have hR : 1 ≤ 4/q := (le_div_iff₀ hp.1).mpr (by linarith [hp.2.1])
  have hnorm : 0 < norm := (preparedWitnessNorm_positive r γ (4/q) hR).trans_le
    (rationalCommonDNFNorm_bound s r k hγ hγ₁)
  have he : hit = dyadicMass k*(γ:ℝ)/8 := commonDNFHit_cast k γ
  have hhit : 0 < hit := by rw [he]; have hk := dyadicMass_pos k; positivity
  refine ⟨by unfold rationalDNFComponentCap rationalDyadicLogCap; omega,?_⟩
  have hK := rationalDyadicLogCap_pow ((n:ℚ)*rationalDNFCenterRate s r k γ*2*rationalCommonDNFNorm s r k γ/commonDNFHit k γ)
  push_cast at hK
  change (n:ℝ)*q*2*norm/hit ≤ (2:ℝ)^K at hK
  have ht := (div_le_iff₀ hhit).mp hK
  have hb : (n:ℝ)*q/((2:ℝ)^K) ≤ hit/(2*norm) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [ht]
  change (n:ℝ)*q*((2:ℝ)^K)⁻¹ ≤ _
  rw [← div_eq_mul_inv]
  refine hb.trans ?_
  rw [he,div_div]
  have hB := preparedWitnessNorm_positive r γ (4/q) hR
  apply div_le_div_of_nonneg_left (by have := dyadicMass_pos k; positivity) (by positivity)
  linarith [rationalCommonDNFNorm_bound s r k hγ hγ₁]

private theorem rationalDNFTrialCount_budget (s r k : ℕ) {γ : ℚ} (hγ : 0 < (γ:ℝ)) (hγ₁ : (γ:ℝ) ≤ 1) :
    let q : ℝ := rationalDNFCenterRate s r k γ
    let σ := 3*(5*(dyadicMass k*(γ:ℝ))/(16*preparedWitnessNormBudget r γ (4/q)))/4
    0 < σ ∧ σ ≤ 1 ∧ 7 ≤ (rationalDNFTrialCount s r k γ:ℝ)*σ := by
  let q : ℝ := rationalDNFCenterRate s r k γ
  let B := preparedWitnessNormBudget r γ (4/q)
  let norm : ℝ := rationalCommonDNFNorm s r k γ
  let σ := 3*(5*(dyadicMass k*(γ:ℝ))/(16*B))/4
  let b : ℚ := 15*commonDNFHit k γ/(8*rationalCommonDNFNorm s r k γ)
  have hq := rationalDNFCenterRate_budgets s r k γ
  have hR : 1 ≤ 4/q := (le_div_iff₀ hq.1).mpr (by linarith [hq.2.1])
  have hB : 1 ≤ B := preparedWitnessNorm_ge_one r γ (4/q) hR
  have hN : B ≤ norm := rationalCommonDNFNorm_bound s r k hγ hγ₁
  have hBp : 0 < B := by linarith
  have hNp : 0 < norm := by linarith
  have hdy : 0 < dyadicMass k := dyadicMass_pos k
  have he : σ = 15*(dyadicMass k*(γ:ℝ))/(64*B) := by unfold σ; ring
  have hb : (b:ℝ) = 15*(dyadicMass k*(γ:ℝ))/(64*norm) := by
    unfold b
    push_cast
    rw [commonDNFHit_cast]
    change 15*(dyadicMass k*(γ:ℝ)/8)/(8*norm) = _
    ring
  have hbp : 0 < (b:ℝ) := by rw [hb]; positivity
  have hbs : (b:ℝ) ≤ σ := by
    rw [hb,he]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  refine ⟨hbp.trans_le hbs,?_,?_⟩
  · change σ ≤ 1
    rw [he]
    apply (div_le_one₀ (by positivity)).mpr
    have h := mul_le_mul (dyadicMass_le_one k) hγ₁ hγ.le zero_le_one
    linarith
  · have ha : (7/b:ℚ) ≤ (rationalDNFTrialCount s r k γ:ℚ) := by
      unfold rationalDNFTrialCount
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
    have ha' : (7/(b:ℝ)) ≤ (rationalDNFTrialCount s r k γ:ℝ) := by exact_mod_cast ha
    exact ((div_le_iff₀ hbp).mp ha').trans (mul_le_mul_of_nonneg_left hbs (by positivity))

set_option maxHeartbeats 1900000 in
theorem rationalDNFScore_failure_quarter {n s r k : ℕ} (hr : 0 < r) (γ : ℚ)
    (hγ : 0 < (γ:ℝ)) (hγ₁ : (γ:ℝ) ≤ 1/16)
    (f : Cube (Fin (n+1)) → ℚ) (hf : IsBounded (realCast f))
    (c : Cube (Fin (n+1)) → ℝ) (hc : c ∈ boundedReadClass (n+1) s r k)
    (hedge : (γ:ℝ) ≤ correlation (realCast f) c)
    (z : RationalCommonDNFGraphTape (n+1) s r k γ) (hz : RationalCommonDNFGraphAccurate (n+1) s r k γ f z) :
    ((rationalDNFTrialLaw n s r k γ).prod (trialUniformLaw (RationalDNFValidationTape n s r k γ))).expect
      (indicator (fun p => correlation (realCast f) (realCast (rationalDNFScore n s r k γ f z p.1 p.2)) <
        (rationalCommonDNFTrialScore s r k γ:ℝ)/2)) ≤ 1/4 := by
  let α : ℝ := rationalCommonDNFNoise s r k γ
  let τQ := rationalCommonDNFThreshold s r k γ
  let τ : ℝ := τQ
  let η : ℝ := rationalCommonDNFPrecision (n+1) s r k γ
  let g := realCast f
  let bag := rationalCommonDNFBags (n+1) s r k γ f z
  let adj i j := rationalCommonDNFEdge (n+1) s r k γ f z i j = true
  let d := rationalDNFBagDegree s r k γ
  let q : ℝ := rationalDNFCenterRate s r k γ
  let K := rationalDNFComponentCap (n+1) s r k γ
  let hit := commonDNFHit k γ
  let norm := rationalCommonDNFNorm s r k γ
  let δ := rationalCommonDNFTrialScore s r k γ
  let a := rationalDNFTrialCount s r k γ
  let m := rationalBlockSamples (δ/2)
  let b := validationBlockCount a
  let D := rationalDNFDegree s r k γ
  have hf₁ : (γ:ℝ) ≤ 1 := hγ₁.trans (by norm_num)
  have hα : 0 < α ∧ α < 1 := by
    simpa only [α,rationalCommonDNFNoise,rationalDNFGraphNoise_cast] using
      ⟨(dnfGraphNoise_budget D).1,(dnfGraphNoise_budget D).2.1⟩
  have hB := (Real.exp_pos _).trans_le (dnfIndependentL4_le_rationalBound r hγ hf₁)
  have hτ : 0 < τ := by
    unfold τ τQ rationalCommonDNFThreshold
    rw [rationalDNFGraphThreshold_cast]
    exact (dnfGraph_estimation_budgets D (r*rationalDNFWidth s r γ) (n+1) hγ hB hα.1 hα.2).1
  let Dg : ℕ := ⌈(1-rationalCommonDNFNoise s r k γ)⁻¹/τQ⌉₊
  have he : bag = observedClosedBag g z.1 z.2 η τ := rationalClosedBag_eq f _ _ _ _
  have hdeg (i : Fin (n+1)) : (observedNeighbors (graphUpper g z.1 η) (graphLower g z.2 η) τ i).card ≤ Dg := by
    have hh := dnfObservedDegree_le hα.1.le hα.2 hτ g z.1 z.2 hz.1 hz.2 i
    have hc : (1-rationalCommonDNFNoise s r k γ)⁻¹/τQ ≤ (Dg:ℚ) := Nat.le_ceil _
    have hc' : (1-α)⁻¹/τ ≤ (Dg:ℝ) := by
      have hp : (( (1-rationalCommonDNFNoise s r k γ)⁻¹/τQ : ℚ):ℝ) ≤ (Dg:ℝ) := by exact_mod_cast hc
      push_cast at hp
      exact hp
    exact_mod_cast hh.trans hc'
  have hbag (v : Fin (n+1)) : Fintype.card {u // bagIntersects bag v u} ≤ d := by
    rw [he]
    exact observedBagIntersection_degree g z.1 z.2 η τ Dg hdeg v
  have hself (v : Fin (n+1)) : v ∈ bag v := by rw [he]; exact Finset.mem_insert_self _ _
  have hneighbor (u v : Fin (n+1)) (hEdge : adj u v) : v ∈ bag u := by
    rw [he]
    apply Finset.mem_insert.mpr
    by_cases hv : v = u
    · exact Or.inl hv
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hv,Finset.mem_univ _⟩,
        (rationalObservedEdge_eq f z.1 z.2 _ _ u v).mp hEdge⟩)
  obtain ⟨t,ht,C,head,hh,hread,rfl⟩ := hc
  let e := headTailLayout head
  let tail := fun i => tailConjunction head (C i)
  let U := activeHeadTerms head C
  have hrc := tailConjunction_read head C hread
  have hcorr := hedge
  rw [correlation_headTail head] at hcorr
  simp_rw [headTail_dnfSign] at hcorr
  obtain ⟨h,hhit⟩ := rationalCommonDNFGraph_goodFiber hr e (by simpa only [Fintype.card_fin] using ht)
    (by simpa only [Fintype.card_coe] using hh) hγ hγ₁ tail U hrc f hf hcorr z hz
  have hq := rationalDNFCenterRate_budgets s r k γ
  have hK := rationalDNFComponentCap_budget (n+1) s r k hγ hf₁
  have hδ : (hit:ℝ) = dyadicMass k*(γ:ℝ)/8 := commonDNFHit_cast k γ
  have hhpos : 0 < (hit:ℝ) := by rw [hδ]; exact div_pos (mul_pos (dyadicMass_pos _) hγ) (by norm_num)
  have hSize : 64 / (((hit:ℝ)/(norm:ℝ))^2/64/2)^2 ≤ (m:ℝ) := by
    have hs := rationalBlockSamples_le (δ/2)
    change 64 / (((δ/2:ℚ):ℝ)^2) ≤ (m:ℝ) at hs
    simpa only [δ,rationalCommonDNFTrialScore,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using hs
  have hblocks : 0 < b := by unfold b validationBlockCount; omega
  have hR : 1 ≤ (rationalDNFMarkRadius s r k γ:ℝ) := by
    rw [rationalDNFMarkRadius_cast]
    exact (le_div_iff₀ hq.1).mpr (by linarith [hq.2.1])
  have hrank : preparedWitnessRank s r γ (preparedSweepCutoff (n+1) r K γ (4/q) hit) ≤
      (rationalCommonDNFRank (n+1) s r k γ) := by
    unfold rationalCommonDNFRank
    apply preparedWitnessRank_le_rational s hr hγ hf₁
    rw [show 4/q = (rationalDNFMarkRadius s r k γ:ℝ) from (rationalDNFMarkRadius_cast s r k γ).symm]
    exact preparedSweepCutoff_le_rational (Nat.succ_pos n) hr hγ hf₁ hR hhpos
  have hFailure := rationalPreparedDNFTrials_failure_of_fiber_of_rank e h tail (U h)
    (by simpa only [Fintype.card_fin] using ht) hr (by simpa only [Fintype.card_coe] using hh) hγ hf₁ hrc f hf
    adj bag hself hneighbor hhit d K hbag hq.1 hq.2.1 hq.2.2 hK.1 hK.2 hit norm hhpos (by rw [hδ])
    (rationalCommonDNFNorm_bound s r k hγ hf₁) _ hrank a (rationalBlockSamples_pos _) hblocks hSize
  have hTrial := rationalDNFTrialCount_budget s r k hγ hf₁
  let σ := 3*(5*(dyadicMass k*(γ:ℝ))/(16*preparedWitnessNormBudget r γ (4/q)))/4
  have hFinal : (1-σ)^a+(a:ℝ)*(19/32:ℝ)^b ≤ 1/4 := by
    have h1 := trialCount_bound a σ hTrial.1.le hTrial.2.1 hTrial.2.2
    have h2 := validationBlockCount_bound a
    change (a:ℝ)*(19/32:ℝ)^b ≤ 1/8 at h2
    linarith
  exact hFailure.trans hFinal

set_option maxHeartbeats 1300000 in
theorem rationalDNFScore_failure_half {n s r k : ℕ} (hr : 0 < r) (γ : ℚ)
    (hγ : 0 < (γ:ℝ)) (hγ₁ : (γ:ℝ) ≤ 1/16)
    (f : Cube (Fin (n+1)) → ℚ) (hf : IsBounded (realCast f))
    (c : Cube (Fin (n+1)) → ℝ) (hc : c ∈ boundedReadClass (n+1) s r k)
    (hedge : (γ:ℝ) ≤ correlation (realCast f) c) :
    let p := rationalCommonDNFGraphLaw (n+1) s r k γ
    let q := (rationalDNFTrialLaw n s r k γ).prod (trialUniformLaw (RationalDNFValidationTape n s r k γ))
    (p.prod q).expect (indicator (fun z => correlation (realCast f)
      (realCast (rationalDNFScore n s r k γ f z.1 z.2.1 z.2.2)) <
        (rationalCommonDNFTrialScore s r k γ:ℝ)/2)) ≤ 1/2 := by
  let p := rationalCommonDNFGraphLaw (n+1) s r k γ
  let q := (rationalDNFTrialLaw n s r k γ).prod (trialUniformLaw (RationalDNFValidationTape n s r k γ))
  let fail (z : RationalCommonDNFGraphTape (n+1) s r k γ)
      (t : RationalDNFTrialTape n s r k γ × RationalDNFValidationTape n s r k γ) :=
    correlation (realCast f) (realCast (rationalDNFScore n s r k γ f z t.1 t.2)) <
    (rationalCommonDNFTrialScore s r k γ:ℝ)/2
  let bad z := ¬ RationalCommonDNFGraphAccurate (n+1) s r k γ f z
  have hgraph : p.expect (indicator bad) ≤ 1/4 :=
    rationalCommonDNFGraphAccurate_failure (n+1) s r k hγ (hγ₁.trans (by norm_num)) f hf
  have hcomp : (p.prod q).expect (indicator (fun z => fail z.1 z.2)) =
      p.expect (fun z => q.expect (indicator (fail z))) := by
    simp only [Law.expect,Law.prod,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]
    rfl
  change (p.prod q).expect (indicator (fun z => fail z.1 z.2)) ≤ _
  rw [hcomp]
  have hb := Law.expect_mono p (g := fun z => indicator bad z+1/4)
    (f := fun z => q.expect (indicator (fail z))) (fun z => by
      change q.expect (indicator (fail z)) ≤ indicator bad z+1/4
      by_cases hz : RationalCommonDNFGraphAccurate (n+1) s r k γ f z
      · rw [show indicator bad z = 0 from if_neg (not_not_intro hz), zero_add]
        exact rationalDNFScore_failure_quarter hr γ hγ hγ₁ f hf c hc hedge z hz
      · rw [show indicator bad z = 1 from if_pos hz]
        exact (q.expect_le_one _ (fun t => by unfold indicator; split <;> norm_num)).trans (by norm_num))
  rw [Law.expect_add,Law.expect_const] at hb
  exact hb.trans (by linarith)

end LeanPapers.LowRankCuts
