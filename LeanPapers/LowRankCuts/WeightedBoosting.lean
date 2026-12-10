import LeanPapers.LowRankCuts.ConfiguredBoosting
import LeanPapers.LowRankCuts.WeakTrialValidation
import LeanPapers.DirectSums.Risk.Insertion

/-! The existing adaptive boost loop with independent weak seeds from a finite law. -/

namespace LeanPapers.LowRankCuts
open scoped BigOperators Classical
open LeanPapers.DirectSums.Risk (Law)
noncomputable section

private theorem weightedProd_expect {X Y : Type*} [Fintype X] [Fintype Y]
    (p : Law X) (q : Law Y) (f : X × Y → ℝ) :
    (p.prod q).expect f = p.expect (fun x => q.expect (fun y => f (x,y))) := by
  simp only [Law.expect,Law.prod,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]

private theorem uniform_expect {X : Type*} [Fintype X] [Nonempty X] (f : X → ℝ) :
    (trialUniformLaw X).expect f = average f := by
  simp only [trialUniformLaw,Law.expect,average,Finset.mul_sum]

private theorem law_indicator_or {Ω : Type*} [Fintype Ω] (p : Law Ω) (E F : Ω → Prop) :
    p.expect (indicator (fun z => E z ∨ F z)) ≤ p.expect (indicator E)+p.expect (indicator F) := by
  rw [← Law.expect_add]
  apply p.expect_mono
  intro z
  by_cases hE : E z <;> by_cases hF : F z <;> simp [indicator,hE,hF]

private theorem law_indicator_not {Ω : Type*} [Fintype Ω] (p : Law Ω) (E : Ω → Prop) :
    p.expect (indicator fun z => ¬E z) = 1-p.expect (indicator E) := by
  have he : indicator (fun z => ¬E z) = fun z => 1-indicator E z := by
    funext z
    by_cases h : E z <;> simp [indicator,h]
  rw [he,Law.expect_sub,Law.expect_const]

theorem weightedAdaptiveFailure_le {Ω S : Type*} [Fintype Ω] (p : Law Ω)
    (step : S → Ω → S) (bad : S → Ω → Prop) {δ : ℝ}
    (hbad : ∀ s, p.expect (indicator (bad s)) ≤ δ) (rounds : ℕ) (s : S) :
    (sampleLaw p rounds).expect (indicator (anyAdaptiveFailure step bad rounds s)) ≤ (rounds:ℝ)*δ := by
  induction rounds generalizing s with
  | zero =>
    have he : indicator (anyAdaptiveFailure step bad 0 s) = fun _ => 0 := by
      funext z
      simp [anyAdaptiveFailure,indicator]
    simp only [he,Law.expect_const,Nat.cast_zero,zero_mul,le_refl]
  | succ n ih =>
    change (p.prod (sampleLaw p n)).expect (indicator (fun z =>
      bad s z.1 ∨ anyAdaptiveFailure step bad n (step s z.1) z.2)) ≤ _
    rw [weightedProd_expect]
    have h := p.expect_mono (f := fun x => (sampleLaw p n).expect (indicator (fun y =>
          bad s x ∨ anyAdaptiveFailure step bad n (step s x) y)))
      (g := fun x => indicator (bad s) x + (n:ℝ)*δ) (fun x => by
        have h := law_indicator_or (sampleLaw p n) (fun _ => bad s x) (anyAdaptiveFailure step bad n (step s x))
        have hc : (sampleLaw p n).expect (indicator (fun _ => bad s x)) = indicator (bad s) x := by
          have he : indicator (fun _ : Samples Ω n => bad s x) = fun _ => indicator (bad s) x := by rfl
          rw [he,Law.expect_const]
        exact h.trans (by rw [hc]; exact add_le_add le_rfl (ih (step s x))))
    rw [Law.expect_add,Law.expect_const] at h
    exact h.trans (by push_cast; linarith [hbad s])

variable {Ω Seed : Type*} [Fintype Ω] [Nonempty Ω] [Fintype Seed]

def weightedBoostRoundLaw (p : Law Seed) (cfg : BoostParameters) : Law (BoostRound Ω Seed cfg) :=
  (sampleLaw p cfg.weakCalls).prod (trialUniformLaw (Samples (Samples Ω cfg.blockSize) cfg.blocks))

theorem weightedBoostRound_failure (p : Law Seed) (cfg : BoostParameters) (weak : WeakSearch Ω Seed)
    (hbound : ∀ g ω, IsBounded g → IsBounded (weak g ω))
    (C : Set (Ω → ℝ)) (f : Ω → ℝ) (hf : IsBounded f) {γ β : ℝ}
    (hsearch : ∀ g, IsBounded g → (∃ c ∈ C, γ ≤ correlation g c) →
      p.expect (indicator (fun ω => correlation g (weak g ω) < β)) ≤ 1/2)
    (hη : 0 < cfg.step) (hm : 0 < cfg.blockSize) (hb : 0 < cfg.blocks)
    (hsize : 64/(cfg.step/2)^2 ≤ (cfg.blockSize:ℝ)) (s : BoostState Ω) :
    (weightedBoostRoundLaw (Ω := Ω) p cfg).expect (indicator (boostRoundFails cfg weak C γ β f s)) ≤
      (1/2:ℝ)^cfg.weakCalls + (cfg.weakCalls+1:ℝ)*(19/32:ℝ)^cfg.blocks := by
  let a := evaluateScore cfg.step s.program
  let g := residual f a
  have hg : IsBounded g := residual_bounded hf (evaluateScore_bounded _ _)
  let μ := sampleLaw p cfg.weakCalls
  let θ := (cfg.weakCalls+1:ℝ)*(19/32:ℝ)^cfg.blocks
  have hμ : μ.expect (indicator (boostSearchFails cfg weak C γ β f s)) ≤ (1/2:ℝ)^cfg.weakCalls := by
    by_cases h : ∃ c ∈ C, γ ≤ correlation g c
    · have he : boostSearchFails cfg weak C γ β f s = fun z =>
          ¬∃ u ∈ sampleValues (weak g) cfg.weakCalls z, β ≤ correlation g u := by
        funext z
        apply propext
        change ((∃ c ∈ C, γ ≤ correlation g c) ∧
          (∀ u ∈ sampleValues (weak g) cfg.weakCalls z, correlation g u < β)) ↔ _
        simp [h, not_le]
      rw [he]
      exact
        (independentTrialFailure_exact p (weak g) (fun u => β ≤ correlation g u) cfg.weakCalls).le.trans
          (pow_le_pow_left₀ (p.expect_nonneg _ (fun _ => by unfold indicator; split <;> norm_num))
            (by simpa only [not_le] using hsearch g hg h) _)
    · have he : indicator (boostSearchFails cfg weak C γ β f s) = fun _ => 0 := by
        funext z
        unfold indicator
        rw [if_neg (fun hz => h hz.1)]
      rw [he,Law.expect_const]
      positivity
  have hθ (seeds : Samples Seed cfg.weakCalls) :
      eventMass (fun pool => boostValidationFails cfg weak f s (seeds,pool)) ≤ θ := by
    let L := boostCandidates cfg weak g seeds
    let bad (h : ScoreMove Ω) (pool : Samples (Samples Ω cfg.blockSize) cfg.blocks) :=
      cfg.step/4 < |boostEstimate cfg g a pool h - correlation g (h.direction a)|
    change eventMass (fun pool => ∃ h ∈ L, bad h pool) ≤ _
    have hval (h : ScoreMove Ω) (hh : h ∈ L) :
        eventMass (bad h) ≤ (19/32:ℝ)^cfg.blocks := by
      have hbnd := boostCandidate_bounded cfg weak hbound g a hg seeds hh
      have hv := medianOfMeans_failure (fun z => g z * h.direction a z)
        (bounded_product_secondMoment hg hbnd) hm hb (show 0 < cfg.step/2 by positivity) hsize
      rwa [show cfg.step/2/2 = cfg.step/4 by ring] at hv
    simpa [L,θ,boostCandidates_length] using eventMass_list_exists_le bad L hval
  unfold weightedBoostRoundLaw
  rw [weightedProd_expect]
  have h := μ.expect_mono (g := fun z => indicator (boostSearchFails cfg weak C γ β f s) z+θ)
      (f := fun seeds => (trialUniformLaw (Samples (Samples Ω cfg.blockSize) cfg.blocks)).expect
        (indicator (fun pool => boostRoundFails cfg weak C γ β f s (seeds,pool)))) (fun seeds => by
    dsimp only
    rw [uniform_expect]
    let p (pool : Samples (Samples Ω cfg.blockSize) cfg.blocks) := boostSearchFails cfg weak C γ β f s seeds
    let q (pool : Samples (Samples Ω cfg.blockSize) cfg.blocks) := boostValidationFails cfg weak f s (seeds,pool)
    change eventMass (fun pool => p pool ∨ q pool) ≤ _
    have he : eventMass p = indicator (boostSearchFails cfg weak C γ β f s) seeds := by
      unfold eventMass p indicator
      exact average_const _
    exact (eventMass_or_le p q).trans (by rw [he]; exact add_le_add le_rfl (hθ seeds)))
  rw [Law.expect_add,Law.expect_const] at h
  exact h.trans (add_le_add hμ le_rfl)

theorem weightedBoostPredict_success_withConfidence (p : Law Seed) (cfg : BoostParameters) (weak : WeakSearch Ω Seed)
    (hbound : ∀ g ω, IsBounded g → IsBounded (weak g ω))
    (C : Set (Ω → ℝ)) (hC : ∀ c ∈ C, IsBounded c) (f : Ω → ℝ) (hf : IsBounded f)
    {γ β : ℝ}
    (hsearch : ∀ g, IsBounded g → (∃ c ∈ C, γ ≤ correlation g c) →
      p.expect (indicator (fun ω => correlation g (weak g ω) < β)) ≤ 1/2)
    (hη : 0 < cfg.step) (hηγ : 9*cfg.step/4 ≤ γ) (hηβ : 9*cfg.step/4 ≤ β)
    (hm : 0 < cfg.blockSize) (hb : 0 < cfg.blocks)
    (hsize : 64/(cfg.step/2)^2 ≤ (cfg.blockSize:ℝ)) (rounds : ℕ)
    (hr : 4/cfg.step^2 < (rounds:ℝ))
    (confidence : ℝ) (budget : (rounds:ℝ)*((1/2:ℝ)^cfg.weakCalls+
      (cfg.weakCalls+1:ℝ)*(19/32:ℝ)^cfg.blocks) ≤ 1-confidence) :
    confidence ≤ (sampleLaw (weightedBoostRoundLaw (Ω := Ω) p cfg) rounds).expect (indicator (fun z =>
      ∀ c ∈ C, signedError f (boostPredict cfg weak f rounds z) ≤ signedError f c + 2*γ)) := by
  let bad := anyAdaptiveFailure (boostStep cfg weak f) (boostRoundFails cfg weak C γ β f) rounds ⟨[],false⟩
  let μ := sampleLaw (weightedBoostRoundLaw (Ω := Ω) p cfg) rounds
  have hp : μ.expect (indicator bad) ≤ 1-confidence :=
    (weightedAdaptiveFailure_le (weightedBoostRoundLaw (Ω := Ω) p cfg) (boostStep cfg weak f)
      (boostRoundFails cfg weak C γ β f)
      (weightedBoostRound_failure p cfg weak hbound C f hf hsearch hη hm hb hsize) rounds ⟨[],false⟩).trans budget
  have hg := μ.expect_mono (f := indicator (fun z => ¬bad z))
    (g := indicator (fun z => ∀ c ∈ C, signedError f (boostPredict cfg weak f rounds z) ≤ signedError f c + 2*γ))
    (fun z => by
      by_cases hz : bad z
      · unfold indicator
        rw [if_neg (not_not_intro hz)]
        split <;> norm_num
      · have h := boostPredict_correct_of_good cfg weak hbound C hC f hf hη hηγ hηβ rounds hr z hz
        simp only [indicator,if_pos hz,if_pos h,le_refl])
  rw [law_indicator_not] at hg
  exact (show confidence ≤ 1-μ.expect (indicator bad) by linarith).trans hg

theorem weightedBoostPredict_success (p : Law Seed) (cfg : BoostParameters) (weak : WeakSearch Ω Seed)
    (hbound : ∀ g ω, IsBounded g → IsBounded (weak g ω))
    (C : Set (Ω → ℝ)) (hC : ∀ c ∈ C, IsBounded c) (f : Ω → ℝ) (hf : IsBounded f)
    {γ β : ℝ}
    (hsearch : ∀ g, IsBounded g → (∃ c ∈ C, γ ≤ correlation g c) →
      p.expect (indicator (fun ω => correlation g (weak g ω) < β)) ≤ 1/2)
    (hη : 0 < cfg.step) (hηγ : 9*cfg.step/4 ≤ γ) (hηβ : 9*cfg.step/4 ≤ β)
    (hm : 0 < cfg.blockSize) (hb : 0 < cfg.blocks)
    (hsize : 64/(cfg.step/2)^2 ≤ (cfg.blockSize:ℝ)) (rounds : ℕ)
    (hr : 4/cfg.step^2 < (rounds:ℝ))
    (budget : (rounds:ℝ)*((1/2:ℝ)^cfg.weakCalls+
      (cfg.weakCalls+1:ℝ)*(19/32:ℝ)^cfg.blocks) ≤ 1/3) :
    2/3 ≤ (sampleLaw (weightedBoostRoundLaw (Ω := Ω) p cfg) rounds).expect (indicator (fun z =>
      ∀ c ∈ C, signedError f (boostPredict cfg weak f rounds z) ≤ signedError f c + 2*γ)) :=
  weightedBoostPredict_success_withConfidence p cfg weak hbound C hC f hf hsearch hη hηγ hηβ
    hm hb hsize rounds hr (2/3) (budget.trans (by norm_num))

end
end LeanPapers.LowRankCuts
