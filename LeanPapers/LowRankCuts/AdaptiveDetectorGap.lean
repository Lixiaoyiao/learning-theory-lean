import LeanPapers.LowRankCuts.AdaptiveDetectorValidation

/-! The Appendix G guarantee stated using the total acceptance gap. -/

namespace LeanPapers.LowRankCuts.AdaptiveDetector

open LeanPapers.DirectSums.Risk (Law)
open scoped BigOperators Classical

noncomputable section

variable {Ω H Seed : Type*} [Fintype Ω] [Nonempty Ω] [Fintype H] [Fintype Seed]

theorem average_queryLikelihood (D : AdaptiveDetector Ω H Seed) (i : ℕ) (h : H) :
    average (D.queryLikelihood i h) = 1 := by
  have hn : (Fintype.card Ω:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold average queryLikelihood
  rw [←Finset.mul_sum,(D.queryLaw i h).sum_mass,mul_one,inv_mul_cancel₀ hn]

theorem likelihoodSecondMoment_ge_one (D : AdaptiveDetector Ω H Seed) (g : SignedMeanOracle Ω)
    {q : ℕ} (hq : 0 < q) : 1 ≤ D.likelihoodSecondMoment g hq := by
  unfold likelihoodSecondMoment
  rw [← Law.expect_const (D.roundHistoryLaw g hq) 1]
  apply Law.expect_mono
  intro z
  let f := D.queryLikelihood z.1.val z.2
  have hmean : average f = 1 := D.average_queryLikelihood z.1.val z.2
  have hnonneg : 0 ≤ average (fun x => (f x-1)^2) := by
    rw [← average_const (Ω := Ω) 0]
    exact average_mono (fun _ => sq_nonneg _)
  have he (x : Ω) : (f x-1)^2 = f x^2-2*f x+1 := by ring
  simp only [he,average_add,average_sub,average_const_mul,average_const,hmean] at hnonneg
  unfold l2Sq
  linarith only [hnonneg]

theorem likelihoodSecondMoment_uniform (D : AdaptiveDetector Ω H Seed) (g : SignedMeanOracle Ω)
    {q : ℕ} (hq : 0 < q) (hu : ∀ i h, D.queryLaw i h = detectorUniformLaw Ω) :
    D.likelihoodSecondMoment g hq = 1 := by
  have hn : (Fintype.card Ω:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have he (i h x) : D.queryLikelihood i h x = 1 := by
    unfold queryLikelihood
    rw [hu i h]
    exact mul_inv_cancel₀ hn
  unfold likelihoodSecondMoment l2Sq
  simp only [he,one_pow,average_const,Law.expect_const]

/-- With acceptance advantage `δ`, the stored replay score has correlation
at least `δ²/(8 q² M₂)` with probability at least three quarters.
The sample requirement uses `η = δ/q` and cap `4 M₂/η`. -/
theorem detector_to_prediction_of_gap (D : AdaptiveDetector Ω H Seed) (g : SignedMeanOracle Ω)
    {q m : ℕ} (hq : 0 < q) (hm : 0 < m) {δ M₂ : ℝ} (hδ : 0 < δ)
    (hgap : δ ≤ D.hybridAcceptance g q q-D.hybridAcceptance g q 0)
    (hM : D.likelihoodSecondMoment g hq ≤ M₂) (hsize : 64*M₂/(δ/(q:ℝ))^2 ≤ m) :
    let η := δ/(q:ℝ)
    let T := 4*M₂/η
    (∀ draws : Fin m → DetectorTrial H Seed q, IsBounded (D.standaloneScore T draws)) ∧
      3/4 ≤ (Law.pi (fun _ : Fin m => D.trialLaw g hq)).expect
        (indicator (fun draws => δ^2/(8*(q:ℝ)^2*M₂) ≤ correlation g.mean (D.standaloneScore T draws))) := by
  let η := δ/(q:ℝ)
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hη : 0 < η := div_pos hδ hq'
  have hM₂ : 0 < M₂ := zero_lt_one.trans_le ((D.likelihoodSecondMoment_ge_one g hq).trans hM)
  have hgain : (q:ℝ)*η ≤ D.hybridAcceptance g q q-D.hybridAcceptance g q 0 := by
    unfold η
    rwa [mul_comm,div_mul_cancel₀ _ hq'.ne']
  have h := D.detector_to_prediction g hq hm hη hM₂ hgain hM hsize
  have hEq : η^2/(8*M₂) = δ^2/(8*(q:ℝ)^2*M₂) := by
    unfold η
    rw [div_pow,div_div]
    ring
  simpa only [hEq] using h

end
end LeanPapers.LowRankCuts.AdaptiveDetector
