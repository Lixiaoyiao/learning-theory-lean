import LeanPapers.LowRankCuts.AdaptiveDetectorSignal
import LeanPapers.DirectSums.Risk.BernoulliDeviation

/-! Stored paired replays yield a bounded score with a finite success guarantee. -/

namespace LeanPapers.LowRankCuts

open LeanPapers.DirectSums.Risk (Law iidSumStatistic iid_centered_sum_square)
open scoped BigOperators Classical

noncomputable section

def iidFiniteMean {Z : Type*} {m : ℕ} (f : Z → ℝ) (draws : Fin m → Z) : ℝ :=
  iidSumStatistic f draws/(m:ℝ)

theorem iidFiniteMean_variance {Z : Type*} [Fintype Z] (p : Law Z) (f : Z → ℝ)
    {m : ℕ} (hm : 0 < m) :
    (Law.pi (fun _ : Fin m => p)).expect (fun z => (iidFiniteMean f z-p.expect f)^2) =
      (p.expect (fun x => f x^2)-(p.expect f)^2)/(m:ℝ) := by
  let μ := p.expect f
  let b (x : Z) := f x-μ
  have hm₀ : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hb : p.expect b = 0 := by
    unfold b
    rw [Law.expect_sub,Law.expect_const]
    exact sub_self _
  have hc (z : Fin m → Z) : iidFiniteMean f z-μ = iidSumStatistic b z/(m:ℝ) := by
    unfold iidFiniteMean iidSumStatistic b
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [hm₀]
  have hvar : p.expect (fun x => b x^2) = p.expect (fun x => f x^2)-μ^2 := by
    have he (x : Z) : b x^2 = f x^2-(2*μ)*f x+μ^2 := by unfold b; ring
    simp_rw [he,Law.expect_add,Law.expect_sub,Law.expect_mul_left,Law.expect_const]
    change p.expect (fun x => f x^2)-(2*μ)*μ+μ^2 = _
    ring
  change (Law.pi (fun _ : Fin m => p)).expect (fun z => (iidFiniteMean f z-μ)^2) = _
  calc
    _ = ((m:ℝ)^2)⁻¹ * (Law.pi (fun _ : Fin m => p)).expect (fun z => (iidSumStatistic b z)^2) := by
      rw [← Law.expect_mul_left]
      congr 1
      funext z
      rw [hc,div_pow,div_eq_mul_inv,mul_comm]
    _ = _ := by
      rw [iid_centered_sum_square p b hb m,hvar]
      field_simp [hm₀]
      rfl

namespace AdaptiveDetector

variable {Ω H Seed : Type*} [Fintype Ω] [Fintype H] [Fintype Seed]

/-- The empirical capped signal determined by the stored histories and tapes. -/
def storedSignal (D : AdaptiveDetector Ω H Seed) {q m : ℕ} (T : ℝ)
    (draws : Fin m → DetectorTrial H Seed q) (x : Ω) : ℝ :=
  iidFiniteMean (fun t => D.clippedTrial T t x) draws

/-- Evaluates the stored score without calling the true-mean label oracle. -/
def standaloneScore (D : AdaptiveDetector Ω H Seed) {q m : ℕ} (T : ℝ)
    (draws : Fin m → DetectorTrial H Seed q) (x : Ω) : ℝ :=
  D.storedSignal T draws x/T

theorem storedSignal_abs_le (D : AdaptiveDetector Ω H Seed) {q m : ℕ} (hm : 0 < m)
    {T : ℝ} (hT : 0 ≤ T) (draws : Fin m → DetectorTrial H Seed q) (x : Ω) :
    |D.storedSignal T draws x| ≤ T := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  unfold storedSignal iidFiniteMean iidSumStatistic
  rw [abs_div,abs_of_nonneg hm'.le]
  apply (div_le_iff₀ hm').mpr
  calc
    _ ≤ ∑ i : Fin m, |D.clippedTrial T (draws i) x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin m, T := Finset.sum_le_sum
      (fun i _ => (D.clippedTrial_abs_le_min hT (draws i) x).trans (min_le_right _ _))
    _ = _ := by simp [mul_comm]

theorem standaloneScore_bounded (D : AdaptiveDetector Ω H Seed) {q m : ℕ} (hm : 0 < m)
    {T : ℝ} (hT : 0 < T) (draws : Fin m → DetectorTrial H Seed q) :
    IsBounded (D.standaloneScore T draws) := by
  intro x
  unfold standaloneScore
  rw [abs_div,abs_of_pos hT]
  exact (div_le_iff₀ hT).mpr (by simpa only [one_mul] using D.storedSignal_abs_le hm hT.le draws x)

/-- The paired replay estimate has integrated squared error at most the
likelihood second moment divided by the number of stored independent trials. -/
theorem storedSignal_l2_error (D : AdaptiveDetector Ω H Seed) (g : SignedMeanOracle Ω)
    {q m : ℕ} (hq : 0 < q) (hm : 0 < m) {T : ℝ} (hT : 0 ≤ T) :
    (Law.pi (fun _ : Fin m => D.trialLaw g hq)).expect
      (fun draws => l2Sq (fun x => D.storedSignal T draws x-D.clippedSignal g hq T x)) ≤
      D.likelihoodSecondMoment g hq/(m:ℝ) := by
  let P := D.trialLaw g hq
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hvar (x : Ω) :
      (Law.pi (fun _ : Fin m => P)).expect
        (fun draws => (D.storedSignal T draws x-D.clippedSignal g hq T x)^2) ≤
          P.expect (fun t => (D.clippedTrial T t x)^2)/(m:ℝ) := by
    unfold storedSignal
    rw [← D.clippedTrial_expect g hq T x]
    change (Law.pi (fun _ : Fin m => P)).expect
      (fun draws => (iidFiniteMean (fun t => D.clippedTrial T t x) draws -
        P.expect (fun t => D.clippedTrial T t x))^2) ≤ _
    rw [iidFiniteMean_variance P _ hm]
    exact div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) hm'.le
  unfold l2Sq
  rw [← average_expect_comm]
  calc
    _ ≤ average (fun x => P.expect (fun t => (D.clippedTrial T t x)^2)/(m:ℝ)) :=
      average_mono hvar
    _ = (P.expect (fun t => l2Sq (D.clippedTrial T t)))/(m:ℝ) := by
      simp only [div_eq_mul_inv,average_mul_const,average_expect_comm,l2Sq]
    _ ≤ _ := div_le_div_of_nonneg_right (D.clippedTrial_moment g hq hT) hm'.le

private theorem detector_l2Norm_bounded [Nonempty Ω] (f : Ω → ℝ) (h : IsBounded f) :
    l2Norm f ≤ 1 := by
  unfold l2Norm l2Sq
  rw [← Real.sqrt_one]
  apply Real.sqrt_le_sqrt
  rw [←average_const (Ω := Ω) (1:ℝ)]
  apply average_mono
  intro x
  rw [←sq_abs (f x),←one_pow 2]
  exact pow_le_pow_left₀ (abs_nonneg _) (h x) 2

/-- A cap with clipping cost at most one quarter of the hybrid signal,
followed by `m` stored trials, fails with probability at most
`16 M₂/(m η²)`. -/
theorem standaloneScore_failure [Nonempty Ω] (D : AdaptiveDetector Ω H Seed) (g : SignedMeanOracle Ω)
    {q m : ℕ} (hq : 0 < q) (hm : 0 < m) {η M₂ T : ℝ} (hη : 0 < η) (hT : 0 < T)
    (hgain : (q:ℝ)*η ≤ D.hybridAcceptance g q q-D.hybridAcceptance g q 0)
    (hM : D.likelihoodSecondMoment g hq ≤ M₂) (hcap : M₂/T ≤ η/4) :
    (Law.pi (fun _ : Fin m => D.trialLaw g hq)).expect
      (indicator (fun draws => correlation g.mean (D.standaloneScore T draws) < η/(2*T))) ≤
      16*M₂/((m:ℝ)*η^2) := by
  let P := Law.pi (fun _ : Fin m => D.trialLaw g hq)
  let C := D.clippedSignal g hq T
  let err (draws : Fin m → DetectorTrial H Seed q) := fun x => C x-D.storedSignal T draws x
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hmean : η ≤ correlation g.mean (D.meanSignal g hq) := by
    rw [D.hybrid_signal_identity g hq] at hgain
    exact (mul_le_mul_iff_of_pos_left hq').mp hgain
  have hclip₀ := D.clippedSignal_correlation_loss g hq hT
  have hclip₁ := (div_le_div_of_nonneg_right hM hT.le).trans hcap
  have hclip : 3*η/4 ≤ correlation g.mean C := by unfold C; linarith only [hmean,hclip₀,hclip₁]
  have hAbs := detector_l2Norm_bounded g.mean g.bounded
  have hErr : P.expect (fun draws => l2Sq (err draws)) ≤ M₂/(m:ℝ) := by
    let H := D.storedSignal_l2_error g hq hm hT.le
    have heq (draws) : l2Sq (err draws) =
        l2Sq (fun x => D.storedSignal T draws x-C x) := by
      unfold l2Sq err
      apply congrArg average
      funext x
      ring
    simp_rw [heq]
    exact H.trans (div_le_div_of_nonneg_right hM hm'.le)
  have hdet (draws) :
      (η/4)^2*indicator (fun t => correlation g.mean (D.standaloneScore T t) < η/(2*T)) draws ≤
        l2Sq (err draws) := by
    classical
    unfold indicator
    split
    · rename_i hfail
      rw [mul_one]
      have hscale : correlation g.mean (D.standaloneScore T draws) =
          correlation g.mean (D.storedSignal T draws)/T := by
        unfold standaloneScore correlation
        simp only [div_eq_mul_inv,← mul_assoc,average_mul_const]
      have hb : correlation g.mean (D.storedSignal T draws) < η/2 := by
        rw [hscale,show η/(2*T) = (η/2)/T by rw [div_div]] at hfail
        exact (div_lt_div_iff_of_pos_right hT).mp hfail
      have hsub : correlation g.mean (err draws) =
          correlation g.mean C-correlation g.mean (D.storedSignal T draws) := by
        simp only [correlation,err,mul_sub,average_sub]
      have hcorr : η/4 ≤ correlation g.mean (err draws) := by
        rw [hsub]
        linarith only [hclip,hb]
      have hcs : correlation g.mean (err draws) ≤ l2Norm (err draws) := by
        refine (le_abs_self _).trans ((abs_correlation_le _ _).trans ?_)
        exact mul_le_of_le_one_left (Real.sqrt_nonneg _) hAbs
      rw [← l2Norm_sq]
      exact pow_le_pow_left₀ (by positivity) (hcorr.trans hcs) 2
    · simp only [mul_zero]
      exact average_mono (fun x => sq_nonneg (err draws x)) |>.trans' (by rw [average_const])
  have hbad := (P.expect_mono hdet).trans hErr
  rw [Law.expect_mul_left] at hbad
  have hB : P.expect (indicator (fun draws => correlation g.mean (D.standaloneScore T draws) < η/(2*T))) ≤
        (M₂/(m:ℝ))/((η/4)^2) := by
    apply (le_div_iff₀ (by positivity : 0 < (η/4)^2)).mpr
    simpa only [mul_comm _ ((η/4)^2)] using hbad
  apply hB.trans_eq
  field_simp [hm'.ne',hη.ne']
  ring

/-- The explicit cap from Appendix G gives a bounded score of correlation
at least `η²/(8M₂)` with probability at least three quarters. Here
`η` is any lower bound on acceptance increase per query. -/
theorem detector_to_prediction [Nonempty Ω] (D : AdaptiveDetector Ω H Seed) (g : SignedMeanOracle Ω)
    {q m : ℕ} (hq : 0 < q) (hm : 0 < m) {η M₂ : ℝ} (hη : 0 < η) (hM₂ : 0 < M₂)
    (hgain : (q:ℝ)*η ≤ D.hybridAcceptance g q q-D.hybridAcceptance g q 0)
    (hM : D.likelihoodSecondMoment g hq ≤ M₂) (hsize : 64*M₂/η^2 ≤ m) :
    let T := 4*M₂/η
    (∀ draws : Fin m → DetectorTrial H Seed q, IsBounded (D.standaloneScore T draws)) ∧
      3/4 ≤ (Law.pi (fun _ : Fin m => D.trialLaw g hq)).expect
        (indicator (fun draws => η^2/(8*M₂) ≤ correlation g.mean (D.standaloneScore T draws))) := by
  let T := 4*M₂/η
  have hT : 0 < T := by unfold T; positivity
  have hcap : M₂/T = η/4 := by
    unfold T
    field_simp [hη.ne',hM₂.ne']
  have hedge : η/(2*T) = η^2/(8*M₂) := by
    unfold T
    field_simp [hη.ne',hM₂.ne']
    norm_num
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hsample : 16*M₂/((m:ℝ)*η^2) ≤ 1/4 := by
    apply (div_le_iff₀ (by positivity : 0 < (m:ℝ)*η^2)).mpr
    linarith only [(div_le_iff₀ (sq_pos_of_pos hη)).mp hsize]
  have hfail := (D.standaloneScore_failure g hq hm hη hT hgain hM hcap.le).trans hsample
  rw [hedge] at hfail
  refine ⟨D.standaloneScore_bounded hm hT,?_⟩
  let law := Law.pi (fun _ : Fin m => D.trialLaw g hq)
  let B (draws : Fin m → DetectorTrial H Seed q) :=
    correlation g.mean (D.standaloneScore T draws) < η^2/(8*M₂)
  let G (draws : Fin m → DetectorTrial H Seed q) :=
    η^2/(8*M₂) ≤ correlation g.mean (D.standaloneScore T draws)
  have hcomp (draws) : indicator G draws+indicator B draws = 1 := by
    unfold indicator G B
    by_cases h : η^2/(8*M₂) ≤ correlation g.mean (D.standaloneScore T draws)
    · simp [h,not_lt_of_ge h]
    · simp [h,lt_of_not_ge h]
  have h1 : law.expect (indicator G)+law.expect (indicator B) = 1 := by
    rw [←Law.expect_add]
    simp_rw [hcomp,Law.expect_const]
  change 3/4 ≤ law.expect (indicator G)
  linarith only [h1,hfail]

end AdaptiveDetector
end
end LeanPapers.LowRankCuts
