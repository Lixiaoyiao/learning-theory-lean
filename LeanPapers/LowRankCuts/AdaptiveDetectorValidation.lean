import LeanPapers.LowRankCuts.AdaptiveDetectorPrediction

/-! Validation of a stored score on independent uniform labeled observations. -/

namespace LeanPapers.LowRankCuts

open LeanPapers.DirectSums.Risk (Law)
open scoped BigOperators Classical

noncomputable section

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

/-- One fresh uniform point with a conditionally independent true-mean label. -/
def detectorValidationLaw (g : SignedMeanOracle Ω) : Law (Ω × Bool) :=
  (detectorUniformLaw Ω).mix (fun x =>
    (signedLabelLaw (g.mean x) (g.bounded x)).map (fun b => (x,b)))

def detectorValidationObservation (score : Ω → ℝ) (z : Ω × Bool) : ℝ :=
  bitValue z.2*score z.1

theorem detectorValidationObservation_expect (g : SignedMeanOracle Ω) (score : Ω → ℝ) :
    (detectorValidationLaw g).expect (detectorValidationObservation score) = correlation g.mean score := by
  unfold detectorValidationLaw detectorValidationObservation
  rw [Law.expect_mix, detectorUniformLaw_expect]
  unfold correlation
  congr 1
  funext x
  rw [Law.expect_map,signedLabelLaw_expect]
  change forcedAcceptance (g.mean x) (bitValue true*score x) (bitValue false*score x) = _
  simp only [bitValue,if_true,Bool.false_eq_true,if_false,forcedAcceptance]
  ring

omit [Fintype Ω] [Nonempty Ω] in
theorem detectorValidationObservation_bounded (score : Ω → ℝ) (h : IsBounded score) :
    IsBounded (detectorValidationObservation score) := by
  intro z
  have hb : |bitValue z.2| = 1 := by cases z.2 <;> norm_num [bitValue]
  rw [detectorValidationObservation,abs_mul,hb,one_mul]
  exact h _

def detectorValidate {m : ℕ} (score : Ω → ℝ) (z : Fin m → Ω × Bool) : ℝ :=
  iidFiniteMean (detectorValidationObservation score) z

/-- A deviation by more than `η` on independent validation exceeds the
allowed probability by at most the Chebyshev rate. -/
theorem detectorValidate_failure (g : SignedMeanOracle Ω) (score : Ω → ℝ) (hs : IsBounded score)
    {m : ℕ} (hm : 0 < m) {η : ℝ} (hη : 0 < η) :
    (Law.pi (fun _ : Fin m => detectorValidationLaw g)).expect
      (indicator (fun z => η < |detectorValidate score z-correlation g.mean score|)) ≤
      1/((m:ℝ)*η^2) := by
  let P := detectorValidationLaw g
  let f := detectorValidationObservation score
  let tape := Law.pi (fun _ : Fin m => P)
  let ξ (z : Fin m → Ω × Bool) := detectorValidate score z-correlation g.mean score
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hMoment : tape.expect (fun z => (ξ z)^2) ≤ 1/(m:ℝ) := by
    unfold ξ
    rw [←detectorValidationObservation_expect g score]
    change (Law.pi (fun _ : Fin m => P)).expect (fun z => (iidFiniteMean f z-P.expect f)^2) ≤ _
    rw [iidFiniteMean_variance P f hm]
    apply div_le_div_of_nonneg_right _ hm'.le
    have hf : P.expect (fun z => f z^2) ≤ 1 := by
      apply Law.expect_le_one
      intro z
      rw [←sq_abs,←one_pow 2]
      exact pow_le_pow_left₀ (abs_nonneg _) (detectorValidationObservation_bounded score hs z) 2
    linarith only [hf,sq_nonneg (P.expect f)]
  have hpoint (z : Fin m → Ω × Bool) : (η^2)*indicator (fun r => η < |ξ r|) z ≤ (ξ z)^2 := by
    unfold indicator
    split
    · rename_i h
      rw [mul_one,←sq_abs (ξ z)]
      exact pow_le_pow_left₀ hη.le h.le 2
    · rw [mul_zero]
      exact sq_nonneg _
  have h := (tape.expect_mono hpoint).trans hMoment
  rw [Law.expect_mul_left] at h
  have hbad : tape.expect (indicator (fun r => η < |ξ r|)) ≤
      (1/(m:ℝ))/η^2 := by
    apply (le_div_iff₀ (by positivity : 0 < η^2)).mpr
    simpa only [mul_comm _ (η^2)] using h
  simpa only [div_div] using hbad

end
end LeanPapers.LowRankCuts
