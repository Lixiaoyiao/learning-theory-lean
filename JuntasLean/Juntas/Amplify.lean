import Juntas.Bernoulli
import Juntas.Batch
import Juntas.Concentration

/-! Amplification by comparing an experiment to independent simulated
null trials. The test sees one randomized acceptance bit per run. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Juntas
variable {X : Type} [Fintype X] {D : X → ℝ} (hd : Test D)

def trial (hd : Test D) (x : X) := coin (D x) (hd x).1 (hd x).2

def compareTrial (hd : Test D) (ν : Law X) (x : X) :=
  (trial hd x).prodLaw (ν.bind (trial hd))

def bitValue (b : Bool) : ℝ := if b then 1 else 0
def differenceBit (z : Bool × Bool) := bitValue z.1 - bitValue z.2

omit [Fintype X] in
theorem trial_value (x : X) : (trial hd x).mean bitValue = D x := by
  simp [trial,Law.mean,coin,bitValue]

theorem compare_value (μ ν : Law X) :
    (μ.bind (compareTrial hd ν)).mean differenceBit = μ.mean D - ν.mean D := by
  rw [Law.mean_bind]
  simp only [compareTrial,Law.mean_prodLaw,differenceBit,Law.mean_sub,Law.mean_const,
    Law.mean_bind,trial_value]

theorem difference_range (z : Bool × Bool) : |differenceBit z - 0| ≤ 1 := by
  rcases z with ⟨_|_,_|_⟩ <;> norm_num [differenceBit,bitValue]

def amplify (hd : Test D) (ν : Law X) (γ : ℝ) (t : ℕ) (xs : Fin t → X) :=
  (Law.piLaw fun i => compareTrial hd ν (xs i)).prob
    (fun ys => γ < empirical differenceBit ys)

theorem amplify_valid (ν : Law X) (γ : ℝ) (t : ℕ) : Test (amplify hd ν γ t) :=
  fun _ => ⟨Law.prob_nonneg _ _,Law.prob_le_one _ _⟩

theorem amplify_law (μ ν : Law X) (γ : ℝ) (t : ℕ) :
    (μ.iid t).mean (amplify hd ν γ t) =
      ((μ.bind (compareTrial hd ν)).iid t).prob (fun ys => γ < empirical differenceBit ys) := by
  rw [Law.iid_bind,Law.prob_bind]; rfl

def ampLoss (t : ℕ) (γ : ℝ) := exp (-(t:ℝ)*γ^2/2)

theorem amplify_planted (μ ν : Law X) {γ : ℝ} {t : ℕ} (ht : 0 < t) (hγ : 0 < γ)
    (hgap : 2*γ ≤ μ.mean D - ν.mean D) :
    1 - ampLoss t γ ≤ (μ.iid t).mean (amplify hd ν γ t) := by
  rw [amplify_law]
  apply Law.prob_compl_le
  let p := μ.bind (compareTrial hd ν)
  have hh := p.lower_tail difference_range (by norm_num) hγ ht
  simp only [one_pow,mul_one] at hh
  refine le_trans (Law.prob_mono _ ?_) hh
  intro xs hx
  rw [show p.mean differenceBit = _ from compare_value hd μ ν]
  linarith [le_of_not_gt hx]

theorem amplify_null (ν : Law X) {γ : ℝ} {t : ℕ} (ht : 0 < t) (hγ : 0 < γ) :
    (ν.iid t).mean (amplify hd ν γ t) ≤ ampLoss t γ := by
  rw [amplify_law]
  have hh := (ν.bind (compareTrial hd ν)).upper_tail difference_range (by norm_num) hγ ht
  simp only [one_pow,mul_one,compare_value,sub_self,zero_add] at hh
  exact le_trans (Law.prob_mono _ fun _ hx => le_of_lt hx) hh

theorem amp_budget {γ : ℝ} {δ : ℝ} {t : ℕ} (hδ : 0 < δ)
    (ht : 2 * log (1/δ) ≤ t * γ^2) : ampLoss t γ ≤ δ := by
  rw [ampLoss,← Real.le_log_iff_exp_le hδ]
  rw [one_div,Real.log_inv] at ht
  linarith

end Juntas
