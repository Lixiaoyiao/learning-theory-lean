import Juntas.PairConfidence
import Juntas.Trajectory
import Mathlib.Data.Nat.Log

/-! Theorem 2, independent pairs and thinned trajectories with explicit
counts at every positive integer noise exponent. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : ℝ} {m r b : ℕ}

def spacing (n M : ℕ) := Nat.clog 2 (30*n*M)

theorem trajectory_exact (h₀ : 0 < ρ) (h₁ : ρ < 1) (hρ : ρ ≤ 1/2)
    {f : Cube ι → Bool} (hf : IsJunta f r) (hm : 0 < m)
    (hm' : 1728 * (Fintype.card ι : ℝ) ≤ m * (pairGap ρ r)^2) :
    let M := pairCount r m
    let j := spacing (Fintype.card ι) M
    2/3 ≤ (trajectory (noiseStep h₀.le h₁.le) j M (Law.uniform (Cube ι))).prob
      (fun z => learnPairTape ρ r m z (pairLabels f z) = f) := by
  let M := pairCount r m
  let j := spacing (Fintype.card ι) M
  have hj : 30 * Fintype.card ι * M ≤ 2^j := Nat.le_pow_clog (by decide) _
  have h := (spaced_pairs h₀.le h₁.le M j hρ hj).event
    (fun z => learnPairTape ρ r m z (pairLabels f z) = f)
  dsimp only
  linarith only [(abs_le.mp h).1,iid_pairs_strong h₀ h₁ hf hm hm']

theorem vanishing_correlation {f : Cube ι → Bool} (hf : IsJunta f r)
    (hb : 1 ≤ b) (hn : Fintype.card ι ≤ 2^(r+1)) :
    let m := pairedCount r b
    let ρ := (1:ℝ)/2^b
    let M := pairCount r m
    let j := spacing (Fintype.card ι) M
    ∃ (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1),
      (5/6 ≤ ((pairLaw ρ h₀ h₁ ι).iid M).prob
         (fun z => learnPairTape ρ r m z (pairLabels f z) = f)) ∧
      (2/3 ≤ (trajectory (noiseStep h₀ h₁) j M (Law.uniform (Cube ι))).prob
         (fun z => learnPairTape ρ r m z (pairLabels f z) = f)) := by
  have hx : (2:ℝ) ≤ 2^b := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hb
  have hp : (0:ℝ) < 1/2^b := by positivity
  have hρ := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) hx
  have hu : (1:ℝ)/2^b < 1 := by linarith
  have hm : 0 < pairedCount r b := by unfold pairedCount; positivity
  have hh := pairedCount_sufficient hb hn
  exact ⟨hp.le,hu.le,iid_pairs_strong hp hu hf hm hh,trajectory_exact hp hu hρ hf hm hh⟩

end Juntas
