import Juntas.Redraw
import Juntas.CompareTests
import Juntas.Repeat
import Juntas.RandomColumns

/-! Search from the particular per-secret validation gap. The fresh
batches for repetitions are shared between positions; only marginal
concentration and a union bound are required. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Juntas.XOR
variable {N : Type} [DecidableEq N] [Fintype N]
  {b m t : ℕ} {D : (Fin m → Fin b → Example (Cube N)) → ℝ}
  (hd : Test D)

abbrev Results (N : Type) (t : ℕ) := N → Fin t → Bool × Bool

def signals (t : ℕ) (hd : Test D)
    (y : Fin (t*(m*b)) → Example (Cube N)) :=
  Law.piLaw fun i => testSeries (Law.uniform _) t hd (redraw i) y

def estimate (r : Results N t) := univ.filter fun i => empirical payoff (r i) < 1/6

def locate (t : ℕ) (hd : Test D)
    (y : Fin (t*(m*b)) → Example (Cube N)) := (signals t hd y).map estimate

def nullRows (N : Type) [Fintype N] [DecidableEq N] :=
  Law.uniform (Example (Cube N))

def outcome (i : N) (μ : Law (Example (Cube N))) (hd : Test D) :=
  (foldTape (μ.bind (redraw i)) b m).bind (compare (foldTape (nullRows N) b m) hd)

theorem signal_marginal (μ : Law (Example (Cube N))) (i : N) (t : ℕ) :
    ((μ.iid (t*(m*b))).bind (signals t hd)).map (fun z => z i) =
      (outcome i μ hd).iid t := by
  refine Eq.trans ?_ (series_law (nullRows N) hd (redraw i) μ t)
  apply Law.ext_mean
  intro f
  rw [Law.mean_map,Law.mean_bind,Law.mean_bind]
  apply congrArg (Law.mean _)
  funext y
  rw [← Law.mean_map (signals t hd y) (fun z => z i) f,signals,Law.pi_marginal]
  rfl

variable {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1)
  {S : Finset N}

theorem expected_inside {i : N} (hi : i ∈ S) :
    (outcome i (sparseRow h₀ h₁ S) hd).mean payoff = 0 := by
  rw [outcome,redraw_inside h₀ h₁ hi,compare_mean,nullRows,sub_self]

theorem expected_outside {i : N} (hi : i ∉ S)
    (he : 1/3 < (foldTape (sparseRow h₀ h₁ S) b m).mean D -
      (foldTape (nullRows N) b m).mean D) :
    1/3 < (outcome i (sparseRow h₀ h₁ S) hd).mean payoff := by
  rw [outcome,redraw_outside h₀ h₁ hi,compare_mean]
  exact he

def failRate (n t : ℕ) := (n:ℝ) * (2 * exp (-(t:ℝ) / 72))

theorem locate_success (ht : 0 < t)
    (he : 1/3 < (foldTape (sparseRow h₀ h₁ S) b m).mean D -
      (foldTape (nullRows N) b m).mean D) :
    1-failRate (Fintype.card N) t ≤
      (((sparseRow h₀ h₁ S).iid (t*(m*b))).bind (locate t hd)).prob (fun z => z = S) := by
  let μ := sparseRow h₀ h₁ S
  let ρ := (μ.iid (t*(m*b))).bind (signals t hd)
  let P (i : N) (z : Results N t) :=
    1/6 ≤ |empirical payoff (z i) - (outcome i μ hd).mean payoff|
  have hh (i : N) : ρ.prob (P i) ≤ 2*exp (-(t:ℝ)/72) := by
    have h := (outcome i μ hd).hoeffding payoff_bound (by norm_num)
      (by norm_num : (0:ℝ) < 1/6) ht
    rw [← signal_marginal hd μ i,Law.prob_map] at h
    exact h.trans_eq (by congr 2; ring)
  have hsum := finite_union ρ univ P (fun i _ => hh i)
  rw [card_univ] at hsum
  have hu : ((μ.iid (t*(m*b))).bind (locate t hd)) = ρ.map estimate := by
    apply Law.ext_mean
    intro f
    simp only [locate,ρ,Law.mean_bind,Law.mean_map]
  rw [hu,Law.prob_map]
  apply Law.prob_compl_le
  refine le_trans (ρ.prob_mono ?_) hsum
  intro z hn
  by_contra ha
  apply hn
  ext i
  have hp : ¬ P i z := fun h => ha ⟨i,mem_univ _,h⟩
  unfold P μ at hp
  obtain ⟨h₁',h₂'⟩ := abs_lt.mp (lt_of_not_ge hp)
  simp only [estimate,mem_filter,mem_univ,true_and]
  by_cases hi : i ∈ S
  · exact iff_of_true (by linarith [expected_inside hd h₀ h₁ hi]) hi
  exact iff_of_false (by linarith [expected_outside hd h₀ h₁ hi he]) hi

end Juntas.XOR
