import Juntas.RandomColumns
import Juntas.SparseRows

/-! The finite-class principle, in the same randomized evaluation
model as the lower bounds. An arbitrary realizable sample distribution
is allowed. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Juntas.PAC
variable {X : Type} [Fintype X] {m : ℕ} {ε : ℝ}

def error (μ : Law (Example X)) (f : X → Bool) :=
  μ.prob fun p => f p.1 ≠ p.2

def fits (f : X → Bool) (z : Fin m → Example X) :=
  ∀ i, f (z i).1 = (z i).2

def MatchesClass (A : (Fin m → Example X) → X → Bool) (C : Finset (X → Bool)) :=
  ∀ z, ∀ f ∈ C, fits f z → A z ∈ C ∧ fits (A z) z

theorem consistent_risk (μ : Law (Example X)) (A : (Fin m → Example X) → X → Bool)
    (C : Finset (X → Bool))
    (h : ∀ z, 0 < (μ.iid m).w z → A z ∈ C ∧ fits (A z) z) :
    (μ.iid m).prob (fun z => ε < error μ (A z)) ≤
      C.card * exp (-(m:ℝ)*ε) := by
  let P (f : X → Bool) (z : Fin m → Example X) := ε < error μ f ∧ fits f z
  have he (f) : (μ.iid m).prob (P f) ≤ exp (-(m:ℝ)*ε) := by
    by_cases hf : ε < error μ f
    · refine le_trans ((μ.iid m).prob_mono (Q := fits f) (fun _ h => h.2)) ?_
      have ht : μ.prob (fun p => f p.1 = p.2) = 1 - error μ f := by
        simpa only [error,not_not] using (μ.prob_not (fun p => f p.1 ≠ p.2))
      unfold fits
      rw [μ.prob_iid_all (fun p => f p.1 = p.2),ht,neg_mul,← mul_neg,exp_nat_mul]
      refine pow_le_pow_left₀ (sub_nonneg.mpr (μ.prob_le_one _)) ?_ _
      unfold error at hf
      linarith [add_one_le_exp (-ε)]
    simp only [P,hf,false_and,Law.prob,if_false,Law.mean_const]
    exact (exp_pos _).le
  refine le_trans ?_ (finite_union _ C P (fun f _ => he f))
  unfold Law.prob Law.mean
  apply sum_le_sum
  intro z _
  rcases ((μ.iid m).nonneg z).eq_or_lt with he|hp
  · rw [← he,zero_mul,zero_mul]
  refine mul_le_mul_of_nonneg_left ?_ hp.le
  dsimp only
  split
  · rename_i hz
    rw [if_pos (show ∃ f ∈ C, P f z from ⟨A z,(h z hp).1,hz,(h z hp).2⟩)]
  split <;> norm_num

theorem consistent_uniform [Nonempty X] (f : X → Bool)
    (A : (Fin m → Example X) → X → Bool) (C : Finset (X → Bool))
    (h : ∀ z, fits f z → A z ∈ C ∧ fits (A z) z) :
    1-C.card * exp (-(m:ℝ)*ε) ≤ ((labeled f).iid m).prob
      (fun z => error (labeled f) (A z) ≤ ε) := by
  apply Law.prob_compl_le
  simp only [not_le]
  apply consistent_risk
  intro z hz
  apply h
  intro i
  have hh : (labeled f).w (z i) ≠ 0 := by
    intro he
    exact hz.ne' (prod_eq_zero (mem_univ i) he)
  by_contra hn
  apply hh
  rw [labeled,Law.map_w]
  have he (x : X) : (x,f x) ≠ z i := by rintro he; exact hn (by rw [← he])
  simp [Law.prob,he]

end Juntas.PAC
