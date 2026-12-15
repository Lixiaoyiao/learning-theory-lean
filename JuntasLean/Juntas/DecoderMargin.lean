import Juntas.TwentyOne
import Juntas.CappedDecoder
import Juntas.DecoderCost

/-! Remaining slack after finite precision and omitting a global
column-independence check in the distinguisher. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding

theorem recovery_margin {x y p q e a v o b h l m : ℝ}
    (hm : 0 < m) (hl : 0 ≤ l) (hu : l ≤ 2)
    (hh : 99/100*(66/100-2*h-e-v*(m*l)) - a + x*(99/100*(m*l)) ≤ p)
    (hg : |x-y| ≤ o) (hr : p-q ≤ b)
    (h₁ : h ≤ 1/100) (h₂ : e ≤ 1/100) (h₃ : a ≤ 1/100)
    (h₄ : (v+o)*m ≤ 1/100) (h₅ : b ≤ 1/100) :
    1/2 < q ∨ 1/(40*m) ≤ |y| := by
  by_cases hy : 1/(40*m) ≤ |y|
  · exact .inr hy
  left
  have hb := (abs_lt.mp (lt_of_not_ge hy)).1
  rw [← neg_div,div_lt_iff₀ (by positivity)] at hb
  have hc : -(1/40+1/100) ≤ (x-v)*m := by
    linarith only [h₄,hb,mul_le_mul_of_nonneg_right (abs_le.mp hg).1 hm.le]
  have hL := mul_le_mul_of_nonneg_right hc hl
  linarith only [hL,hu,h₁,h₂,h₃,h₅,hh,hr]

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {u k : ℕ} [Nonempty (Weight (Fin (population u)) k)]

theorem recovery_stable {c : Codec K} (hk : 32 ≤ k)
    {P Q : Search K u k} {ε : ℝ} (h : ∀ A B, Close ε (P A B) (Q A B)) :
    averageRecovery c hk P - averageRecovery c hk Q ≤ ε := by
  apply le_trans (le_abs_self _)
  apply Law.mean_abs_diff
  intro e
  apply Law.mean_abs_diff
  intro H
  apply Law.mean_abs_diff
  intro A
  rw [← Law.prob_point,← Law.prob_point]
  exact (h A _).event _

variable [Module F2 K] [Nonempty (Fin k)] {X Ω : Type} [Fintype X] [Fintype Ω] {m : ℕ}
    {c : Codec K} {S : Book c u k}
    (w : Wire (Fin (population u)) (Fin (k/2)) (Fin (padLength u k)) (Fin (bitLength u)))
    (ν : Law Ω) (eval : X → Cube (Fin (bitLength u)) → Ω → Bool)
    (A : Learner (Cube (Fin (bitLength u))) X m)
    (W : Kit S (3*u))

theorem bounded_recovery (hk : 32 ≤ k) (t : ℕ) :
    averageRecovery c hk (decoder w ν eval A S t) -
      averageRecovery c hk (W.solve w ν eval A (population u) t) ≤
      trialError (population u) (guesses k) k m (population u) := by
  apply recovery_stable hk
  intro P B
  have h := W.solve_close w ν eval A (population u) t P B
  rw [guess_count c,Fintype.card_fin,Fintype.card_fin] at h
  exact h.symm

end Juntas.Decoding
