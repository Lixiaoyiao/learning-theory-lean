import Juntas.ExpectedWitness
import Juntas.ChartMiss
import Juntas.TwentyOne

/-! Finite bounds for Lemma 27, including the cost of conditioning the
rows of H to be nonzero. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Juntas.Decoding
variable {K J L : Type} [Field K] [Fintype K] [DecidableEq K]
    [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
    {w s k : ℕ} {x : ℝ}

def coverageFailure (q k l w : ℕ) := k / expectedFloor q k l w

theorem coverage_bound (a : L) (hw : 0 < w) (hk : w < Fintype.card J) :
    (Law.uniform (J → L → K)).prob (fun H => ¬Covers H w) ≤
      coverageFailure (Fintype.card K) (Fintype.card J) (Fintype.card L) w := by
  let P (i : J) (H : J → L → K) := ¬ ∃ v : L → K, v ≠ 0 ∧ atIndex w i (imageVector H v)
  let E := expectedFloor (Fintype.card K) (Fintype.card J) (Fintype.card L) w
  have h₀ : 0 < E := by
    have hj := hw.trans hk
    unfold E expectedFloor
    positivity
  have he (i : J) : (Law.uniform _).prob (P i) ≤ 1/E := by
    have hh := estimate_expected (K := K) a i hw hk
    exact (chart_miss a (atIndex w i) (h₀.trans_le hh)).trans (one_div_le_one_div_of_le h₀ hh)
  refine le_trans (Law.prob_mono _ ?_) ((finite_union _ univ P (fun i _ => he i)).trans ?_)
  · intro H hn
    by_contra hp
    apply hn
    intro i
    exact of_not_not (fun h => hp ⟨i,mem_univ _,h⟩)
  rw [card_univ,mul_one_div]
  exact le_rfl

def codeRisk (q k w : ℕ) (x : ℝ) :=
  2*(distanceFailure q k (k/2) x + coverageFailure q k (k/2) w)

theorem distance_coverage (c : Codec K) (hk : 32 ≤ k) (hw : 0 < w) (hw' : w < k)
    (hx : x ≤ 1 - 1 / (Fintype.card K:ℝ))
    (hs : ∀ j < s, (j:ℝ) ≤ k * x) (hs' : s ≤ k) :
    (values c hk).prob (fun H => ¬(Distant H s ∧ Covers H w)) ≤
      codeRisk (Fintype.card K) k w x := by
  let U := Law.uniform (Fin k → Fin (k/2) → K)
  have hb : 1/2 ≤ U.prob NonzeroRows := by
    have hr := rows_positive (J := Fin k) (L := Fin (k/2)) c
    rw [Fintype.card_fin,Fintype.card_fin] at hr
    exact le_trans (by linarith [tiny_empty hk]) hr
  have hd := distance_bound (J := Fin k) (L := Fin (k/2)) (s := s)
    hx (by simpa using hs) (by simpa using hs')
  have hc := coverage_bound (K := K) (J := Fin k) (⟨0,by omega⟩ : Fin (k/2))
    hw (by simpa using hw')
  rw [Fintype.card_fin,Fintype.card_fin] at hd hc
  refine le_trans (conditional_bound _ _ (legal_positive c hk) _)
    (le_trans (div_le_div₀ (add_nonneg ((Law.prob_nonneg _ _).trans hd) ((Law.prob_nonneg _ _).trans hc)) ?_ (by norm_num : (0:ℝ)<1/2) hb)
      (le_of_eq ?_))
  · refine le_trans (U.prob_mono ?_) ((U.prob_or _ _).trans (add_le_add hd hc))
    exact fun _ h => not_and_or.mp h
  unfold codeRisk; ring

end Juntas.Decoding
