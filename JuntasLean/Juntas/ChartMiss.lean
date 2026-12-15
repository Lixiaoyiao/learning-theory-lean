import Juntas.Chart
import Juntas.PairwiseTrials

/-! A missed witness is charged to the variance of its count on the
chart. The predicate on words is arbitrary. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding
variable {K J L : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J]
    [Fintype L] [DecidableEq L] (a : L) (P : (J → K) → Prop)

theorem chart_miss (h : 0 < (chart a K).card * (Law.uniform _).prob P) :
    (Law.uniform (J → L → K)).prob
      (fun H => ¬∃ v : L → K, v ≠ 0 ∧ P (imageVector H v)) ≤
    1 / ((chart a K).card * (Law.uniform _).prob P) := by
  let f (x : J → K) := if P x then (1:ℝ) else 0
  let G (H : J → L → K) (v : L → K) := f (imageVector H v)
  let μ := Law.uniform (J → L → K)
  let p := (Law.uniform _).prob P
  have he (v : L → K) (hv : v ∈ chart a K) : μ.mean (fun H => G H v) = p := by
    change μ.mean (fun H => f (imageVector H v)) = _
    rw [← Law.mean_map μ (fun H => imageVector H v) f]
    unfold μ
    rw [uniform_word (chart_nonzero hv)]
    rfl
  have he₂ (v : L → K) (_ : v ∈ chart a K) (H) : G H v * G H v = G H v := by
    unfold G f
    split <;> simp
  have hi (v : L → K) (hv : v ∈ chart a K) (z : L → K) (hz : z ∈ chart a K)
      (hn : v ≠ z) : μ.mean (fun H => G H v * G H z) = p*p := by
    let test (v : (J → K) × (J → K)) := f v.1 * f v.2
    change μ.mean (fun H => test (imageVector H v,imageVector H z)) = _
    rw [← Law.mean_map μ (fun H => (imageVector H v,imageVector H z)) test]
    unfold μ
    rw [chart_pair hv hz hn,Law.mean_uniform,avg_prod]
    simp only [test,avg_mul,avg_mul_right]
    unfold p
    rw [Law.prob_uniform]
    rfl
  refine le_trans (μ.prob_mono ?_) (pairwise_miss μ _ G he he₂ hi h)
  intro H hh v hv
  exact if_neg (fun h => hh ⟨v,chart_nonzero hv,h⟩)

end Juntas.Decoding
