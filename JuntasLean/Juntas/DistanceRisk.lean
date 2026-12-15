import Juntas.Chart
import Juntas.SymbolShell
import Juntas.QarySize

/-! Volume bound for the distance event, in natural logarithms. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Juntas.Decoding
variable {K J L : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] {s : ℕ} {x : ℝ}

def ballCost (q k : ℕ) (x : ℝ) :=
  ((k:ℝ)+1)*(exp (k*qaryEntropy q x) / (q:ℝ)^k)

def distanceFailure (q k l : ℕ) (x : ℝ) := (q:ℝ)^l * ballCost q k x

theorem small_shell (hx : x ≤ 1 - 1 / (Fintype.card K:ℝ))
    (hs : ∀ j < s, (j:ℝ) ≤ Fintype.card J * x)
    (hk : s ≤ Fintype.card J) :
    (Law.uniform (J → K)).prob (fun y => (support y).card < s) ≤
      ballCost (Fintype.card K) (Fintype.card J) x := by
  let q := Fintype.card K
  let k := Fintype.card J
  let R (j : ℕ) (y : J → K) := (support y).card = j ∧ (∅ : Finset J) ⊆ support y
  have hq : 2 ≤ q := Fintype.one_lt_card
  have he (j) (hj : j ∈ range s) : (Law.uniform _).prob (R j) ≤
      exp (k*qaryEntropy q x)/(q:ℝ)^k := by
    have hj' := mem_range.mp hj
    have hh := hj'.trans_le hk
    have hn : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from (Nat.zero_le j).trans_lt hh)
    have hy : (j:ℝ)/k ≤ x := (div_le_iff₀ hn).mpr (by rw [mul_comm]; exact hs j hj')
    have hp : 0 ≤ (j:ℝ)/k := by positivity
    have hm := (qaryEntropy_strictMonoOn hq).monotoneOn
      (show (j:ℝ)/k ∈ Set.Icc 0 (1-1/(q:ℝ)) from ⟨hp,hy.trans hx⟩) ⟨hp.trans hy,hx⟩ hy
    unfold R
    rw [shell_probability _ (by simp : (∅ : Finset J).card ≤ j),card_empty,Nat.sub_zero,Nat.sub_zero]
    exact div_le_div_of_nonneg_right ((shell_bounds hq hh).2.trans
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm (by positivity)))) (by positivity)
  refine le_trans (Law.prob_mono _ ?_) ((finite_union _ _ R he).trans ?_)
  · intro y hy
    exact ⟨_,mem_range.mpr hy,rfl,empty_subset _⟩
  rw [card_range]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast hk.trans (Nat.le_succ _) : (s:ℝ) ≤ Fintype.card J+1) (by positivity)

theorem distance_bound (hx : x ≤ 1 - 1 / (Fintype.card K:ℝ))
    (hs : ∀ j < s, (j:ℝ) ≤ Fintype.card J * x) (hk : s ≤ Fintype.card J) :
    (Law.uniform (J → L → K)).prob (fun H => ¬Distant H s) ≤
      distanceFailure (Fintype.card K) (Fintype.card J) (Fintype.card L) x := by
  let R (v : L → K) (H : J → L → K) :=
    v ≠ 0 ∧ (support (imageVector H v)).card < s
  have he (v) : (Law.uniform _).prob (R v) ≤ ballCost (Fintype.card K) (Fintype.card J) x := by
    by_cases hv : v = 0
    · simp only [R,hv,ne_eq,not_true_eq_false,false_and,Law.prob,if_false,Law.mean_const]
      unfold ballCost; positivity
    refine le_trans (Law.prob_mono _ (Q := fun H =>
      (support (imageVector H v)).card < s) (fun _ h => h.2)) ?_
    rw [← Law.prob_map _ (fun H => imageVector H v)
      (fun z => (support z).card < s),uniform_word hv]
    exact small_shell hx hs hk
  refine le_trans (Law.prob_mono _ ?_) ((finite_union _ univ R (fun v _ => he v)).trans ?_)
  · intro H h
    unfold Distant at h
    push Not at h
    obtain ⟨v,hv,h⟩ := h
    exact ⟨v,mem_univ _,hv,h⟩
  rw [card_univ,Fintype.card_fun,Nat.cast_pow,distanceFailure]

end Juntas.Decoding
