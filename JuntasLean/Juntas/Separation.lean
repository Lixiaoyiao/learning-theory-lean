import Juntas.Syndrome
import Juntas.RandomColumns

/-! Lemma 22: the high-probability separation event for the random
systematic map, including conditioning the rows to be nonzero. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding
variable {K J L : Type} [Field K] [Fintype J] [DecidableEq J]

def systematic (H : J → L → K) : (J ⊕ L → K) →+ (L → K) where
  toFun x := applyRows H (x ∘ Sum.inl) + x ∘ Sum.inr
  map_zero' := by simp [applyRows,Function.comp_def]; rfl
  map_add' x y := by
    ext i
    simp [applyRows,Function.comp_def,sum_apply,add_mul,sum_add_distrib]
    ring

variable [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]
  (c : Codec K)

omit [DecidableEq K] in
theorem systematic_zero (x : J ⊕ L → K) (hx : x ≠ 0) :
    (Law.uniform (J → L → K)).prob (fun H => systematic H x = 0) ≤
      1/(Fintype.card (L → K):ℝ) := by
  by_cases he : x ∘ Sum.inl = (0 : J → K)
  · have hn (H : J → L → K) : systematic H x ≠ 0 := by
      intro h
      have ht : x ∘ Sum.inr = (0 : L → K) := by
        change applyRows H (x ∘ Sum.inl) + x ∘ Sum.inr = 0 at h
        rw [he] at h
        simpa [applyRows] using h
      apply hx
      funext a
      cases a with
      | inl i => exact congrFun he i
      | inr i => exact congrFun ht i
    simp [Law.prob,hn]
  have ht := relation_probability _ he (-(x ∘ Sum.inr))
  apply le_of_eq
  refine Eq.trans ?_ ht
  apply Law.prob_congr
  intro H
  exact add_eq_zero_iff_eq_neg

def separationCost (k l : ℕ) : ℝ := (2:ℝ)^(150*(k+l)) / 2^(512*l)
def emptyRowCost (k l : ℕ) : ℝ := (k:ℝ) / 2^(512*l)

theorem separation_probability :
    (Law.uniform (J → L → K)).prob (fun H => ¬Separated c (systematic H)) ≤
      separationCost (Fintype.card J) (Fintype.card L) := by
  let P (x : J ⊕ L → K) (H : J → L → K) := x ≠ 0 ∧ systematic H x = 0
  have hp (x : J ⊕ L → K) : (Law.uniform _).prob (P x) ≤ 1 / (Fintype.card (L → K):ℝ) := by
    by_cases hx : x = 0
    · simp [P,hx,Law.prob]
    exact le_trans (Law.prob_mono _ fun _ h => h.2) (systematic_zero x hx)
  refine le_trans (Law.prob_mono _ ?_)
    ((finite_union _ (c.box (J ⊕ L) 26) P (fun x _ => hp x)).trans ?_)
  · intro H hn
    unfold Separated at hn
    push Not at hn
    obtain ⟨x,hx,he,hn⟩ := hn
    exact ⟨x,hx,hn,he⟩
  rw [separationCost,Fintype.card_fun,c.cardinal,← pow_mul,Nat.cast_pow,Nat.cast_ofNat,
    mul_one_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (by simpa only [Fintype.card_sum] using c.box_bound (I := J ⊕ L) :
    (c.box (J ⊕ L) 26).card ≤ 2^(150*(Fintype.card J+Fintype.card L)))

include c in
omit [DecidableEq K] in
theorem rows_positive :
    1-emptyRowCost (Fintype.card J) (Fintype.card L) ≤
      (Law.uniform (J → L → K)).prob NonzeroRows := by
  have h := nonzero_prob (J := J) (G := L → K)
  rw [Fintype.card_fun,c.cardinal,← pow_mul,Nat.cast_pow,Nat.cast_ofNat,
    mul_one_div] at h
  exact h

theorem separation_conditioned (h : 0 < (Law.uniform (J → L → K)).prob NonzeroRows)
    (h' : emptyRowCost (Fintype.card J) (Fintype.card L) < 1) :
    ((Law.uniform _).condition NonzeroRows h).prob
        (fun H => ¬Separated c (systematic H)) ≤
      separationCost (Fintype.card J) (Fintype.card L) /
        (1-emptyRowCost (Fintype.card J) (Fintype.card L)) := by
  refine le_trans (conditional_bound _ _ h _) ?_
  exact div_le_div₀ (by unfold separationCost; positivity) (separation_probability c)
    (by linarith) (rows_positive c)

theorem separation_exponent {k : ℕ} (hk : 32 ≤ k) :
    separationCost k (k/2) ≤ 1/(2:ℝ)^(23*k) := by
  unfold separationCost
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end Juntas.Decoding
