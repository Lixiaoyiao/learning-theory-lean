import Juntas.DualWords
import Juntas.RandomColumns

/-! The binary Hamming-volume bound for the pullback weight. Integer
powers avoid a numerical approximation to binary entropy. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding

set_option exponentiation.threshold 6000 in
theorem tenth_ball (J : Type) [Fintype J] [DecidableEq J] :
    (ball (J × Bits) (512*Fintype.card J/10)).card ≤ 2^(246*Fintype.card J) := by
  let k := Fintype.card J
  let S := ball (J × Bits) (512*k/10)
  have h : S.card*9^(512*k) ≤ 9^(512*k/10)*10^(512*k) := by
    have hh := ball_bound (J × Bits) (512*k/10) 9 (by decide)
    rw [Fintype.card_prod,Fintype.card_fin,mul_comm (Fintype.card J)] at hh
    exact hh
  have h₀ : 9^512 * 10^5120 ≤ 2^2460 * 9^(5120:ℕ) := by decide +kernel
  have he := Nat.pow_le_pow_left h 10
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul] at he
  have hp := Nat.pow_le_pow_left h₀ k
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul] at hp
  have h' : S.card^10 * 9^(5120*k) ≤ 2^(2460*k)*9^(5120*k) := by
    rw [show 5120*k = 512*k*10 by ring]
    refine he.trans ?_
    rw [show 512*k*10 = 5120*k by ring]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
      (by decide : 0 < 9) (show 512*k/10*10 ≤ 512*k by omega))) hp
  have hx := Nat.le_of_mul_le_mul_right h' (by positivity)
  rw [show 2460*k = 246*k*10 by ring,pow_mul] at hx
  exact le_of_pow_le_pow_left₀ (by decide : 10 ≠ 0) (by positivity : 0 ≤ 2^(246*k)) hx

variable {K J L : Type} [Field K] [Fintype K] [Module F2 K]
  [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
    (c : Codec K)

def Heavy (H : J → L → K) :=
  ∀ l : Dual2 (L → K), l ≠ 0 → 512*Fintype.card J ≤ 10 * wt (pullArray c l H)

theorem array_small {l : Dual2 (L → K)} (hl : l ≠ 0) :
    (Law.uniform (J → L → K)).prob
      (fun H => 10*wt (pullArray c l H) < 512 * Fintype.card J) ≤
      (2:ℝ)^(246*Fintype.card J) / 2^(512*Fintype.card J) := by
  let S := ball (J × Bits) (512*Fintype.card J/10)
  have hp (H : J → L → K) (h : 10*wt (pullArray c l H) < 512*Fintype.card J) :
      pullArray c l H ∈ S := mem_filter.mpr ⟨mem_univ _,by omega⟩
  refine le_trans (Law.prob_mono _ hp) ?_
  rw [← Law.prob_map _ (pullArray c l) (fun x => x ∈ S),uniform_array c l hl]
  refine le_trans (b := (Law.uniform _).prob (fun x => ∃ z ∈ S, x = z))
    (Law.prob_mono _ (fun x hx => ⟨x,hx,rfl⟩)) ?_
  refine le_trans (finite_union _ S (fun z x => x = z)
    (d := 1/(Fintype.card (Cube (J × Bits)) : ℝ))
    (fun z _ => by rw [Law.prob_point]; exact le_rfl)) ?_
  rw [mul_one_div]
  have he : Fintype.card (Cube (J × Bits)) = 2^(512*Fintype.card J) := by
    simp only [Cube,Fintype.card_fun,Fintype.card_bool,Fintype.card_prod,Fintype.card_fin,mul_comm]
  rw [he,Nat.cast_pow,Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (by exact_mod_cast tenth_ball J) (by positivity)

set_option exponentiation.threshold 1024 in
theorem heavy_probability (hl : 2*Fintype.card L ≤ Fintype.card J) :
    (Law.uniform (J → L → K)).prob (fun H => ¬Heavy c H) ≤ 1/(2:ℝ)^(10*Fintype.card J) := by
  let P (l : Dual2 (L → K)) (H : J → L → K) :=
    l ≠ 0 ∧ 10*wt (pullArray c l H) < 512*Fintype.card J
  have hp (l) : (Law.uniform _).prob (P l) ≤
      (2:ℝ)^(246*Fintype.card J) / 2^(512*Fintype.card J) := by
    by_cases he : l = 0
    · simp only [P,he,ne_eq,not_true_eq_false,false_and,Law.prob,if_false,Law.mean_const]
      positivity
    exact le_trans (Law.prob_mono _ (fun _ h => h.2)) (array_small c he)
  refine le_trans (Law.prob_mono _ ?_) ((finite_union _ univ P (fun l _ => hp l)).trans ?_)
  · intro H hH
    unfold Heavy at hH
    push Not at hH
    obtain ⟨l,h₁,h₂⟩ := hH
    exact ⟨l,mem_univ _,h₁,h₂⟩
  rw [card_univ,card_dual,Fintype.card_fun,c.cardinal,← pow_mul,Nat.cast_pow,
    Nat.cast_ofNat,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    ← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end Juntas.Decoding
