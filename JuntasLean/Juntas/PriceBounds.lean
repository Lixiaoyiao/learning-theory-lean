import Juntas.DecodeBounds

/-! Finite bounds on the total signed mass and the column independence
failure at N = 2^(8u), d = 2^(6u). -/
noncomputable section
open Finset Real
namespace Juntas.Decoding
variable {u k : ℕ}

set_option exponentiation.threshold 1024 in
theorem inverse_bound (hu : 512 ≤ u) :
    (1/(1-2*rate u))^512 ≤ 2 := by
  have h₀ := rate_positive u
  have h₁ := rate_tiny hu
  have hh := one_add_mul_le_pow (show -2 ≤ -(2*rate u) by linarith) 512
  have he : 1/2 ≤ (1-2*rate u)^512 := by
    rw [sub_eq_add_neg]
    apply le_trans _ hh
    push_cast
    linarith only [h₁]
  rw [div_pow,one_pow]
  have ht := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/2) he
  exact ht.trans (by norm_num)

theorem rate_cube (u : ℕ) :
    (population u:ℝ) * rate u ^ 3 = 1/2^u := by
  unfold population rate
  push_cast
  rw [div_pow,one_pow,← pow_mul,show 3*u*3 = 8*u+u by ring,pow_add]
  field_simp

set_option exponentiation.threshold 1024 in
theorem signed_price_small (hu : 512 ≤ u) {n : ℕ} (hn : n ≤ population u) :
    exp (n * excess 512 (rate u)) ≤ 2 := by
  have hη := rate_positive u
  have hh : 0 < 1 - 2*rate u := by linarith [rate_tiny hu]
  have hl : 1/(2:ℝ)^u ≤ 1/2^32 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have h₀ : (n:ℝ) ≤ population u := by exact_mod_cast hn
  have h₁ : ((Nat.choose 512 3):ℝ) ≤ 512^3 := by exact_mod_cast Nat.choose_le_pow 512 3
  have he : (n:ℝ) * excess 512 (rate u) ≤ 1/2 := by
    unfold excess
    calc
      _ ≤ (population u:ℝ) * (2*512^3*rate u^3*2) := by
          have hi := inverse_bound hu
          have ha := mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2)
          have hb := mul_le_mul_of_nonneg_right ha (pow_nonneg hη.le 3)
          have ht : 0 ≤ ((Nat.choose 512 3):ℝ) := Nat.cast_nonneg _
          have hx : 0 ≤ (1/(1-2*rate u))^512 := pow_nonneg (one_div_pos.mpr hh).le _
          exact mul_le_mul h₀ (mul_le_mul hb hi hx (by positivity))
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht)
              (pow_nonneg hη.le 3)) hx) (Nat.cast_nonneg _)
      _ ≤ _ := by linarith only [rate_cube u,hl]
  generalize (n:ℝ)*excess 512 (rate u) = b at he ⊢
  have ht := add_one_le_exp (-b)
  rw [exp_neg,← one_div] at ht
  have hs : (1:ℝ)/2 ≤ 1/exp b := by linarith only [he,ht]
  rw [le_div_iff₀ (exp_pos _)] at hs
  linarith only [hs]

theorem room_exponent (hu : 16 ≤ u) (hk : k ≤ 8*u) :
    (2*k) * (8*u+514) + 7 ≤ dimension u := by
  have h₁ : u*u ≤ 2^(2*u) := by
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul (Nat.lt_two_pow_self).le (Nat.lt_two_pow_self).le
  have h₂ : 2^14 * (u*u) ≤ dimension u := by
    refine le_trans (Nat.mul_le_mul_left _ h₁) ?_
    rw [← pow_add,dimension]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  nlinarith

set_option exponentiation.threshold 1024 in
theorem column_exponent (hu : 16 ≤ u) (hk : k ≤ 8*u) :
    relationCount (population u) (2^512) (2*k) * 2^7 ≤ (2^512)^height u k := by
  let t := 2*k
  have hh : t ≤ 2^t := (Nat.lt_two_pow_self).le
  have hp : population u + 1 ≤ 2^(8*u+1) := by
    unfold population
    rw [pow_succ]
    have : 0 < 2^(8*u) := by positivity
    omega
  have ht := Nat.mul_le_mul hh
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right (2^512) hp) t)
  refine le_trans (Nat.mul_le_mul_right _ ((relation_bound _ _ _).trans ht)) ?_
  rw [← pow_add,← pow_mul,← pow_add,← pow_add,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have he := room_exponent hu hk
  unfold t height
  linarith

set_option exponentiation.threshold 1024 in
theorem column_risk {K N D : Type} [Field K] [Fintype K] [Fintype N] [Fintype D]
    [DecidableEq D] (c : Codec K) (hu : 16 ≤ u) (hk : k ≤ 8*u)
    (hn : Fintype.card N = population u) (hd : Fintype.card D = height u k) :
    rankRisk K N D k ≤ 1/100 := by
  rw [rankRisk,Fintype.card_fun,hn,hd,c.cardinal]
  have hh := column_exponent hu hk
  have ht : relationCount (population u) (2^512) (2*k) * 100 ≤ (2^512)^height u k :=
    (Nat.mul_le_mul_left _ (by decide : 100 ≤ 2^7)).trans hh
  rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  exact_mod_cast ht

end Juntas.Decoding
