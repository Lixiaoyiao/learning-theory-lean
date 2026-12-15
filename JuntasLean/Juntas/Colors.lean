import Juntas.Batch
import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Random colors and exact finite success probability, without a
prescribed ordering of the nonzero rows. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Juntas.Decoding

variable {J O N : Type} [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]
  [Fintype N] [DecidableEq N] [Nonempty J]

abbrev Arrangement (J O N : Type) := (J ⊕ O) ≃ N

def inSet (e : Arrangement J O N) (c : N → J) (j : J) := c (e (.inl j))
def colorsGood (e : Arrangement J O N) (c : N → J) := Function.Bijective (inSet e c)

def ungroup (e : Arrangement J O N) (X : Type) : (N → X) ≃ ((J → X) × (O → X)) where
  toFun x := (fun j => x (e (.inl j)),fun o => x (e (.inr o)))
  invFun z n := Sum.elim z.1 z.2 (e.symm n)
  left_inv x := by
    funext i
    obtain ⟨a,rfl⟩ := e.surjective i
    cases a <;> simp
  right_inv z := by ext <;> simp

theorem uniform_colors (e : Arrangement J O N) :
    (Law.uniform (N → J)).map (inSet e) = Law.uniform _ := by
  apply Law.ext_mean
  intro g
  rw [Law.mean_map,Law.mean_uniform,Law.mean_uniform]
  refine Eq.trans (avg_equiv (ungroup e J) _ (fun z => g z.1) (fun _ => rfl)) ?_
  rw [avg_prod]
  simp_rw [avg_const]

def colorChance (k : ℕ) : ℝ := (k.factorial:ℝ)/k^k
theorem permutation_mass (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] :
    (Law.uniform (J → J)).prob Function.Bijective = colorChance (Fintype.card J) := by
  let F := univ.filter (fun z : J → J => Function.Bijective z)
  have he : F.card = (univ : Finset (Equiv.Perm J)).card := by
    symm
    apply card_bij (fun (e : Equiv.Perm J) _ => (e : J → J))
    · exact fun e _ => mem_filter.mpr ⟨mem_univ _,e.bijective⟩
    · exact fun _ _ _ _ h => Equiv.ext (congrFun h)
    exact fun f hf => ⟨Equiv.ofBijective f (mem_filter.mp hf).2,mem_univ _,rfl⟩
  rw [card_univ,Fintype.card_perm] at he
  rw [Law.prob_uniform,mass,avg,Fintype.card_fun,colorChance,Nat.cast_pow,← he]
  congr 1
  refine Eq.trans ?_ (sum_boole (R := ℝ) (fun z : J → J => Function.Bijective z) univ)
  apply sum_congr rfl
  intro z _
  by_cases h : Function.Bijective z <;> simp

theorem good_color_probability (e : Arrangement J O N) :
    (Law.uniform _).prob (colorsGood e) = colorChance (Fintype.card J) := by
  rw [← permutation_mass J,← uniform_colors e,Law.prob_map]
  rfl

theorem factorial_estimate (k : ℕ) :
    (k:ℝ)^k ≤ k.factorial * (3:ℝ)^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ,pow_succ]
    by_cases hk : k = 0
    · subst k; norm_num
    have hp : (0:ℝ) < k := by positivity
    have ht : (1+1/(k:ℝ))^k ≤ 3 := by
      apply le_trans (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1+1/k)
        (by linarith [Real.add_one_le_exp (1/(k:ℝ))] : 1+1/(k:ℝ) ≤ exp (1/k)) _)
      rw [← Real.exp_nat_mul,mul_one_div,div_self hp.ne']
      exact exp_one_lt_three.le
    have he : ((k:ℝ)+1)^k ≤ (k:ℝ)^k * 3 := by
      have hh := mul_le_mul_of_nonneg_left ht (show 0 ≤ (k:ℝ)^k by positivity)
      rw [← mul_pow,mul_add,mul_one,mul_one_div,div_self hp.ne'] at hh
      exact hh
    linarith only [mul_le_mul_of_nonneg_right (he.trans (mul_le_mul_of_nonneg_right ih
      (by norm_num : (0:ℝ) ≤ 3))) (show 0 ≤ (k:ℝ)+1 by positivity)]

theorem color_lower {k : ℕ} (hk : 0 < k) :
    (1:ℝ)/3^k ≤ colorChance k := by
  rw [colorChance,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact factorial_estimate _

def colorTries (k : ℕ) := 6 * 3^k

theorem no_color (e : Arrangement J O N) :
    ((Law.uniform (N → J)).iid (colorTries (Fintype.card J))).prob
      (fun xs => ∀ i, ¬colorsGood e (xs i)) ≤ 1/100 := by
  let k := Fintype.card J
  have hn := (Law.uniform (N → J)).prob_nonneg (fun x => ¬colorsGood e x)
  rw [Law.prob_not,good_color_probability] at hn
  have hk : 0 < k := Fintype.card_pos
  have ht : 1 - colorChance k ≤ exp (-(1/3^k)) := by
    linarith [add_one_le_exp (-(1/(3:ℝ)^k)),color_lower hk]
  rw [Law.prob_iid_all _ (fun x => ¬colorsGood e x),Law.prob_not,good_color_probability]
  refine le_trans (pow_le_pow_left₀ hn ht _) ?_
  rw [← exp_nat_mul,show (colorTries (Fintype.card J):ℝ)* -(1/3^k) = -6 by
    change (colorTries k:ℝ) * _ = _
    unfold colorTries; push_cast; field_simp]
  have hx : (100:ℝ) ≤ exp 6 := by
    have he := Real.add_one_le_exp (1/2)
    have h₁ : (9:ℝ)/4 ≤ exp 1 := by
      rw [show (1:ℝ) = 1/2+1/2 by norm_num,exp_add]
      nlinarith
    have h₂ := pow_le_pow_left₀ (by norm_num) h₁ 6
    rw [← exp_nat_mul] at h₂
    norm_num at h₂
    linarith
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) hx

end Juntas.Decoding
