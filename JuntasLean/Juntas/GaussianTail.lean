import Juntas.Coset
import Juntas.DiscreteTools

/-! A nonasymptotic two-sided tail sufficient for all three Gaussian
cutoffs in the LWE reductions. -/
noncomputable section
open Real
open scoped Classical
namespace Juntas
namespace Discrete
variable {X Y : Type}
def prob (μ : Discrete X) (P : X → Prop) := μ.mean fun x => if P x then 1 else 0

theorem couple_project [Fintype Y] (μ : Discrete X) (f g : X → Y) :
    Close (μ.prob fun x => f x ≠ g x) (μ.project f) (μ.project g) := by
  intro t ht
  rw [mean_project,mean_project,mean,mean,← (μ.sum_test
    (show Test (t ∘ f) from fun x => ht _)).tsum_sub
    (μ.sum_test (show Test (t ∘ g) from fun x => ht _))]
  let d x := @ite ℝ (f x ≠ g x) (Classical.propDecidable _) 1 0
  have hd : Test d := by intro x; unfold d; split <;> norm_num
  let v x := μ.w x * (t ∘ f) x - μ.w x * (t ∘ g) x
  have he (x) : ‖v x‖ ≤ μ.w x * d x := by
    rw [Real.norm_eq_abs]
    unfold v
    rw [← mul_sub,abs_mul,abs_of_nonneg (μ.nonneg x)]
    apply mul_le_mul_of_nonneg_left _ (μ.nonneg _)
    by_cases h : f x = g x
    · simp [d,h]
    simp only [d,if_pos h,Function.comp_apply,abs_le]
    obtain ⟨h₁,h₂⟩ := ht (f x)
    obtain ⟨h₃,h₄⟩ := ht (g x)
    constructor <;> linarith
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) he (μ.sum_test hd)
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum he (μ.sum_test hd))

end Discrete
namespace Gaussian
variable {V : ℝ} (hv : 0 < V)

theorem partition_theta (V : ℝ) : Z V = theta V 0 := by
  simp [Z,partition,location,raw,theta]

theorem Z_bounds (h : 1 ≤ V) : 5/8 * √V ≤ Z V ∧ Z V ≤ 11/8 * √V := by
  have hh := abs_le.mp (theta_relative h 0)
  have hr := ratio_small h
  unfold ratio at hr
  rw [partition_theta,← le_div_iff₀ (by positivity),← div_le_iff₀ (by positivity)]
  constructor <;> linarith

theorem Z_ratio (h : 1 ≤ V) : Z (2*V) ≤ 4*Z V := by
  have hv' : 0 ≤ V := by linarith
  have hh : √(2*V) ≤ (3/2)*√V := by
    have hk : 0 ≤ 2*V := by positivity
    nlinarith [Real.sq_sqrt hv',Real.sq_sqrt hk,Real.sqrt_nonneg V]
  linarith [Real.sqrt_nonneg V,(Z_bounds h).1,(Z_bounds (show 1 ≤ 2*V by linarith)).2]

theorem tail (h : 1 ≤ V) (L : ℕ) :
    (D hv).prob (fun n => L < n.natAbs) ≤ 4 * exp (-π * L^2 / (2*V)) := by
  let c := exp (-π * L^2 / (2*V))
  have hc : 0 < c := exp_pos _
  let f (n : ℤ) := if L < n.natAbs then (1:ℝ) else 0
  have hf : Test f := by intro n; unfold f; split <;> norm_num
  have hz := Z_pos hv
  have he (n : ℤ) : (D hv).w n * f n ≤ (c / Z V) * raw (2*V) n := by
    rw [D_w]
    unfold f
    split
    · rename_i hn
      rw [mul_one,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hz]
      have hl : (L:ℝ) ≤ |(n:ℝ)| := by
        have h' : (L:ℤ) ≤ |n| := by rw [← Int.natCast_natAbs]; omega
        exact_mod_cast h'
      have hl' : (L:ℝ)^2 ≤ (n:ℝ)^2 := (pow_le_pow_left₀ (by positivity) hl 2).trans_eq (sq_abs _)
      unfold raw c
      rw [← exp_add,exp_le_exp]
      field_simp
      linarith [mul_le_mul_of_nonneg_left hl' pi_pos.le]
    rw [mul_zero]
    unfold raw
    positivity
  have hs := summable_raw (show 0 < 2*V by positivity)
  have ht := ((D hv).sum_test hf).tsum_le_tsum he (hs.mul_left (c/Z V))
  rw [tsum_mul_left,show (∑' n, raw (2*V) n) = Z (2*V) by simp [Z,partition,location]] at ht
  have heq : (D hv).prob (fun n => L < n.natAbs) = (D hv).mean f := by
    apply congrArg (D hv).mean
    funext n
    by_cases hn : L < n.natAbs <;> simp [f,hn]
  refine heq.trans_le (ht.trans ?_)
  rw [div_mul_eq_mul_div,div_le_iff₀ hz]
  exact (mul_le_mul_of_nonneg_left (Z_ratio h) hc.le).trans_eq (by unfold c; ring)

end Gaussian
end Juntas
