import Juntas.Countable

/-! Bounded tests on countably supported products and their finite images. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Discrete
variable {X Y Z : Type}

theorem test_diff (μ : Discrete X) {g h : X → ℝ} (hg : Test g) (hh : Test h)
    {ε : ℝ} (he : ∀ x, |g x - h x| ≤ ε) : |μ.mean g - μ.mean h| ≤ ε := by
  have hn : Summable (fun x => ‖μ.w x * g x - μ.w x * h x‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (μ.sumble.mul_right ε)
    intro x
    rw [Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_nonneg (μ.nonneg x)]
    exact mul_le_mul_of_nonneg_left (he x) (μ.nonneg _)
  rw [mean,mean,← (μ.sum_test hg).tsum_sub (μ.sum_test hh),← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hn).trans ?_
  refine (hn.tsum_le_tsum ?_ (μ.sumble.mul_right ε)).trans_eq ?_
  · intro x
    rw [Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_nonneg (μ.nonneg x)]
    exact mul_le_mul_of_nonneg_left (he x) (μ.nonneg _)
  rw [tsum_mul_right,μ.total_one,one_mul]

theorem cond_mean (μ : Discrete (X × Y)) (K : X → Discrete Y)
    (he : ∀ x y, μ.w (x,y) = μ.marginal.w x * (K x).w y)
    {g : X × Y → ℝ} (hg : Test g) :
    μ.mean g = μ.marginal.mean fun x => (K x).mean fun y => g (x,y) := by
  rw [mean,(μ.sum_test hg).tsum_prod]
  simp only [mean,he,mul_assoc,tsum_mul_left]

theorem exchange (μ : Discrete X) (ν : Discrete Y) {g : X → Y → ℝ}
    (hg : ∀ x, Test (g x)) :
    μ.mean (fun x => ν.mean (g x)) = ν.mean fun y => μ.mean fun x => g x y := by
  have h : Summable (Function.uncurry fun x y => μ.w x * (ν.w y * g x y)) := by
    simpa only [Function.uncurry,product,mul_assoc] using
      (μ.product ν).sum_test (g := fun p => g p.1 p.2) (fun p => hg _ _)
  simp only [mean,← tsum_mul_left]
  rw [← h.tsum_comm]
  exact tsum_congr fun _ => tsum_congr fun _ => mul_left_comm _ _ _

theorem project_apply {X Y Z : Type} [Fintype Y] [Fintype Z] (μ : Discrete X)
    (f : X → Y) (g : Y → Z) : (μ.project f).map g = μ.project (g ∘ f) := by
  apply Law.ext_mean
  intro t
  rw [Law.mean_map,mean_project,mean_project]
  rfl

theorem project_prod {A B : Type} [Fintype A] [Fintype B] (μ : Discrete X)
    (ν : Discrete Y) (f : X → A) (g : Y → B) :
    (μ.product ν).project (Prod.map f g) = (μ.project f).prodLaw (ν.project g) := by
  ext p
  rw [← Law.prob_point,← Law.prob_point,Law.prob,Law.prob,mean_project,Law.mean_prodLaw,
    mean_project]
  have ht : Test ((fun z => @ite ℝ (z = p) (Classical.propDecidable _) 1 0) ∘ Prod.map f g) :=
    fun x => by by_cases h : Prod.map f g x = p <;> norm_num [h]
  rw [mean_product _ _ ht]
  apply congrArg μ.mean
  funext x
  simp only [Function.comp_apply,mean_project,Prod.map]
  rfl

end Juntas.Discrete
