import Juntas.MGF

/-! A one-sided and a simultaneous two-sided bound on empirical means.
No independence between different tests on the same tape is needed. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Juntas

def empirical {α : Type} {t : ℕ} (f : α → ℝ) (xs : Fin t → α) : ℝ :=
  (∑ i, f (xs i)) / (t : ℝ)

namespace Law
variable {α β : Type} [Fintype α] {n : ℕ}

theorem upper_tail (μ : Law α) {f : α → ℝ} {c R ε : ℝ}
    (hf : ∀ x, |f x - c| ≤ R) (hr : 0 < R) (he : 0 < ε) (hn : 0 < n) :
    (μ.iid n).prob (fun xs => μ.mean f + ε ≤ empirical f xs)
      ≤ exp (-(n : ℝ) * ε^2 / (2*R^2)) := by
  let t := ε / R^2
  let B := (n:ℝ) * (μ.mean f + ε)
  have ht : 0 < t := by unfold t; positivity
  have hN : (0:ℝ) < n := by exact_mod_cast hn
  have hp := mgf_bound μ f hf ht.le
  have h (xs : Fin n → α) :
      (if μ.mean f + ε ≤ empirical f xs then (1:ℝ) else 0) * exp (t*B) ≤
        ∏ i, exp (t * f (xs i)) := by
    rw [← Real.exp_sum,← mul_sum]
    split
    · rename_i hx
      rw [one_mul, Real.exp_le_exp]
      apply mul_le_mul_of_nonneg_left _ ht.le
      simpa only [B,mul_comm (n:ℝ)] using (le_div_iff₀ hN).mp hx
    rw [zero_mul]
    exact (Real.exp_pos _).le
  have hm := (μ.iid n).mean_mono h
  rw [mean_mul,mean_iid_mul _ _ (fun x => exp (t * f x))] at hm
  have hE : (-(n:ℝ) * ε^2 / (2*R^2)) + t*B =
      n * (t * μ.mean f + t^2 * R^2 / 2) := by
    unfold t B
    field_simp
    ring
  apply (mul_le_mul_iff_left₀ (exp_pos (t*B))).mp
  rw [← exp_add,hE,exp_nat_mul]
  exact hm.trans (pow_le_pow_left₀ (μ.mean_nonneg (fun _ => (exp_pos _).le)) hp n)

theorem lower_tail (μ : Law α) {f : α → ℝ} {c R ε : ℝ}
    (hf : ∀ x, |f x - c| ≤ R) (hr : 0 < R) (he : 0 < ε) (hn : 0 < n) :
    (μ.iid n).prob (fun xs => empirical f xs ≤ μ.mean f - ε)
      ≤ exp (-(n : ℝ) * ε^2 / (2*R^2)) := by
  have h (x : α) : |-f x - -c| ≤ R := by
    rw [show -f x - -c = -(f x-c) by ring,abs_neg]
    exact hf x
  refine le_trans ((μ.iid n).prob_mono ?_) (upper_tail μ h hr he hn)
  intro xs hx
  have heq : μ.mean (fun x => -f x) = -μ.mean f := by simp [mean]
  have hxs : empirical (fun x => -f x) xs = -empirical f xs := by
    simp only [empirical, sum_neg_distrib,neg_div]
  rw [heq,hxs]
  linarith

theorem hoeffding (μ : Law α) {f : α → ℝ} {c R ε : ℝ}
    (hf : ∀ x, |f x - c| ≤ R) (hr : 0 < R) (he : 0 < ε) (hn : 0 < n) :
    (μ.iid n).prob (fun xs => ε ≤ |empirical f xs - μ.mean f|)
      ≤ 2 * exp (-(n : ℝ) * ε^2 / (2*R^2)) := by
  rw [two_mul]
  refine le_trans ((μ.iid n).prob_mono ?_) ((prob_or _ _ _).trans
    (add_le_add (upper_tail μ hf hr he hn) (lower_tail μ hf hr he hn)))
  intro xs hx
  rcases le_abs.mp hx with h|h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

theorem simultaneous [Fintype β] (μ : Law α) {f : β → α → ℝ} {c R ε : ℝ}
    (hf : ∀ i x, |f i x - c| ≤ R) (hr : 0 < R) (he : 0 < ε) (hn : 0 < n) :
    (μ.iid n).prob (fun xs => ∃ i, ε ≤ |empirical (f i) xs - μ.mean (f i)|)
      ≤ Fintype.card β * (2 * exp (-(n : ℝ) * ε^2 / (2*R^2))) := by
  apply le_trans (prob_union _ (fun xs i => ε ≤ |empirical (f i) xs - μ.mean (f i)|))
  refine le_trans (sum_le_sum (fun i _ => hoeffding μ (hf i) hr he hn)) ?_
  rw [sum_const,card_univ,nsmul_eq_mul]

end Law
end Juntas
