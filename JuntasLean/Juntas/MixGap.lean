import Juntas.ViewGap
import Juntas.Exceptional

/-! Integrating row tests over hidden, simulatable choices. It is the
single averaged LPN gap that enters the quantitative conclusion. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas

theorem Law.mean_mono_support {X : Type} [Fintype X] (μ : Law X) {f g : X → ℝ}
    (h : ∀ x, 0 < μ.w x → f x ≤ g x) : μ.mean f ≤ μ.mean g := by
  unfold Law.mean
  apply sum_le_sum
  intro x _
  rcases (μ.nonneg x).eq_or_lt with he|hp
  · rw [← he,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (h x hp) hp.le

namespace Decoding
variable {X : Type} [Fintype X] {d : ℕ}
    {μ : Law (Bin (Fin (d^2)))} {c : ℝ}

theorem mix_gap (p : Law X) (f g : X → ℝ)
    (h : ∀ x, 0 < p.w x → ∃ D : LpnDecision d, (∀ A, Test (D A)) ∧
      f x + lpnGap μ D * c ≤ g x) :
    ∃ D : LpnDecision d, (∀ A, Test (D A)) ∧
      p.mean f + lpnGap μ D * c ≤ p.mean g := by
  have he (x) : ∃ D : LpnDecision d, (∀ A, Test (D A)) ∧
      (0 < p.w x → f x + lpnGap μ D * c ≤ g x) := by
    by_cases hx : 0 < p.w x
    · obtain ⟨D,hD,hd⟩ := h x hx
      exact ⟨D,hD,fun _ => hd⟩
    exact ⟨fun _ _ => 0,fun _ _ => ⟨le_rfl,zero_le_one⟩,fun ht => False.elim (hx ht)⟩
  choose D hD hd using he
  refine ⟨fun A z => p.mean (fun x => D x A z),fun _ _ => p.test_mean (fun x => hD x _ _),?_⟩
  rw [gap_mix μ p D,← Law.mean_mul,← Law.mean_add]
  exact p.mean_mono_support (fun x hx => hd x hx)

theorem mix_constant_gap (p : Law X) (a : ℝ) (g : X → ℝ)
    (h : ∀ x, 0 < p.w x → ∃ D : LpnDecision d, (∀ A, Test (D A)) ∧
      a + lpnGap μ D * c ≤ g x) :
    ∃ D : LpnDecision d, (∀ A, Test (D A)) ∧
      a + lpnGap μ D * c ≤ p.mean g := by
  simpa only [Law.mean_const] using mix_gap p (fun _ => a) g h

theorem mix_failure (p : Law X) (a : ℝ) (ha : a ≤ 1) (g : X → ℝ) (hg : ∀ x, 0 ≤ g x)
    (P : X → Prop)
    (h : ∀ x, 0 < p.w x → P x → ∃ D : LpnDecision d, (∀ A, Test (D A)) ∧
      a + lpnGap μ D * c ≤ g x) :
    ∃ D : LpnDecision d, (∀ A, Test (D A)) ∧
      a - p.prob (fun x => ¬P x) + lpnGap μ D * c ≤ p.mean g := by
  let f x := a - @ite ℝ (¬P x) (Classical.propDecidable _) 1 0
  have he (x) (hx : 0 < p.w x) : ∃ D : LpnDecision d, (∀ A, Test (D A)) ∧
      f x + lpnGap μ D*c ≤ g x := by
    by_cases hh : P x
    · simpa [f,hh] using h x hx hh
    refine ⟨fun _ _ => 0,fun _ _ => ⟨le_rfl,zero_le_one⟩,?_⟩
    have hl : lpnGap μ (T := Bin (Fin d)) (fun _ _ => 0) = 0 := by simp [lpnGap,avg_const]
    rw [hl,zero_mul,add_zero]
    exact le_trans (by simp [f,hh,ha]) (hg x)
  have hf : p.mean f = a - p.prob (fun x => ¬P x) := by
    unfold f; rw [Law.mean_sub,Law.mean_const]; rfl
  rw [← hf]
  exact mix_gap p f g he

end Decoding
end Juntas
