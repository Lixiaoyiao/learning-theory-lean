import Juntas.Influence
import Juntas.PairMoment

/-! The exact gap in the paired-sample statistic (Theorem 2). -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas

def pairGap (ρ : ℝ) (r : ℕ) := (1-ρ^2) * (2/(2:ℝ)^r) * ρ^(r-1)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {ρ : ℝ} {r : ℕ} {f : Cube ι → Bool} {i : ι}

theorem pairGap_pos (h₀ : 0 < ρ) (h₁ : ρ < 1) (r : ℕ) : 0 < pairGap ρ r := by
  have h : 0 < 1-ρ^2 := by nlinarith
  unfold pairGap
  positivity

omit [Fintype ι] [DecidableEq ι] in
theorem pairScore_bounds (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1)
    (f : Cube ι → Bool) (i : ι) (p : Cube ι × Cube ι) :
    |pairScore ρ f i p| ≤ 2 := by
  simp only [pairScore,abs_mul,signBit_abs,one_mul]
  rw [abs_le]
  cases (p.1 i ^^ p.2 i) <;> norm_num [signBit] <;> constructor <;> linarith

theorem pair_irrelevant (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (h : ¬Relevant f i) :
    (pairLaw ρ h₀ h₁ ι).mean (pairScore ρ f i) = 0 := by
  rw [pair_moment]
  have hs : ∀ s : Cube ι, s i = true → hat (signBit ∘ f) s = 0 := by
    intro s hi
    by_contra hn
    exact h ((mem_filter.mp (hat_supported (depends_actualSupport f) hn (mem_supp.mpr hi))).2)
  rw [sum_eq_zero]
  · exact mul_zero _
  intro s _
  split
  · rename_i hi
    simp [hs s hi]
  rfl

theorem pair_relevant (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (hf : IsJunta f r) (h : Relevant f i) :
    pairGap ρ r ≤ (pairLaw ρ h₀ h₁ ι).mean (pairScore ρ f i) := by
  have hI := influence_lb hf h
  obtain ⟨S,hS,hd⟩ := hf
  rw [pair_moment,pairGap,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by nlinarith)
  apply le_trans (mul_le_mul_of_nonneg_right hI (pow_nonneg h₀ (r-1)))
  rw [influence_fourier,sum_mul]
  apply sum_le_sum
  intro s _
  split
  · by_cases hz : hat (signBit ∘ f) s = 0
    · simp [hz]
    have hc := (card_le_card (hat_supported hd hz)).trans hS
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one h₀ h₁ (Nat.sub_le_sub_right hc 1)) (sq_nonneg _)
  rw [zero_mul]

theorem support_by_threshold (h₀ : 0 < ρ) (h₁ : ρ < 1) (hf : IsJunta f r) (est : ι → ℝ)
    (he : ∀ i, |est i - (pairLaw ρ h₀.le h₁.le ι).mean (pairScore ρ f i)| ≤ pairGap ρ r/3) :
    univ.filter (fun i => pairGap ρ r/2 < est i) = actualSupport f := by
  ext i
  simp only [mem_filter,mem_univ,true_and,actualSupport]
  have hm := abs_le.mp (he i)
  have hp := pairGap_pos h₀ h₁ r
  by_cases h : Relevant f i
  · exact iff_of_true (by linarith [pair_relevant h₀.le h₁.le hf h]) h
  exact iff_of_false (by rw [pair_irrelevant h₀.le h₁.le h] at hm; linarith) h

end Juntas
