import Juntas.Signed
import Juntas.RandomColumns
import Juntas.Bernoulli
import Mathlib.Data.Finset.Powerset

/-! Sharp triple-flip union bound and the total mass moved by clipping. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas
variable {X : Type} [Fintype X]

theorem Close.absMass_le {μ ν : Law X} {δ : ℝ} (h : Close δ μ ν) :
    absMass (fun x => μ.w x - ν.w x) ≤ 2 * δ := by
  let P x := ν.w x ≤ μ.w x
  have he (x : X) : |μ.w x - ν.w x| =
      2*(μ.w x * (if P x then 1 else 0) - ν.w x * (if P x then 1 else 0)) -
      (μ.w x - ν.w x) := by
    by_cases hx : P x
    · rw [if_pos hx,abs_of_nonneg (sub_nonneg.mpr hx)]
      ring
    rw [if_neg hx,abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hx))]
    ring
  unfold absMass
  simp_rw [he]
  rw [sum_sub_distrib,← mul_sum,sum_sub_distrib,sum_sub_distrib,μ.total,ν.total,
    sub_self,sub_zero]
  have hh := (abs_le.mp (h.event P)).2
  have h₀ (p : Law X) : ∑ x, p.w x * (if P x then (1:ℝ) else 0) = p.prob P := by
    apply sum_congr rfl
    intro x _
    by_cases hx : P x <;> simp [hx]
  rw [h₀,h₀]
  linarith

namespace Decoding
variable {ι : Type} [Fintype ι] [DecidableEq ι] {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1)

theorem all_errors (S : Finset ι) :
    (errors ι η h₀ h₁).prob (fun x => ∀ i ∈ S, x i = true) = η^S.card := by
  let f (i : ι) (x : Bool) := if i ∈ S ∧ x = false then (0:ℝ) else 1
  have he (x : Cube ι) :
      (if ∀ i ∈ S, x i = true then (1:ℝ) else 0) = ∏ i, f i (x i) := by
    by_cases hx : ∀ i ∈ S, x i = true
    · rw [if_pos hx]
      symm
      apply prod_eq_one
      intro i _
      by_cases hi : i ∈ S
      · simp [f,hi,hx i hi]
      simp [f,hi]
    rw [if_neg hx]
    push Not at hx
    obtain ⟨i,hi,hh⟩ := hx
    symm
    apply prod_eq_zero (mem_univ i)
    simp [f,hi,hh]
  have hh (i) : (coin η h₀ h₁).mean (f i) = if i ∈ S then η else 1 := by
    by_cases hi : i ∈ S <;> simp [Law.mean,coin,f,hi]
  have ht := Law.mean_piLaw (fun _ : ι => coin η h₀ h₁) f
  simp_rw [hh] at ht
  rw [← prod_filter,prod_const] at ht
  simp only [filter_mem_eq_inter,univ_inter] at ht
  refine Eq.trans ?_ ht
  apply congrArg (errors ι η h₀ h₁).mean
  funext x
  rw [← he]
  by_cases h : ∀ i ∈ S, x i = true <;> simp [h]

theorem triple_bound (ι : Type) [Fintype ι] [DecidableEq ι] :
    (errors ι η h₀ h₁).prob (fun x => 2 < wt x) ≤
      ((Fintype.card ι).choose 3:ℝ) * η^3 := by
  let S := powersetCard 3 (univ : Finset ι)
  let P (s : Finset ι) (x : Cube ι) := ∀ i ∈ s, x i = true
  have he : S.card = (Fintype.card ι).choose 3 := by simp [S]
  rw [← he]
  refine le_trans (Law.prob_mono _ ?_) (finite_union _ S P ?_)
  · intro x hx
    obtain ⟨s,hs,hc⟩ := exists_subset_card_eq (s := supp x) (show 3 ≤ (supp x).card from hx)
    exact ⟨s,mem_powersetCard.mpr ⟨subset_univ _,hc⟩,fun _ hi => mem_supp.mp (hs hi)⟩
  intro s hs
  unfold P
  rw [all_errors,(mem_powersetCard.mp hs).2]

theorem cap_deviation (ι : Type) [Fintype ι] [DecidableEq ι] :
    let μ := errors ι η h₀ h₁
    absMass (fun x => (μ.map (capErrors 2)).w x - μ.w x) ≤
      2 * (((Fintype.card ι).choose 3:ℝ)*η^3) := by
  let μ := errors ι η h₀ h₁
  apply Close.absMass_le
  refine (Close.modify μ (capErrors 2)).symm.weaken (le_trans (μ.prob_mono ?_)
    (triple_bound h₀ h₁ ι))
  intro x hx
  by_contra! hn
  exact hx (by simp [capErrors,hn])

end Decoding
end Juntas
