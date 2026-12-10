import LeanPapers.DirectSums.Risk.NamedOrdinalTagReader
import LeanPapers.DirectSums.Risk.OrderedTagProductRisk
import Mathlib.Analysis.SpecificLimits.Basic

/-! The product-risk upper bounds on the concrete A.5 tag class. -/

open Filter LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.OrderedTagReader
open scoped Ordinal Topology

noncomputable section

namespace LeanPapers.DirectSums.OmegaOne.NamedTags

variable (S : Set Ordinal.{0}) (names : Node ↪ (ℕ → Bool))

theorem validTags_nonempty : (validTags S names).Nonempty := by
  obtain ⟨e⟩ := exists_equivBelow (a := ω) le_rfl omega0_lt_Ω
  exact ⟨copy S names ω e,ω,le_rfl,omega0_lt_Ω,e,rfl⟩

/-- The concrete deterministic and randomized product bounds of A.5. -/
theorem namedTag_productRisk_upper {r n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hsmall : (1-p)^n ≤ 1/2) :
    productDeterministicRisk (validTags S names) (tagBit S names) (r+1) n p hp hp' ≤
      p*(1-p)^n+(r+1 : ℕ)*p^n ∧
    productRandomizedRisk (validTags S names) (tagBit S names) (r+1) n p hp hp' ≤
      p*(1-p)^n/2+(r+1 : ℕ)*p^n := by
  obtain ⟨t,ht⟩ := validTags_nonempty S names
  exact ⟨(orderedReader S names).productDeterministicRisk_upper t ⟨t,ht⟩ hp hp' hsmall,
    (orderedReader S names).productRandomizedRisk_upper t ⟨t,ht⟩ hp hp' hsmall⟩

private theorem geometric_schedule_upper (n : ℕ) :
    (((2^n : ℕ) : ℝ) * (1/4 : ℝ)^n) = (1/2 : ℝ)^n := by
  push_cast
  rw [← mul_pow]
  norm_num

/-- At `2^n` tasks the product upper bounds tend to zero. This schedule also
keeps the capped aggregate single-task risk bounded below. -/
theorem namedTag_productRisk_schedule (n : ℕ) (hn : 3 ≤ n) :
    productDeterministicRisk (validTags S names) (tagBit S names) (2^n) n (1/4)
      (by norm_num) (by norm_num) ≤ (1/4 : ℝ)*(3/4)^n+(1/2)^n ∧
    productRandomizedRisk (validTags S names) (tagBit S names) (2^n) n (1/4)
      (by norm_num) (by norm_num) ≤ (1/8 : ℝ)*(3/4)^n+(1/2)^n := by
  have hr : (2^n : ℕ)-1+1 = 2^n := Nat.sub_add_cancel (Nat.one_le_pow n 2 (by decide))
  have hsmall : (1-(1/4 : ℝ))^n ≤ 1/2 := by
    have h := pow_le_pow_of_le_one (show (0 : ℝ) ≤ 3/4 by norm_num) (by norm_num) hn
    norm_num at h ⊢
    exact h.trans (by norm_num)
  obtain ⟨hD,hR⟩ := namedTag_productRisk_upper S names (r := 2^n-1) (p := 1/4)
    (by norm_num) (by norm_num) hsmall
  rw [hr,geometric_schedule_upper] at hD hR
  norm_num at hD hR ⊢
  exact ⟨hD,hR.trans_eq (by ring)⟩

theorem capped_aggregate_single_randomized_lower (n : ℕ) :
    (1/8 : ℝ) ≤ min 1 ((((2^n : ℕ) : ℝ))*((1/4)*(3/4)^n/2+(3/4)*(1/4)^n)) := by
  apply le_min (by norm_num)
  have h : 1 ≤ (3/2 : ℝ)^n := one_le_pow₀ (by norm_num)
  have he : (((2^n : ℕ) : ℝ)) * ((1/4)*(3/4)^n/2) = (1/8)*(3/2)^n := by
    push_cast
    rw [show ((2 : ℝ)^n) * ((1/4)*(3/4)^n/2) = (1/8)*((2 : ℝ)^n * (3/4)^n) by ring,← mul_pow]
    norm_num
  calc
    (1/8 : ℝ) ≤ (1/8)*(3/2)^n := by simpa using mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1/8)
    _ = (((2^n : ℕ) : ℝ)) * ((1/4)*(3/4)^n/2) := he.symm
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)

theorem namedTag_schedule_envelope_tendsto_zero :
    Tendsto (fun n : ℕ => (1/4 : ℝ)*(3/4)^n+(1/2)^n) atTop (𝓝 0) := by
  have h₁ := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 3/4 by norm_num) (by norm_num)
  have h₂ := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simpa only [mul_zero,zero_add] using (h₁.const_mul (1/4 : ℝ)).add h₂

end LeanPapers.DirectSums.OmegaOne.NamedTags
