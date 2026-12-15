import Juntas.Law

/-! Second moment of the count of witnesses. Pairwise independence
is sufficient, and no mutual independence is asserted. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas
variable {X I : Type} [Fintype X] (μ : Law X) (s : Finset I)
  (f : X → I → ℝ) {p : ℝ}

theorem pairwise_center
    (h : ∀ i ∈ s, μ.mean (fun x => f x i) = p)
    (h₂ : ∀ i ∈ s, ∀ x, f x i * f x i = f x i)
    (hind : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → μ.mean (fun x => f x i * f x j) = p*p)
    (i : I) (hi : i ∈ s) (j : I) (hj : j ∈ s) :
    μ.mean (fun x => (f x i-p) * (f x j-p)) ≤ if i = j then p else 0 := by
  have he (x) : (f x i - p) * (f x j - p) =
      (f x i * f x j - f x i * p) - p*f x j + p*p := by ring
  simp_rw [he]
  rw [Law.mean_add,Law.mean_sub,Law.mean_sub,Law.mean_mul,Law.mean_smul,
    Law.mean_const,h i hi,h j hj]
  by_cases hh : i = j
  · subst j
    simp_rw [h₂ i hi,h i hi,if_true]
    nlinarith [sq_nonneg p]
  rw [if_neg hh,hind _ hi _ hj hh]
  linarith

theorem pairwise_miss
    (h : ∀ i ∈ s, μ.mean (fun x => f x i) = p)
    (h₂ : ∀ i ∈ s, ∀ x, f x i * f x i = f x i)
    (hind : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → μ.mean (fun x => f x i * f x j) = p*p)
    (hp : 0 < s.card*p) :
    μ.prob (fun x => ∀ i ∈ s, f x i = 0) ≤ 1/(s.card*p) := by
  let G (x : X) := ∑ i ∈ s, (f x i-p)
  have he : μ.mean (fun x => G x ^ 2) ≤ s.card*p := by
    simp only [G,pow_two,sum_mul]
    simp only [mul_sum]
    rw [Law.mean_sum _ s (fun x i => ∑ j ∈ s, (f x i-p)*(f x j-p))]
    refine le_trans (b := ∑ _ ∈ s, p) (sum_le_sum (fun i hi => ?_)) (by simp)
    rw [Law.mean_sum _ s (fun x j => (f x i-p)*(f x j-p))]
    refine le_trans (sum_le_sum (fun j hj => pairwise_center μ s f h h₂ hind i hi j hj)) ?_
    simp [hi]
  rw [le_div_iff₀ hp]
  apply le_of_mul_le_mul_right _ hp
  rw [one_mul,mul_assoc,← pow_two,Law.prob,← Law.mean_mul]
  refine le_trans (μ.mean_mono ?_) he
  intro x
  split
  · rename_i hx
    have ha : G x = -(s.card*p) := by
      rw [show G x = ∑ _i ∈ s, (0-p) from sum_congr rfl (fun i hi => by rw [hx i hi])]
      simp
    rw [ha,one_mul,neg_sq]
  rw [zero_mul]
  exact sq_nonneg _

end Juntas
