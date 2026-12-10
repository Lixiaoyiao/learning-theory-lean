import LeanPapers.DirectSums.Risk.Bayes
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Algebra.Module.Basic

/-! The finite-prior identity for finite discrete experiments. -/

open scoped BigOperators
open Set

noncomputable section

namespace LeanPapers.DirectSums.Risk

variable {Θ O Y : Type*} [Fintype O] [Fintype Y]

private def weightedLaw (p q : Law Y) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : Law Y :=
  ⟨fun y => a * p.mass y + b * q.mass y,
    fun y => add_nonneg (mul_nonneg ha (p.mass_nonneg y)) (mul_nonneg hb (q.mass_nonneg y)), by
      simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, p.sum_mass, q.sum_mass, mul_one] using hab⟩

private theorem convex_accuracy_range (E : Experiment Θ O Y) :
    Convex ℝ (range (accuracy E)) := by
  rw [convex_iff_add_mem]
  rintro _ ⟨R, rfl⟩ _ ⟨S, rfl⟩ a b ha hb hab
  refine ⟨fun o => weightedLaw (R o) (S o) ha hb hab, ?_⟩
  funext θ
  simp only [accuracy, weightedLaw, Law.expect, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro _ _ <;> ring

section Finite

private theorem convex_open_upper (t : ℝ) : Convex ℝ {x : Θ → ℝ | ∀ θ, t < x θ} := by
  rw [convex_iff_add_mem]
  intro x hx y hy a b ha hb hab θ
  change a * x θ + b * y θ > t
  rcases eq_or_lt_of_le ha with h | h
  · have hb1 : b = 1 := by linarith
    simpa [← h, hb1] using hy θ
  · have h₁ := mul_lt_mul_of_pos_left (hx θ) h
    have h₂ := mul_le_mul_of_nonneg_left (hy θ).le hb
    have hsum : a * t + b * t = t := by rw [← add_mul, hab, one_mul]
    linarith

variable [Fintype Θ]

private theorem isOpen_upper (t : ℝ) : IsOpen {x : Θ → ℝ | ∀ θ, t < x θ} := by
  have he : {x : Θ → ℝ | ∀ θ, t < x θ} = ⋂ θ : Θ, {x : Θ → ℝ | t < x θ} := by ext; simp
  rw [he]
  exact isOpen_iInter_of_finite fun θ => isOpen_lt continuous_const (continuous_apply θ)

/-- A convex family of accuracy vectors disjoint from the strict upper
orthant has a finite prior that bounds all of its averaged accuracies. -/
theorem exists_prior_expect_le_of_convex_disjoint (A : Set (Θ → ℝ)) (hA : Convex ℝ A)
    (hNE : A.Nonempty) (t : ℝ) (hdis : Disjoint {x : Θ → ℝ | ∀ θ, t < x θ} A) :
    ∃ π : Law Θ, ∀ x ∈ A, π.expect x ≤ t := by
  classical
  let B := {x : Θ → ℝ | ∀ θ, t < x θ}
  obtain ⟨ℓ, u, huB, huA⟩ := geometric_hahn_banach_open
    (convex_open_upper (Θ := Θ) t) (isOpen_upper (Θ := Θ) t) hA hdis
  let e (θ : Θ) : Θ → ℝ := Pi.single θ 1
  let w (θ : Θ) := -ℓ (e θ)
  have hrepr (x : Θ → ℝ) : ℓ x = -(∑ θ, w θ * x θ) := by
    have hx : x = ∑ θ, x θ • e θ := by
      rw [← Finset.univ_sum_single x]
      apply congrArg (fun f : Θ → (Θ → ℝ) => ∑ i, f i)
      funext i j
      by_cases hij : j = i
      · subst j
        simp [e]
      · simp [e, hij]
    conv_lhs => rw [hx]
    simp only [map_sum, map_smul, smul_eq_mul, w, neg_mul, Finset.sum_neg_distrib, neg_neg]
    exact Finset.sum_congr rfl fun θ _ => mul_comm _ _
  let z : Θ → ℝ := fun _ => t + 1
  have hz : z ∈ B := fun _ => lt_add_one t
  have hw (θ : Θ) : 0 ≤ w θ := by
    by_contra! h
    have hℓ : 0 < ℓ (e θ) := by simpa [w] using h
    let k := (u - ℓ z + 1) / ℓ (e θ)
    have hk : 0 ≤ k := div_nonneg (by linarith [huB z hz]) hℓ.le
    have hmem : z + k • e θ ∈ B := by
      intro j
      change t < t + 1 + k * e θ j
      have hj : 0 ≤ e θ j := by
        by_cases hj : j = θ <;> simp [e, hj]
      linarith [mul_nonneg hk hj]
    have hsep := huB _ hmem
    simp only [map_add, map_smul, smul_eq_mul] at hsep
    have hcancel : k * ℓ (e θ) = u - ℓ z + 1 := div_mul_cancel₀ _ hℓ.ne'
    linarith
  let W := ∑ θ, w θ
  have hW₀ : 0 ≤ W := Finset.sum_nonneg (fun θ _ => hw θ)
  have hW : 0 < W := by
    by_contra! h
    have hzero (θ : Θ) : w θ = 0 := by
      have hle : w θ ≤ W := Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ θ)
      linarith [hw θ]
    have hℓzero (x : Θ → ℝ) : ℓ x = 0 := by simp [hrepr, hzero]
    have hlo := huB z hz
    obtain ⟨x,hx⟩ := hNE
    have hhi := huA x hx
    rw [hℓzero] at hlo hhi
    linarith
  let π : Law Θ := ⟨fun θ => w θ / W, fun θ => div_nonneg (hw θ) hW.le, by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hW.ne'⟩
  have hconstant (s : ℝ) : ℓ (fun _ => s) = -(W * s) := by
    rw [hrepr, ← Finset.sum_mul]
  have hu : -(W * t) ≤ u := by
    by_contra! h
    let ε := (-(W * t) - u) / (2 * W)
    have hε : 0 < ε := div_pos (sub_pos.mpr h) (by positivity)
    have hgt := huB (fun _ => t + ε) (show (fun _ => t + ε) ∈ B from fun _ => lt_add_of_pos_right _ hε)
    rw [hconstant] at hgt
    have heq : ε * (2 * W) = -(W * t) - u := div_mul_cancel₀ _ (by positivity)
    nlinarith
  refine ⟨π, fun x hx => ?_⟩
  have hR := huA x hx
  rw [hrepr] at hR
  simp only [Law.expect, π, div_mul_eq_mul_div]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv]
  exact (div_le_iff₀ hW).2 (by linarith)

variable [Nonempty Θ] [Nonempty Y]

private theorem exists_bayesAccuracy_le_of_minimax_lt (E : Experiment Θ O Y) (t : ℝ)
    (ht : minimaxAccuracy E < t) : ∃ π : Law Θ, bayesAccuracy E π ≤ t := by
  classical
  let R₀ : Rule O Y := fun _ => Law.point (Classical.choice ‹Nonempty Y›)
  have hdis : Disjoint {x : Θ → ℝ | ∀ θ, t < x θ} (range (accuracy E)) := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨R, rfl⟩
    exact (not_le_of_gt ht) (le_minimaxAccuracy E t R fun θ => (hx θ).le)
  obtain ⟨π,hπ⟩ := exists_prior_expect_le_of_convex_disjoint _ (convex_accuracy_range E)
    ⟨_,mem_range_self R₀⟩ t hdis
  refine ⟨π,?_⟩
  rw [← average_accuracy_bayes_rule]
  exact hπ _ (mem_range_self (fun o => Law.point (bayesLabel E π o)))

/-- The finite-prior minimax identity holds for finite discrete experiments. -/
theorem finite_prior_minimax_identity (E : Experiment Θ O Y) :
    minimaxAccuracy E = sInf (range (bayesAccuracy E)) := by
  have hn : (range (bayesAccuracy E)).Nonempty :=
    ⟨_, mem_range_self (Law.point (Classical.choice ‹Nonempty Θ›))⟩
  have hb : BddBelow (range (bayesAccuracy E)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨π, rfl⟩
    exact bayesAccuracy_nonneg E π
  apply le_antisymm
  · apply le_csInf hn
    rintro _ ⟨π, rfl⟩
    exact minimaxAccuracy_le_bayes E π
  · by_contra! h
    obtain ⟨t, ht, hlt⟩ := exists_between h
    obtain ⟨π, hπ⟩ := exists_bayesAccuracy_le_of_minimax_lt E t ht
    exact (not_le_of_gt hlt) ((csInf_le hb (mem_range_self π)).trans hπ)

/-- Fixed-marginal tensorization on finite discrete experiments, with no minimax hypothesis. -/
theorem minimaxRisk_power_finite (E : Experiment Θ O Y) (r : ℕ) :
    minimaxRisk (productExperiment (fun _ : Fin r => E)) = 1 - (1 - minimaxRisk E) ^ r :=
  minimaxRisk_power_of_finite_prior_identity E r (finite_prior_minimax_identity E)

end Finite

end LeanPapers.DirectSums.Risk
