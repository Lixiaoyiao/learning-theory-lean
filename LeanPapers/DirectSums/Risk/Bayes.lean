import LeanPapers.DirectSums.Risk.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite experiment form of the posterior-product argument in Appendix A. -/

open scoped BigOperators
open Set

noncomputable section

namespace LeanPapers.DirectSums.Risk

/-- For each target, the joint law of the learner's observation and the true test label. -/
abbrev Experiment (Θ O Y : Type*) [Fintype O] [Fintype Y] := Θ → Law (O × Y)

/-- A randomized rule returns a distribution on test labels for each observation. -/
abbrev Rule (O Y : Type*) [Fintype Y] := O → Law Y

section

variable {Θ O Y : Type*} [Fintype O] [Fintype Y]

theorem Law.mass_le_one (p : Law Y) (y : Y) : p.mass y ≤ 1 := by
  rw [← p.sum_mass]
  exact Finset.single_le_sum (fun y _ => p.mass_nonneg y) (Finset.mem_univ y)

def accuracy (E : Experiment Θ O Y) (R : Rule O Y) (θ : Θ) : ℝ :=
  (E θ).expect fun oy => (R oy.1).mass oy.2

theorem accuracy_nonneg (E : Experiment Θ O Y) (R : Rule O Y) (θ : Θ) :
    0 ≤ accuracy E R θ := (E θ).expect_nonneg _ (fun oy => (R oy.1).mass_nonneg oy.2)

theorem accuracy_le_one (E : Experiment Θ O Y) (R : Rule O Y) (θ : Θ) :
    accuracy E R θ ≤ 1 := (E θ).expect_le_one _ (fun oy => (R oy.1).mass_le_one oy.2)

def minimaxAccuracy (E : Experiment Θ O Y) : ℝ :=
  sSup {a : ℝ | ∃ R : Rule O Y, ∀ θ, a ≤ accuracy E R θ}

def minimaxRisk (E : Experiment Θ O Y) : ℝ := 1 - minimaxAccuracy E

end

section Bayes

variable {Θ O Y : Type*} [Fintype Θ] [Fintype O] [Fintype Y] [Nonempty Y]

/-- Joint mass of transcript and true test label under a prior on targets. -/
def score (E : Experiment Θ O Y) (π : Law Θ) (o : O) (y : Y) : ℝ :=
  ∑ θ, π.mass θ * (E θ).mass (o, y)

omit [Nonempty Y] in
theorem score_nonneg (E : Experiment Θ O Y) (π : Law Θ) (o : O) (y : Y) :
    0 ≤ score E π o y := by
  exact Finset.sum_nonneg fun θ _ => mul_nonneg (π.mass_nonneg θ) ((E θ).mass_nonneg (o, y))

/-- A maximum posterior-mass label. An observation of zero mass allows any label. -/
noncomputable def bayesLabel (E : Experiment Θ O Y) (π : Law Θ) (o : O) : Y :=
  Classical.choose (Finset.exists_max_image Finset.univ (score E π o) Finset.univ_nonempty)

theorem score_le_bayesLabel (E : Experiment Θ O Y) (π : Law Θ) (o : O) (y : Y) :
    score E π o y ≤ score E π o (bayesLabel E π o) :=
  (Classical.choose_spec
    (Finset.exists_max_image Finset.univ (score E π o) Finset.univ_nonempty)).2 y (Finset.mem_univ y)

noncomputable def bayesAccuracy (E : Experiment Θ O Y) (π : Law Θ) : ℝ :=
  ∑ o, score E π o (bayesLabel E π o)

noncomputable def bayesRisk (E : Experiment Θ O Y) (π : Law Θ) : ℝ :=
  1 - bayesAccuracy E π

omit [Nonempty Y] in
theorem average_accuracy_eq (E : Experiment Θ O Y) (π : Law Θ) (R : Rule O Y) :
    π.expect (accuracy E R) = ∑ o, ∑ y, score E π o y * (R o).mass y := by
  simp only [Law.expect, accuracy, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  exact Fintype.sum_prod_type _

theorem average_accuracy_le_bayes (E : Experiment Θ O Y) (π : Law Θ) (R : Rule O Y) :
    π.expect (accuracy E R) ≤ bayesAccuracy E π := by
  rw [average_accuracy_eq, bayesAccuracy]
  apply Finset.sum_le_sum
  intro o _
  simpa [Law.expect, mul_comm] using
    ((R o).expect_mono (fun y => score_le_bayesLabel E π o y)).trans_eq
      ((R o).expect_const (score E π o (bayesLabel E π o)))

theorem average_accuracy_bayes_rule (E : Experiment Θ O Y) (π : Law Θ) :
    π.expect (accuracy E (fun o => Law.point (bayesLabel E π o))) = bayesAccuracy E π := by
  rw [average_accuracy_eq, bayesAccuracy]
  apply Finset.sum_congr rfl
  intro o _
  simpa [Law.expect, mul_comm] using
    (Law.expect_point (bayesLabel E π o) (score E π o))

theorem bayesAccuracy_le_one (E : Experiment Θ O Y) (π : Law Θ) :
    bayesAccuracy E π ≤ 1 := by
  rw [← average_accuracy_bayes_rule]
  exact π.expect_le_one _ fun θ => accuracy_le_one E _ θ

theorem bayesAccuracy_nonneg (E : Experiment Θ O Y) (π : Law Θ) :
    0 ≤ bayesAccuracy E π :=
  Finset.sum_nonneg fun o _ => score_nonneg E π o _

theorem minimaxAccuracy_le_bayes (E : Experiment Θ O Y) (π : Law Θ) :
    minimaxAccuracy E ≤ bayesAccuracy E π := by
  unfold minimaxAccuracy
  apply csSup_le
  · exact ⟨0, fun _ => Law.point (Classical.choice ‹Nonempty Y›), fun θ => accuracy_nonneg E _ θ⟩
  · rintro a ⟨R, hR⟩
    calc
      a = π.expect (fun _ => a) := (π.expect_const a).symm
      _ ≤ π.expect (accuracy E R) := π.expect_mono hR
      _ ≤ bayesAccuracy E π := average_accuracy_le_bayes E π R

end Bayes

section Product

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {Θ O Y : ι → Type*}
  [∀ i, Fintype (Θ i)] [∀ i, Fintype (O i)] [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]

/-- The product experiment has independent observations and test labels given the target. -/
noncomputable def productExperiment (E : ∀ i, Experiment (Θ i) (O i) (Y i)) :
    Experiment (∀ i, Θ i) (∀ i, O i) (∀ i, Y i) := by
  classical
  intro θ
  refine ⟨fun oy => ∏ i, (E i (θ i)).mass (oy.1 i, oy.2 i), ?_, ?_⟩
  · intro oy
    exact Finset.prod_nonneg fun i _ => (E i (θ i)).mass_nonneg _
  · let e : ((∀ i, O i) × (∀ i, Y i)) ≃ (∀ i, O i × Y i) :=
      { toFun := fun oy i => (oy.1 i, oy.2 i)
        invFun := fun oy => (fun i => (oy i).1, fun i => (oy i).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h := (Law.pi (fun i => E i (θ i))).sum_mass
    exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans h

noncomputable def productRule (R : ∀ i, Rule (O i) (Y i)) : Rule (∀ i, O i) (∀ i, Y i) :=
  fun o => Law.pi fun i => R i (o i)

omit [∀ i, Fintype (Θ i)] [∀ i, Nonempty (Y i)] in
theorem accuracy_product (E : ∀ i, Experiment (Θ i) (O i) (Y i))
    (R : ∀ i, Rule (O i) (Y i)) (θ : ∀ i, Θ i) :
    accuracy (productExperiment E) (productRule R) θ = ∏ i, accuracy (E i) (R i) (θ i) := by
  classical
  let e : ((∀ i, O i) × (∀ i, Y i)) ≃ (∀ i, O i × Y i) :=
    { toFun := fun oy i => (oy.1 i, oy.2 i)
      invFun := fun oy => (fun i => (oy i).1, fun i => (oy i).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = ∑ a : ∀ i, O i × Y i, ∏ i, (E i (θ i)).mass (a i) * (R i (a i).1).mass (a i).2 := by
      unfold accuracy Law.expect
      apply Fintype.sum_equiv e
      intro a
      exact (Finset.prod_mul_distrib).symm
    _ = _ := Law.sum_pointwise_prod
      (fun i (z : O i × Y i) => (E i (θ i)).mass z * (R i z.1).mass z.2)

omit [∀ i, Nonempty (Y i)] in
theorem score_product (E : ∀ i, Experiment (Θ i) (O i) (Y i))
    (π : ∀ i, Law (Θ i)) (o : ∀ i, O i) (y : ∀ i, Y i) :
    score (productExperiment E) (Law.pi π) o y = ∏ i, score (E i) (π i) (o i) (y i) := by
  classical
  simp only [score, Law.pi, productExperiment, ← Finset.prod_mul_distrib]
  exact Law.sum_pointwise_prod
    (fun i θ => (π i).mass θ * (E i θ).mass (o i, y i))

/-- Appendix A's exact factorization of optimal average accuracy under independent priors. -/
theorem bayesAccuracy_product (E : ∀ i, Experiment (Θ i) (O i) (Y i))
    (π : ∀ i, Law (Θ i)) :
    bayesAccuracy (productExperiment E) (Law.pi π) = ∏ i, bayesAccuracy (E i) (π i) := by
  classical
  simp only [bayesAccuracy]
  rw [← Law.sum_pointwise_prod (fun i o => score (E i) (π i) o (bayesLabel (E i) (π i) o))]
  apply Finset.sum_congr rfl
  intro o _
  apply le_antisymm
  · rw [score_product]
    exact Finset.prod_le_prod (fun i _ => score_nonneg (E i) (π i) _ _)
      (fun i _ => score_le_bayesLabel (E i) (π i) _ _)
  · rw [← score_product E π o (fun i => bayesLabel (E i) (π i) (o i))]
    exact score_le_bayesLabel (productExperiment E) (Law.pi π) o _

end Product

section Tensorization

variable {Θ O Y : Type*} [Fintype Θ] [Fintype O] [Fintype Y] [Nonempty Θ] [Nonempty Y]

omit [Fintype Θ] [Nonempty Θ] in
private theorem achievable_nonempty (E : Experiment Θ O Y) :
    {a : ℝ | ∃ R : Rule O Y, ∀ θ, a ≤ accuracy E R θ}.Nonempty :=
  ⟨0, fun _ => Law.point (Classical.choice ‹Nonempty Y›), fun θ => accuracy_nonneg E _ θ⟩

omit [Fintype Θ] [Nonempty Y] in
private theorem achievable_bddAbove (E : Experiment Θ O Y) :
    BddAbove {a : ℝ | ∃ R : Rule O Y, ∀ θ, a ≤ accuracy E R θ} := by
  refine ⟨1, ?_⟩
  rintro a ⟨R, hR⟩
  exact (hR (Classical.choice ‹Nonempty Θ›)).trans (accuracy_le_one E R _)

omit [Fintype Θ] [Nonempty Y] in
theorem le_minimaxAccuracy (E : Experiment Θ O Y) (a : ℝ) (R : Rule O Y)
    (hR : ∀ θ, a ≤ accuracy E R θ) : a ≤ minimaxAccuracy E :=
  le_csSup (achievable_bddAbove E) ⟨R, hR⟩

omit [Fintype Θ] in
theorem minimaxAccuracy_nonneg (E : Experiment Θ O Y) : 0 ≤ minimaxAccuracy E :=
  le_minimaxAccuracy E 0 (fun _ => Law.point (Classical.choice ‹Nonempty Y›))
    (fun θ => accuracy_nonneg E _ θ)

omit [Fintype Θ] in
theorem minimaxAccuracy_le_one (E : Experiment Θ O Y) : minimaxAccuracy E ≤ 1 :=
  csSup_le (achievable_nonempty E) fun _ ⟨R, hR⟩ =>
    (hR (Classical.choice ‹Nonempty Θ›)).trans (accuracy_le_one E R _)

private theorem pow_sub_pow_le (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (r : ℕ) : b ^ r - a ^ r ≤ (r : ℝ) * (b - a) := by
  induction r with
  | zero => simp
  | succ r hr =>
      have hd : 0 ≤ b ^ r - a ^ r := sub_nonneg.mpr (pow_le_pow_left₀ ha hab r)
      have hap : a ^ r ≤ 1 := pow_le_one₀ ha (hab.trans hb)
      calc
        b ^ (r + 1) - a ^ (r + 1) = (b ^ r - a ^ r) * b + a ^ r * (b - a) := by
          rw [pow_succ, pow_succ]
          ring
        _ ≤ (b ^ r - a ^ r) * 1 + 1 * (b - a) := add_le_add
          (mul_le_mul_of_nonneg_left hb hd) (mul_le_mul_of_nonneg_right hap (sub_nonneg.mpr hab))
        _ ≤ ((r + 1 : ℕ) : ℝ) * (b - a) := by
          push_cast
          nlinarith

/-- Finite discrete case of the paper's fixed-marginal tensorization proposition.
The hypothesis is the finite-prior minimax identity written in accuracy form. -/
theorem minimaxRisk_power_of_finite_prior_identity (E : Experiment Θ O Y) (r : ℕ)
    (hprior : minimaxAccuracy E = sInf (range (bayesAccuracy E))) :
    minimaxRisk (productExperiment (fun _ : Fin r => E)) = 1 - (1 - minimaxRisk E) ^ r := by
  classical
  let v := minimaxAccuracy E
  let P := productExperiment (fun _ : Fin r => E)
  have hv₀ : 0 ≤ v := minimaxAccuracy_nonneg E
  have hv₁ : v ≤ 1 := minimaxAccuracy_le_one E
  have hr : 0 < (r : ℝ) + 1 := by positivity
  suffices h : minimaxAccuracy P = v ^ r by
    change 1 - minimaxAccuracy P = 1 - (1 - (1 - v)) ^ r
    rw [h]
    ring
  apply le_antisymm
  · by_contra! hbig
    let δ := (minimaxAccuracy P - v ^ r) / ((r : ℝ) + 1)
    have hδ : 0 < δ := div_pos (sub_pos.mpr hbig) hr
    have hinf : sInf (range (bayesAccuracy E)) < v + δ := by rw [← hprior]; linarith
    obtain ⟨_, ⟨π, rfl⟩, hπ⟩ := exists_lt_of_csInf_lt
      ⟨bayesAccuracy E (Law.point (Classical.choice ‹Nonempty Θ›)), mem_range_self _⟩ hinf
    have hup : minimaxAccuracy P ≤ (bayesAccuracy E π) ^ r := by
      calc
        _ ≤ bayesAccuracy P (Law.pi (fun _ : Fin r => π)) := minimaxAccuracy_le_bayes _ _
        _ = _ := by rw [bayesAccuracy_product]; simp
    have hgap := pow_sub_pow_le v (bayesAccuracy E π) hv₀ (minimaxAccuracy_le_bayes E π)
      (bayesAccuracy_le_one E π) r
    have hπδ : bayesAccuracy E π - v < δ := by linarith
    have hmul := mul_le_mul_of_nonneg_left hπδ.le
      (show 0 ≤ (r : ℝ) by positivity)
    have hδeq : δ * ((r : ℝ) + 1) = minimaxAccuracy P - v ^ r := div_mul_cancel₀ _ (ne_of_gt hr)
    nlinarith
  · by_contra! hsmall
    let δ := (v ^ r - minimaxAccuracy P) / ((r : ℝ) + 1)
    have hδ : 0 < δ := div_pos (sub_pos.mpr hsmall) hr
    have hlt : v - δ < minimaxAccuracy E := by change v - δ < v; linarith
    obtain ⟨a, ⟨R, hR⟩, ha⟩ := exists_lt_of_lt_csSup (achievable_nonempty E) hlt
    let b := max 0 a
    have hb₀ : 0 ≤ b := le_max_left _ _
    have hb : ∀ θ, b ≤ accuracy E R θ := fun θ => max_le (accuracy_nonneg E R θ) (hR θ)
    have hbv : b ≤ v := le_minimaxAccuracy E b R hb
    have hlower : b ^ r ≤ minimaxAccuracy P := by
      refine le_minimaxAccuracy P _ (productRule (fun _ => R)) ?_
      intro θ
      rw [accuracy_product]
      simpa using (Finset.prod_le_prod (s := (Finset.univ : Finset (Fin r)))
        (f := fun _ => b) (g := fun i => accuracy E R (θ i)) (fun _ _ => hb₀) (fun i _ => hb (θ i)))
    have hgap := pow_sub_pow_le b v hb₀ hbv hv₁ r
    have hbδ : v - b ≤ δ := by
      have := le_max_right (0 : ℝ) a
      dsimp [b]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hbδ (show 0 ≤ (r : ℝ) by positivity)
    have hδeq : δ * ((r : ℝ) + 1) = v ^ r - minimaxAccuracy P := div_mul_cancel₀ _ (ne_of_gt hr)
    nlinarith

end Tensorization

end LeanPapers.DirectSums.Risk
