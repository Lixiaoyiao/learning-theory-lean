import LeanPapers.LowRankCuts.NoiseEnergy

/-! Conditioning on a fixed head and the mean masked energy bound (19). -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical

noncomputable section

variable {H I : Type*} [Fintype H] [Fintype I] [DecidableEq H] [DecidableEq I]

abbrev sumCube (h : Cube H) (x : Cube I) : Cube (H ⊕ I) := Sum.elim h x

private def sumCubeEquiv : Cube H × Cube I ≃ Cube (H ⊕ I) :=
  joinCubeEquiv (Equiv.refl (H ⊕ I))

omit [Fintype H] [Fintype I] [DecidableEq H] [DecidableEq I] in
@[simp] private theorem sumCubeEquiv_apply (p : Cube H × Cube I) :
    (sumCubeEquiv p : Cube (H ⊕ I)) = sumCube p.1 p.2 := rfl

theorem walsh_sumCube (h : Cube H) (x : Cube I) (a : Cube H) (s : Cube I) :
    walsh (sumCube a s) (sumCube h x) = walsh a h * walsh s x := by
  unfold walsh
  rw [Fintype.prod_sum_type]
  rfl

theorem walshDegree_sumCube (a : Cube H) (s : Cube I) :
    walshDegree (sumCube a s) = walshDegree a + walshDegree s := by
  simp only [walshDegree, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_sum_type]
  rfl

theorem walshDegree_le_card (a : Cube H) : walshDegree a ≤ Fintype.card H := by
  simpa [walshDegree] using (Finset.card_filter_le Finset.univ (fun i => a i = true))

/-- Decomposing a full Walsh coefficient into a coefficient of the
head-indexed conditional coefficients. -/
theorem walshCoeff_head (f : Cube (H ⊕ I) → ℝ) (a : Cube H) (s : Cube I) :
    walshCoeff f (sumCube a s) =
      walshCoeff (fun h => walshCoeff (fun x => f (sumCube h x)) s) a := by
  unfold walshCoeff correlation
  rw [← average_equiv sumCubeEquiv]
  simp only [sumCubeEquiv_apply, walsh_sumCube]
  rw [average_prod]
  apply congrArg average
  funext h
  have he : (fun x => f (sumCube h x) * (walsh a h * walsh s x)) =
      (fun x => (f (sumCube h x) * walsh s x) * walsh a h) := by
    funext x
    ring
  rw [he, average_mul_const]

/-- Parseval across head assignments (used in Lemma B.9(3)). -/
theorem average_head_coefficient_square (f : Cube (H ⊕ I) → ℝ) (s : Cube I) :
    average (fun h : Cube H => walshCoeff (fun x => f (sumCube h x)) s ^ 2) =
      ∑ a : Cube H, walshCoeff f (sumCube a s) ^ 2 := by
  simp_rw [walshCoeff_head]
  exact (walsh_parseval (fun h : Cube H => walshCoeff (fun x => f (sumCube h x)) s)).symm

/-- A tail frequency contains at least one missed pair. -/
def hasMissedPair (missed : Finset (I × I)) (s : Cube I) : Prop :=
  ∃ p ∈ missed, s p.1 = true ∧ s p.2 = true

/-- Energy of a fiber on the modes low enough in degree and containing a missed pair. -/
def fiberMissedEnergy (f : Cube (H ⊕ I) → ℝ) (missed : Finset (I × I))
    (D : ℕ) (h : Cube H) : ℝ :=
  ∑ s : Cube I, if walshDegree s + Fintype.card H ≤ D ∧ hasMissedPair missed s then
    walshCoeff (fun x => f (sumCube h x)) s ^ 2 else 0

/-- Quantitative version of (19), before dividing by the low-degree noise floor. -/
theorem average_fiberMissedEnergy_le (f : Cube (H ⊕ I) → ℝ)
    (missed : Finset (I × I)) (D : ℕ) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    ρ^D * average (fiberMissedEnergy f missed D) ≤
      ∑ p ∈ missed, pairEnergy ρ f (.inr p.1) (.inr p.2) := by
  classical
  let eligible (s : Cube I) := walshDegree s + Fintype.card H ≤ D ∧ hasMissedPair missed s
  let weight (a : Cube H) (s : Cube I) : ℝ :=
    ρ ^ walshDegree (sumCube a s) * walshCoeff f (sumCube a s) ^ 2
  have hw (a : Cube H) (s : Cube I) : 0 ≤ weight a s := by
    exact mul_nonneg (pow_nonneg hρ₀ _) (sq_nonneg _)
  have hsplit :
      average (fiberMissedEnergy f missed D) =
        ∑ s : Cube I, if eligible s then ∑ a : Cube H, walshCoeff f (sumCube a s)^2 else 0 := by
    unfold fiberMissedEnergy average
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : eligible s
    · simp only [eligible] at hs
      simp only [eligible, hs]
      exact average_head_coefficient_square f s
    · simp only [eligible] at hs
      simp only [eligible, hs, if_false, Finset.sum_const_zero, mul_zero]
  rw [hsplit, Finset.mul_sum]
  have hbound :
      (∑ s : Cube I, ρ ^ D * (if eligible s then
        ∑ a : Cube H, walshCoeff f (sumCube a s)^2 else 0)) ≤
      ∑ s : Cube I, ∑ a : Cube H, ∑ p ∈ missed, if s p.1 = true ∧ s p.2 = true
        then weight a s else 0 := by
    apply Finset.sum_le_sum
    intro s _
    by_cases hs : eligible s
    · rw [if_pos hs, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro a _
      have hdeg : walshDegree (sumCube a s) ≤ D := by
        rw [walshDegree_sumCube]
        have ht := walshDegree_le_card a
        have hd := hs.1
        omega
      obtain ⟨p, hp, hbits⟩ := hs.2
      calc
        _ ≤ weight a s := mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hρ₀ hρ₁ hdeg) (sq_nonneg _)
        _ ≤ _ := by
          calc
            weight a s = if s p.1 = true ∧ s p.2 = true then weight a s else 0 := (if_pos hbits).symm
            _ ≤ _ := Finset.single_le_sum (s := missed)
              (f := fun q => if s q.1 = true ∧ s q.2 = true then weight a s else 0)
              (fun q _ => by
                change 0 ≤ if s q.1 = true ∧ s q.2 = true then weight a s else 0
                split <;> simp [hw]) hp
    · rw [if_neg hs, mul_zero]
      exact Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun p _ => by split <;> simp [hw]))
  refine hbound.trans_eq ?_
  calc
    _ = ∑ p ∈ missed, ∑ s : Cube I, ∑ a : Cube H,
        if s p.1 = true ∧ s p.2 = true then weight a s else 0 := by
      have he (s : Cube I) :
          (∑ a : Cube H, ∑ p ∈ missed, if s p.1 = true ∧ s p.2 = true then weight a s else 0) =
            ∑ p ∈ missed, ∑ a : Cube H, if s p.1 = true ∧ s p.2 = true then weight a s else 0 :=
        Finset.sum_comm
      simp_rw [he]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      unfold pairEnergy
      let he := (Equiv.prodComm (Cube I) (Cube H)).trans sumCubeEquiv
      rw [← he.sum_comp, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro a _
      simp [he, weight, sumCube]

end
end LeanPapers.LowRankCuts


