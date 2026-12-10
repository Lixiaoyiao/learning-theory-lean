import LeanPapers.LowRankCuts.Walsh

/-! Exact Walsh coefficients of disjoint, equal-width Tribes (Appendix D.1). -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical
noncomputable section

def tribesBlockProbability (w : ℕ) : ℝ := ((2 : ℝ)^w)⁻¹

def tribesRow {m w : ℕ} (x : Cube (Fin m × Fin w)) (i : Fin m) : Cube (Fin w) :=
  fun j => x (i,j)

def tribesBlockIndicator {w : ℕ} (x : Cube (Fin w)) : ℝ :=
  if x = (fun _ => true) then 1 else 0

def tribesSigned {m w : ℕ} (x : Cube (Fin m × Fin w)) : ℝ :=
  if ∃ i, tribesRow x i = fun _ => true then 1 else -1

def tribesBlockSupport {m w : ℕ} (s : Cube (Fin m × Fin w)) : Finset (Fin m) :=
  Finset.univ.filter (fun i => tribesRow s i ≠ fun _ => false)

def tribesBlockLevel {m w : ℕ} (s : Cube (Fin m × Fin w)) : ℕ :=
  (tribesBlockSupport s).card

private theorem average_walsh_mask {I : Type*} [Fintype I] [DecidableEq I] (s : Cube I) :
    average (walsh s) = if s = (fun _ => false) then 1 else 0 := by
  have hz (x : Cube I) : walsh (fun _ => false) x = 1 := by simp [walsh, walshBit]
  simpa only [correlation, hz, mul_one] using walsh_orthonormal s (fun _ => false)

private theorem block_indicator_coefficient {w : ℕ} (s : Cube (Fin w)) :
    walshCoeff tribesBlockIndicator s = tribesBlockProbability w := by
  classical
  have ht : walsh s (fun _ => true) = 1 := by
    simp [walsh, walshBit, bitValue]
  have hp (x : Cube (Fin w)) :
      tribesBlockIndicator x * walsh s x = if x = (fun _ => true) then (1 : ℝ) else 0 := by
    by_cases h : x = (fun _ => true)
    · subst x
      simp [tribesBlockIndicator, ht]
    · simp [tribesBlockIndicator, h]
  unfold walshCoeff correlation
  simp_rw [hp]
  simp [average, tribesBlockProbability, Fintype.card_bool]

private theorem inactive_coefficient {w : ℕ} (s : Cube (Fin w)) :
    walshCoeff (fun x => 1-tribesBlockIndicator x) s =
      if s ≠ (fun _ => false) then -tribesBlockProbability w else 1-tribesBlockProbability w := by
  have h := block_indicator_coefficient s
  unfold walshCoeff correlation at h ⊢
  simp only [sub_mul, one_mul]
  rw [average_sub, average_walsh_mask, h]
  by_cases hc : s = (fun _ => false) <;> simp [hc]

private theorem tribes_product {m w : ℕ} (x : Cube (Fin m × Fin w)) :
    tribesSigned x = 1-2 * ∏ i, (1-tribesBlockIndicator (tribesRow x i)) := by
  classical
  unfold tribesSigned
  by_cases h : ∃ i : Fin m, tribesRow x i = fun _ => true
  · rw [if_pos h]
    obtain ⟨i, hi⟩ := h
    have hz : 1 - tribesBlockIndicator (tribesRow x i) = 0 := by simp [tribesBlockIndicator, hi]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz]
    ring
  · push Not at h
    rw [if_neg (fun ⟨i,hi⟩ => h i hi)]
    norm_num [tribesBlockIndicator, h]

private theorem average_block_product {m w : ℕ} (a : Fin m → Cube (Fin w) → ℝ) :
    average (fun x : Cube (Fin m × Fin w) => ∏ i, a i (tribesRow x i)) =
      ∏ i, average (a i) := by
  classical
  calc
    _ = average (fun y : Fin m → Cube (Fin w) => ∏ i, a i (y i)) :=
      average_equiv (Equiv.curry (Fin m) (Fin w) Bool) (fun y => ∏ i, a i (y i))
    _ = _ := by
      simp only [average, Fintype.card_fun, Nat.cast_pow, ← inv_pow, ← Fintype.prod_sum,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

private theorem tribes_walsh_split {m w : ℕ} (s x : Cube (Fin m × Fin w)) :
    walsh s x = ∏ i, walsh (tribesRow s i) (tribesRow x i) :=
  Fintype.prod_prod_type (fun p => walshBit (s p) (x p))

private theorem tribes_coeff_product {m w : ℕ} (s : Cube (Fin m × Fin w)) :
    walshCoeff tribesSigned s =
      (if s = (fun _ => false) then 1 else 0) -
        2 * ∏ i, walshCoeff (fun x => 1-tribesBlockIndicator x) (tribesRow s i) := by
  classical
  unfold walshCoeff correlation
  simp_rw [tribes_product, sub_mul, one_mul, mul_assoc]
  rw [average_sub, average_walsh_mask, average_const_mul]
  congr 1
  simp_rw [tribes_walsh_split, ← Finset.prod_mul_distrib]
  have h := average_block_product (fun i x => (1-tribesBlockIndicator x)*walsh (tribesRow s i) x)
  simpa only [sub_mul, one_mul] using congrArg (fun a : ℝ => 2*a) h

theorem tribes_walsh_coefficient {m w : ℕ} (s : Cube (Fin m × Fin w))
    (hs : s ≠ (fun _ => false)) :
    let p := tribesBlockProbability w
    let ℓ := tribesBlockLevel s
    walshCoeff tribesSigned s = -2 * (1-p)^(m-ℓ) * (-p)^ℓ := by
  classical
  rw [tribes_coeff_product, if_neg hs]
  simp_rw [inactive_coefficient]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have ht := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin m))) (fun i => tribesRow s i ≠ (fun _ => false))
  rw [Finset.card_univ, Fintype.card_fin] at ht
  have he : (Finset.univ.filter fun i : Fin m => ¬ tribesRow s i ≠ (fun _ => false)).card =
      m - tribesBlockLevel s := by
    unfold tribesBlockLevel tribesBlockSupport
    omega
  rw [he]
  change 0 - 2 * ((-tribesBlockProbability w) ^ tribesBlockLevel s *
      (1-tribesBlockProbability w) ^ (m-tribesBlockLevel s)) = _
  ring

theorem tribes_constant_coefficient (m w : ℕ) :
    walshCoeff (@tribesSigned m w) (fun _ => false) = 1 - 2*(1-tribesBlockProbability w)^m := by
  rw [tribes_coeff_product, if_pos rfl]
  have hr (i : Fin m) : tribesRow (w := w) (fun _ => false) i = (fun _ => false) := rfl
  simp [inactive_coefficient, hr]

end
end LeanPapers.LowRankCuts



