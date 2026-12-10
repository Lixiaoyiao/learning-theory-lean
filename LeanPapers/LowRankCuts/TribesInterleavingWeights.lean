import LeanPapers.LowRankCuts.TribesSplitFactorSpectrum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Products of local squared spectral weights in the interleaved construction. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical
noncomputable section

/-- Local spectral weight products with a small direction chosen in the
blocks in `small`, and one unsplit rank-one factor for each other block. -/
def tribesInterleavingWeight {I : Type*} [Fintype I] (split small : Finset I)
    (a b : I → ℝ) (p : ℝ) : ℝ :=
  (1-p)^(Fintype.card I-split.card) *
    ∏ i ∈ split, if i ∈ small then tribesSplitSquaredSmall (a i) (b i)
      else tribesSplitSquaredLarge (a i) (b i)

private theorem unsplit_weight_lower {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1/4) :
    Real.exp (-11*p) ≤ 1-p := by
  have hq : 0 < 1-p := by linarith
  have hInv : (1-p)⁻¹ ≤ 1+2*p := by
    rw [← one_div]
    apply (div_le_iff₀ hq).mpr
    nlinarith only [mul_nonneg hp₀ (show 0 ≤ 1-2*p by linarith)]
  apply (Real.le_log_iff_exp_le hq).mp
  linarith only [Real.one_sub_inv_le_log_of_pos hq,hInv,hp₀]

/-- A choice of `j` small split-block weights has total squared weight at
least `exp (-11*C) * (p/4)^j` at occupancy at most `C`. -/
theorem tribesInterleavingWeight_lower {I : Type*} [Fintype I] (split small : Finset I)
    (a b : I → ℝ) {p C : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1/4) (hC : (Fintype.card I:ℝ)*p ≤ C)
    (hsmall : small ⊆ split)
    (hprob : ∀ i ∈ split, 0 ≤ a i ∧ a i ≤ 1/2 ∧ 0 ≤ b i ∧ b i ≤ 1/2 ∧ a i*b i = p) :
    Real.exp (-11*C)*(p/4)^small.card ≤ tribesInterleavingWeight split small a b p := by
  let ρ := Real.exp (-11*p)
  have hρ₀ : 0 < ρ := Real.exp_pos _
  have hρ₁ : ρ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hq : ρ ≤ 1-p := unsplit_weight_lower hp₀ hp₁
  have hlower (i : I) (hi : i ∈ split) :
      ρ*(if i ∈ small then p/4 else 1) ≤
        if i ∈ small then tribesSplitSquaredSmall (a i) (b i) else tribesSplitSquaredLarge (a i) (b i) := by
    obtain ⟨ha₀,ha₁,hb₀,hb₁,he⟩ := hprob i hi
    have hh := tribesSplitSquared_bounds ha₀ ha₁ hb₀ hb₁
    dsimp only at hh
    rcases hh with ⟨_,_,hₛ,_,hₗ⟩
    rw [he] at hₛ hₗ
    by_cases h : i ∈ small
    · simp only [h, if_true]
      calc
        ρ*(p/4) ≤ (p/4)*1 := by
          rw [mul_comm ρ]
          exact mul_le_mul_of_nonneg_left hρ₁ (by positivity)
        _ ≤ _ := by simpa only [mul_one] using hₛ
    · simpa only [h, if_false, mul_one] using hₗ
  have hprod : ρ^split.card*(p/4)^small.card ≤
      ∏ i ∈ split, if i ∈ small then tribesSplitSquaredSmall (a i) (b i)
        else tribesSplitSquaredLarge (a i) (b i) := by
    have h := Finset.prod_le_prod
      (s := split)
      (f := fun i => ρ*(if i ∈ small then p/4 else 1))
      (g := fun i => if i ∈ small then tribesSplitSquaredSmall (a i) (b i)
        else tribesSplitSquaredLarge (a i) (b i))
      (fun i _ => mul_nonneg hρ₀.le (by split <;> positivity)) hlower
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite, Finset.prod_const,
      Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsmall] at h
    exact h
  have hocc : Real.exp (-11*C) ≤ ρ^(Fintype.card I) := by
    unfold ρ
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    linarith only [hC]
  have hsplit : Fintype.card I - split.card + split.card = Fintype.card I :=
    Nat.sub_add_cancel (Finset.card_le_univ split)
  calc
    _ ≤ ρ^(Fintype.card I)*(p/4)^small.card :=
      mul_le_mul_of_nonneg_right hocc (by positivity)
    _ = ρ^(Fintype.card I-split.card)*(ρ^split.card*(p/4)^small.card) := by
      rw [← mul_assoc, ← pow_add, hsplit]
    _ ≤ tribesInterleavingWeight split small a b p := by
      unfold tribesInterleavingWeight
      apply mul_le_mul (pow_le_pow_left₀ hρ₀.le hq _) hprod (by positivity)
      exact pow_nonneg (hρ₀.le.trans hq) _

/-- There are exactly the indicated binomial number of choices of `j`
small directions and every product satisfies the layer's weight bound. -/
theorem tribesInterleavingLayerWeight_lower {I : Type*} [Fintype I] (split : Finset I) (j : ℕ)
    (a b : I → ℝ) {p C : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1/4) (hC : (Fintype.card I:ℝ)*p ≤ C)
    (hprob : ∀ i ∈ split, 0 ≤ a i ∧ a i ≤ 1/2 ∧ 0 ≤ b i ∧ b i ≤ 1/2 ∧ a i*b i = p) :
    (split.powersetCard j).card = split.card.choose j ∧
      ∀ small ∈ split.powersetCard j, Real.exp (-11*C)*(p/4)^j ≤
        tribesInterleavingWeight split small a b p := by
  refine ⟨Finset.card_powersetCard _ _,?_⟩
  intro small hs
  obtain ⟨hsub,he⟩ := Finset.mem_powersetCard.mp hs
  simpa only [he] using tribesInterleavingWeight_lower split small a b hp₀ hp₁ hC hsub hprob

/-- Balanced occupancy and at least half the blocks split imply the
inverse-factorial lower bound for the sum over local weight products. -/
theorem tribesInterleavingLayerWeight_sum_lower {I : Type*} [Fintype I] (split : Finset I) (j : ℕ)
    (a b : I → ℝ) {p c C : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1/4)
    (hc₀ : 0 ≤ c) (hc : c ≤ (Fintype.card I:ℝ)*p) (hC : (Fintype.card I:ℝ)*p ≤ C)
    (hs : Fintype.card I ≤ 2*split.card) (hj : 2*j ≤ split.card)
    (hprob : ∀ i ∈ split, 0 ≤ a i ∧ a i ≤ 1/2 ∧ 0 ≤ b i ∧ b i ≤ 1/2 ∧ a i*b i = p) :
    Real.exp (-11*C)*(c/16)^j/(j.factorial:ℝ) ≤
      ∑ small ∈ split.powersetCard j, tribesInterleavingWeight split small a b p := by
  let m := split.card
  let q := ((m+1-j:ℕ):ℝ)
  let L := split.powersetCard j
  have hcount : (L.card:ℝ) = (m.choose j:ℝ) := by simp [L,m,Finset.card_powersetCard]
  have hlow : c/16 ≤ q*(p/4) := by
    have hq : (m:ℝ) ≤ 2*q := by
      unfold q
      exact_mod_cast (show m ≤ 2*(m+1-j) by omega)
    have hm : (Fintype.card I:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast hs
    have hp := mul_le_mul_of_nonneg_right (hm.trans (show (2:ℝ)*(m:ℝ) ≤ 4*q by linarith only [hq])) hp₀
    linarith only [hp,hc]
  have hfac : 0 < (j.factorial:ℝ) := by positivity
  have hchoose : q^j ≤ (L.card:ℝ)*(j.factorial:ℝ) := by
    unfold q
    rw [hcount, mul_comm]
    exact_mod_cast ((Nat.pow_sub_le_descFactorial m j).trans_eq
      (Nat.descFactorial_eq_factorial_mul_choose m j))
  have hpow : (c/16)^j ≤ (L.card:ℝ)*(j.factorial:ℝ)*(p/4)^j := by
    calc
      _ ≤ (q*(p/4))^j := pow_le_pow_left₀ (by positivity) hlow j
      _ = q^j*(p/4)^j := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hchoose (by positivity)
  have hsum : ∑ _small ∈ L, Real.exp (-11*C)*(p/4)^j ≤
      ∑ small ∈ L, tribesInterleavingWeight split small a b p :=
    Finset.sum_le_sum (tribesInterleavingLayerWeight_lower split j a b hp₀ hp₁ hC hprob).2
  apply (div_le_iff₀ hfac).mpr
  calc
    _ ≤ Real.exp (-11*C)*((L.card:ℝ)*(j.factorial:ℝ)*(p/4)^j) :=
      mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    _ = (∑ _small ∈ L, Real.exp (-11*C)*(p/4)^j)*(j.factorial:ℝ) := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsum hfac.le

end
end LeanPapers.LowRankCuts
