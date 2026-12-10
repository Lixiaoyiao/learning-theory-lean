import LeanPapers.LowRankCuts.SmallDNFClass
import LeanPapers.LowRankCuts.Amplification
import LeanPapers.LowRankCuts.NoiseEnergy
import LeanPapers.LowRankCuts.UniformProductAverage
import LeanPapers.LowRankCuts.BoostingProbability
import LeanPapers.LowRankCuts.DependentMoments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! A uniformly random table is nearly uncorrelated with all bounded-size DNF comparators. -/

namespace LeanPapers.LowRankCuts

open scoped Classical BigOperators

noncomputable section

def tableLabel {Ω : Type*} (g : Cube Ω) (x : Ω) : ℝ := bitValue (g x)

private theorem table_exp_moment_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {h : Ω → ℝ} (hh : IsBounded h) (θ : ℝ) :
    average (fun g : Cube Ω => Real.exp (θ*correlation (tableLabel g) h)) ≤
      Real.exp (θ^2/(2*(Fintype.card Ω:ℝ))) := by
  let N := (Fintype.card Ω:ℝ)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  let a (x : Ω) := θ/N*h x
  have he (g : Cube Ω) : Real.exp (θ*correlation (tableLabel g) h) =
      ∏ x, Real.exp (a x*bitValue (g x)) := by
    rw [← Real.exp_sum]
    unfold correlation average
    rw [← mul_assoc,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    dsimp [tableLabel,a,N]
    ring
  simp_rw [he]
  rw [average_uniform_pi_prod (fun x (b : Bool) => Real.exp (a x*bitValue b))]
  have hBit (x : Ω) : average (fun b : Bool => Real.exp (a x*bitValue b)) ≤ Real.exp ((a x)^2/2) := by
    rw [average,Fintype.card_bool,Fintype.sum_bool]
    simp only [bitValue,Bool.false_eq_true,if_false,if_true,mul_neg,mul_one]
    have hEq : ((2:ℕ):ℝ)⁻¹ * (Real.exp (a x) + Real.exp (-a x)) = Real.cosh (a x) := by
      rw [Real.cosh_eq]
      norm_num
      ring
    rw [hEq]
    exact Real.cosh_le_exp_half_sq _
  calc
    _ ≤ ∏ x, Real.exp ((a x)^2/2) := Finset.prod_le_prod
      (fun x _ => average_nonneg (fun _ => (Real.exp_pos _).le)) (fun x _ => hBit x)
    _ = Real.exp (∑ x, (a x)^2/2) := (Real.exp_sum _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      calc
        (∑ x, (a x)^2/2) ≤ ∑ _ : Ω, (θ/N)^2/2 := by
          apply Finset.sum_le_sum
          intro x _
          have hx : h x ^ 2 ≤ 1 := by
            rw [← sq_abs]
            exact pow_le_one₀ (abs_nonneg _) (hh x)
          dsimp [a]
          rw [mul_pow]
          nlinarith [mul_nonneg (sq_nonneg (θ/N)) (sub_nonneg.mpr hx)]
        _ = _ := by
          rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
          change N*((θ/N)^2/2) = θ^2/(2*N)
          field_simp

/-- One-sided bound with respect to the actual uniform truth-table law. -/
theorem randomTable_corr_one_tail {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {h : Ω → ℝ} (hh : IsBounded h) {ν : ℝ} (hν : 0 < ν) :
    eventMass (fun g : Cube Ω => ν < correlation (tableLabel g) h) ≤
      Real.exp (-(Fintype.card Ω:ℝ)*ν^2/2) := by
  let N := (Fintype.card Ω:ℝ)
  let θ := N*ν
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  have hθ : 0 < θ := mul_pos hN hν
  calc
    _ ≤ average (fun g : Cube Ω => Real.exp (θ*correlation (tableLabel g) h-θ*ν)) := by
      apply average_mono
      intro g
      by_cases hg : ν < correlation (tableLabel g) h
      · rw [indicator,if_pos hg]
        exact Real.one_le_exp_iff.mpr (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hg.le hθ.le))
      · rw [indicator,if_neg hg]
        exact (Real.exp_pos _).le
    _ ≤ Real.exp (θ^2/(2*N))*((Real.exp (θ*ν))⁻¹) := by
      simp_rw [Real.exp_sub,div_eq_mul_inv,average_mul_const]
      exact mul_le_mul_of_nonneg_right (table_exp_moment_le hh θ) (by positivity)
    _ = _ := by
      rw [← div_eq_mul_inv,← Real.exp_sub]
      congr 1
      dsimp [θ]
      field_simp
      ring

theorem randomTable_corr_abs_tail {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {h : Ω → ℝ} (hh : IsBounded h) {ν : ℝ} (hν : 0 < ν) :
    eventMass (fun g : Cube Ω => ν < |correlation (tableLabel g) h|) ≤
      2*Real.exp (-(Fintype.card Ω:ℝ)*ν^2/2) := by
  let h' (x : Ω) := -h x
  have hh' : IsBounded h' := fun x => by simpa only [h',abs_neg] using hh x
  have hs (g : Cube Ω) : correlation (tableLabel g) h' = -correlation (tableLabel g) h := by
    unfold correlation h'
    simp only [mul_neg,average_neg]
  have hSubset : ∀ g : Cube Ω, ν < |correlation (tableLabel g) h| →
      ν < correlation (tableLabel g) h ∨ ν < correlation (tableLabel g) h' := by
    intro g hg
    rw [hs]
    by_contra! hn
    exact (not_lt_of_ge (abs_le.mpr ⟨by linarith [hn.2],hn.1⟩)) hg
  refine (eventMass_mono hSubset).trans ((eventMass_or_le _ _).trans ?_)
  linarith [randomTable_corr_one_tail hh hν,randomTable_corr_one_tail hh' hν]

/-- Union bound over all size-at-most-s formulas on the ancillary cube,
including repeated terms and formulas containing the empty conjunction. -/
theorem randomTable_smallDNF_corr_tail {J : Type*} [Fintype J] [DecidableEq J] (s : ℕ)
    {ν : ℝ} (hν : 0 < ν) :
    eventMass (fun g : Cube (Cube J) =>
      ∃ c ∈ smallDNFClass J s, ν < |correlation (tableLabel g) c|) ≤
      2*((3^Fintype.card J+1:ℕ):ℝ)^s*Real.exp (-(Fintype.card (Cube J):ℝ)*ν^2/2) := by
  let Bad (c : SmallDNFCode J s) (g : Cube (Cube J)) := ν < |correlation (tableLabel g) (decodeSmallDNF c)|
  have hSub : ∀ g : Cube (Cube J),
      (∃ c ∈ smallDNFClass J s, ν < |correlation (tableLabel g) c|) → ∃ d, Bad d g := by
    rintro g ⟨c,hc,hErr⟩
    obtain ⟨d,rfl⟩ := smallDNF_has_code hc
    exact ⟨d,hErr⟩
  have hUpper (g : Cube (Cube J)) : indicator (fun y => ∃ d, Bad d y) g ≤ ∑ d, indicator (Bad d) g := by
    by_cases h : ∃ d, Bad d g
    · obtain ⟨d,hd⟩ := h
      rw [indicator,if_pos ⟨d,hd⟩]
      have h1 : indicator (Bad d) g = 1 := if_pos hd
      rw [← h1]
      exact Finset.single_le_sum (f := fun d => indicator (Bad d) g)
        (fun j _ => by change 0 ≤ (if Bad j g then (1:ℝ) else 0); split_ifs <;> norm_num)
        (Finset.mem_univ d)
    · rw [indicator,if_neg h]
      exact Finset.sum_nonneg (fun d _ => by unfold indicator; split_ifs <;> norm_num)
  refine (eventMass_mono hSub).trans ((average_mono hUpper).trans ?_)
  rw [average_finset_sum]
  have hEach (d : SmallDNFCode J s) := randomTable_corr_abs_tail ((decodeSmallDNF_isSigned d).isBounded) hν
  refine (Finset.sum_le_sum (fun d _ => hEach d)).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,smallDNFCode_card,Nat.cast_pow]
  ring

end

end LeanPapers.LowRankCuts
