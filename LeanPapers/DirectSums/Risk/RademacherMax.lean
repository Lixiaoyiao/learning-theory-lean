import LeanPapers.DirectSums.Risk.AdaptiveEntropy
import LeanPapers.DirectSums.Risk.MarginContraction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Finite sub-Gaussian maxima of signed sums, without a small-parameter restriction. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

/-- The maximum score over a finite nonempty family. -/
def finiteScoreMax {G : Type*} [Fintype G] [Nonempty G] (f : G → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty f

theorem le_finiteScoreMax {G : Type*} [Fintype G] [Nonempty G] (f : G → ℝ) (g : G) : f g ≤ finiteScoreMax f :=
  Finset.le_sup' f (Finset.mem_univ g)

theorem finiteScoreMax_le {G : Type*} [Fintype G] [Nonempty G] {f : G → ℝ} {a : ℝ}
    (h : ∀ g, f g ≤ a) : finiteScoreMax f ≤ a :=
  Finset.sup'_le Finset.univ_nonempty f (fun g _ => h g)

theorem finiteScoreMax_attained {G : Type*} [Fintype G] [Nonempty G] (f : G → ℝ) :
    ∃ g, finiteScoreMax f = f g := by
  obtain ⟨g, _, hg⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  exact ⟨g,hg⟩

def signedSum {n : ℕ} (u : Fin n → ℝ) (s : Fin n → Bool) : ℝ :=
  ∑ i, rademacherSign (s i)*u i

theorem signedSum_sub {n : ℕ} (u v : Fin n → ℝ) (s : Fin n → Bool) :
    signedSum (fun i => u i-v i) s = signedSum u s - signedSum v s := by
  simp only [signedSum,mul_sub,Finset.sum_sub_distrib]

/-- The exact independent-sign moment bound follows from `cosh t ≤ exp(t²/2)`. -/
theorem signedSum_mgf_le {n : ℕ} (u : Fin n → ℝ) (θ : ℝ) :
    (Law.pi (fun _ : Fin n => fairBit)).expect (fun s => Real.exp (θ*signedSum u s)) ≤
      Real.exp (θ^2*(∑ i,u i^2)/2) := by
  have hf (s : Fin n → Bool) : Real.exp (θ*signedSum u s) =
      ∏ i, Real.exp ((θ*u i)*rademacherSign (s i)) := by
    unfold signedSum
    rw [← Real.exp_sum, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [hf]
  rw [Law.expect_pi (fun _ : Fin n => fairBit) (fun i b => Real.exp ((θ*u i)*rademacherSign b))]
  calc
    _ ≤ ∏ i, Real.exp ((θ*u i)^2/2) := by
      apply Finset.prod_le_prod (fun i _ => fairBit.expect_nonneg _ (fun _ => (Real.exp_pos _).le))
      intro i _
      rw [fairBit_expect]
      simp only [rademacherSign,Bool.false_eq_true,if_false,if_true,mul_neg,mul_one]
      rw [add_comm,← Real.cosh_eq]
      exact Real.cosh_le_exp_half_sq (θ*u i)
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      have he (i : Fin n) : (θ*u i)^2/2 = (θ^2/2)*u i^2 := by ring
      simp only [he,← Finset.mul_sum]
      ring

/-- A family with a uniform squared-radius bound costs its log-cardinality in
expected maximum signed score. -/
theorem expected_signedSum_max_le {G : Type*} [Fintype G] [Nonempty G] {n : ℕ}
    (u : G → Fin n → ℝ) {V E : ℝ} (hV : 0 < V) (hE : 0 < E)
    (hsize : Real.log (Fintype.card G : ℝ) ≤ E) (hradius : ∀ g, (∑ i, u g i^2) ≤ V) :
    (Law.pi (fun _ : Fin n => fairBit)).expect (fun s => finiteScoreMax (fun g => signedSum (u g) s)) ≤
      2 * Real.sqrt (E*V) := by
  let Q := Law.pi (fun _ : Fin n => fairBit)
  let θ := Real.sqrt (E/V)
  have hθ : 0 < θ := Real.sqrt_pos.mpr (div_pos hE hV)
  have hmgf (g : G) : Q.expect (fun s => Real.exp (θ*signedSum (u g) s - θ^2*V)) ≤ 1 := by
    have he : Q.expect (fun s => Real.exp (θ*signedSum (u g) s - θ^2*V)) =
        (Real.exp (θ^2*V))⁻¹ * Q.expect (fun s => Real.exp (θ*signedSum (u g) s)) := by
      rw [← Law.expect_mul_left]
      apply congrArg Q.expect
      funext s
      rw [Real.exp_sub,div_eq_inv_mul]
    rw [he]
    have hb : θ^2*(∑ i,u g i^2)/2 ≤ θ^2*V := by
      nlinarith only [mul_le_mul_of_nonneg_left (hradius g) (sq_nonneg θ), mul_nonneg (sq_nonneg θ) hV.le]
    have h := (signedSum_mgf_le (u g) θ).trans (Real.exp_le_exp.mpr hb)
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (inv_mul_cancel₀ (Real.exp_pos _).ne')
  choose select hselect using fun s => finiteScoreMax_attained (fun g => signedSum (u g) s)
  have h := Law.expected_adaptive_score_le Q select (fun g => signedSum (u g)) (fun _ _ => V) hθ hmgf
  simp only [← hselect,Law.expect_const] at h
  have hsum : Q.expect (fun s => finiteScoreMax (fun g => signedSum (u g) s)) ≤ E/θ+θ*V :=
    h.trans (add_le_add (div_le_div_of_nonneg_right hsize hθ.le) le_rfl)
  have ht : θ^2 * V = E := (eq_div_iff hV.ne').mp (Real.sq_sqrt (div_nonneg hE.le hV.le))
  have hdiv : E/θ = θ*V := (div_eq_iff hθ.ne').mpr (by nlinarith only [ht])
  have hroot : θ*V = Real.sqrt (E*V) := by
    calc
      _ = Real.sqrt (E/V)*Real.sqrt (V^2) := by rw [Real.sqrt_sq hV.le]
      _ = _ := by rw [← Real.sqrt_mul (div_nonneg hE.le hV.le)]; congr 1; field_simp
  rw [hdiv,hroot] at hsum
  linarith only [hsum]

end LeanPapers.DirectSums.Risk
