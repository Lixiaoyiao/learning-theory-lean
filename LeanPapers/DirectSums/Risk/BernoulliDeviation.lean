import LeanPapers.DirectSums.Risk.CompressionGeneralization

/-! A binomial absolute-deviation lower bound at all positive variances of interest. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

def iidSumStatistic {Z : Type*} {n : ℕ} (g : Z → ℝ) (s : Fin n → Z) : ℝ := ∑ i, g (s i)

private theorem iidSumStatistic_cons {Z : Type*} {n : ℕ} (g : Z → ℝ) (a : Z) (s : Fin n → Z) :
    iidSumStatistic g (Fin.cons a s) = g a + iidSumStatistic g s := by
  unfold iidSumStatistic
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]

private theorem iid_centered_sum_mean {Z : Type*} [Fintype Z] (p : Law Z) (g : Z → ℝ)
    (hg : p.expect g = 0) (n : ℕ) :
    (Law.pi (fun _ : Fin n => p)).expect (iidSumStatistic g) = 0 := by
  induction n with
  | zero =>
    change (Law.pi (fun _ : Fin 0 => p)).expect (fun s => ∑ i, g (s i)) = 0
    simp
  | succ n ih =>
    rw [Law.expect_iid_insert p 0]
    simp only [Fin.insertNth_zero',iidSumStatistic_cons,Law.expect_add,Law.expect_const,hg,zero_add]
    exact ih

theorem iid_centered_sum_square {Z : Type*} [Fintype Z] (p : Law Z) (g : Z → ℝ)
    (hg : p.expect g = 0) (n : ℕ) :
    (Law.pi (fun _ : Fin n => p)).expect (fun s => (iidSumStatistic g s)^2) =
      (n : ℝ)*p.expect (fun a => (g a)^2) := by
  induction n with
  | zero => simp [iidSumStatistic]
  | succ n ih =>
    rw [Law.expect_iid_insert p 0]
    have h (s : Fin n → Z) : (p.expect (fun a => (iidSumStatistic g (Fin.cons a s))^2)) =
        p.expect (fun a => (g a)^2) + (iidSumStatistic g s)^2 := by
      have he (a : Z) : (iidSumStatistic g (Fin.cons a s))^2 =
          (g a)^2 + (2*iidSumStatistic g s)*g a + (iidSumStatistic g s)^2 := by
        rw [iidSumStatistic_cons]
        ring
      simp only [he,Law.expect_add,Law.expect_mul_left,Law.expect_const,hg,mul_zero,add_zero]
    simp only [Fin.insertNth_zero',h,Law.expect_add,Law.expect_const,ih,Nat.cast_succ]
    ring

private theorem iid_centered_sum_fourth {Z : Type*} [Fintype Z] (p : Law Z) (g : Z → ℝ)
    (hg : p.expect g = 0) (hb : ∀ a, |g a| ≤ 1) (n : ℕ) :
    (Law.pi (fun _ : Fin n => p)).expect (fun s => (iidSumStatistic g s)^4) ≤
      3*((n : ℝ)*p.expect (fun a => (g a)^2))^2 + (n : ℝ)*p.expect (fun a => (g a)^2) := by
  let v := p.expect (fun a => (g a)^2)
  let m₃ := p.expect (fun a => (g a)^3)
  let m₄ := p.expect (fun a => (g a)^4)
  have h₄ : m₄ ≤ v := p.expect_mono (fun a => by
    have he : (g a)^2 ≤ 1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hb a) 2
    nlinarith only [mul_nonneg (sq_nonneg (g a)) (sub_nonneg.mpr he)])
  change _ ≤ 3*((n : ℝ)*v)^2+(n : ℝ)*v
  induction n with
  | zero => simp [iidSumStatistic]
  | succ n ih =>
    rw [Law.expect_iid_insert p 0]
    have h (s : Fin n → Z) : (p.expect (fun a => (iidSumStatistic g (Fin.cons a s))^4)) =
        (iidSumStatistic g s)^4 + (6*v)*(iidSumStatistic g s)^2 + (4*m₃)*iidSumStatistic g s + m₄ := by
      have he (a : Z) : (iidSumStatistic g (Fin.cons a s))^4 =
          (g a)^4 + (4*iidSumStatistic g s)*(g a)^3 + (6*(iidSumStatistic g s)^2)*(g a)^2 +
            (4*(iidSumStatistic g s)^3)*g a + (iidSumStatistic g s)^4 := by
        rw [iidSumStatistic_cons]
        ring
      simp only [he,Law.expect_add,Law.expect_mul_left,Law.expect_const,hg,mul_zero,add_zero]
      change m₄ + (4*iidSumStatistic g s)*m₃ + (6*(iidSumStatistic g s)^2)*v + _ = _
      ring
    simp only [Fin.insertNth_zero',h,Law.expect_add,Law.expect_mul_left,Law.expect_const]
    rw [show (Law.pi (fun _ : Fin n => p)).expect (fun s => iidSumStatistic g s) = 0 from iid_centered_sum_mean p g hg n,
      iid_centered_sum_square p g hg n, mul_zero,add_zero]
    change (Law.pi (fun _ : Fin n => p)).expect (fun s => (iidSumStatistic g s)^4) +
      6*v*((n : ℝ)*v)+m₄ ≤ _
    push_cast
    nlinarith only [ih,h₄,sq_nonneg v]

/-- A bounded centered iid sum with total variance at least a quarter has expected
absolute value at least one eighth of its standard deviation. -/
theorem iid_centered_sum_abs_lower {Z : Type*} [Fintype Z] (p : Law Z) (g : Z → ℝ)
    (hg : p.expect g = 0) (hb : ∀ a, |g a| ≤ 1) (n : ℕ)
    (hu : (1/4 : ℝ) ≤ (n : ℝ)*p.expect (fun a => (g a)^2)) :
    Real.sqrt ((n : ℝ)*p.expect (fun a => (g a)^2))/8 ≤
      (Law.pi (fun _ : Fin n => p)).expect (fun s => |iidSumStatistic g s|) := by
  let Q := Law.pi (fun _ : Fin n => p)
  let u := (n : ℝ)*p.expect (fun a => (g a)^2)
  change (1/4 : ℝ) ≤ u at hu
  let S := Real.sqrt u
  let t (s : Fin n → Z) := |iidSumStatistic g s|/(4*S)
  have hu₀ : 0 < u := by linarith
  have hS : 0 < S := Real.sqrt_pos.mpr hu₀
  have hDiv₂ : (4*S)^2 = 16*u := by rw [mul_pow,Real.sq_sqrt hu₀.le]; ring
  have hDiv₄ : (4*S)^4 = 256*u^2 := by rw [show (4 : ℕ)=2*2 by decide,pow_mul,hDiv₂]; ring
  have ht₂ : Q.expect (fun s => (t s)^2) = 1/16 := by
    have he (s : Fin n → Z) : (t s)^2 = ((4*S)^2)⁻¹ * (iidSumStatistic g s)^2 := by
      unfold t
      rw [div_pow,sq_abs,div_eq_inv_mul]
    simp only [he,Law.expect_mul_left,hDiv₂]
    rw [show Q.expect (fun s => (iidSumStatistic g s)^2) = u from iid_centered_sum_square p g hg n]
    field_simp
  have hsum₄ : Q.expect (fun s => (iidSumStatistic g s)^4) ≤ 7*u^2 := by
    have he : Q.expect (fun s => (iidSumStatistic g s)^4) ≤ 3*u^2+u := iid_centered_sum_fourth p g hg hb n
    nlinarith only [he,mul_le_mul_of_nonneg_left hu hu₀.le]
  have ht₄ : Q.expect (fun s => (t s)^4) ≤ 7/256 := by
    have he (s : Fin n → Z) : (t s)^4 = ((4*S)^4)⁻¹ * (iidSumStatistic g s)^4 := by
      unfold t
      rw [div_pow,div_eq_inv_mul]
      have ha (x : ℝ) : |x|^4 = x^4 := by rw [show (4 : ℕ)=2*2 by decide,pow_mul,sq_abs,← pow_mul]
      rw [ha]
    simp only [he,Law.expect_mul_left,hDiv₄]
    apply (mul_le_mul_of_nonneg_left hsum₄ (by positivity : 0 ≤ (256*u^2)⁻¹)).trans_eq
    field_simp
  have hpoint (s : Fin n → Z) : (t s)^2 - (t s)^4 ≤ t s := by
    have hh : 0 ≤ t s := by unfold t; positivity
    by_cases h : t s ≤ 1
    · nlinarith only [mul_nonneg hh (sub_nonneg.mpr h), pow_nonneg hh 4]
    · have h₁ : 1 ≤ (t s)^2 := one_le_pow₀ (le_of_not_ge h)
      nlinarith only [mul_nonneg (sq_nonneg (t s)) (sub_nonneg.mpr h₁),hh]
  have he := Q.expect_mono hpoint
  rw [Law.expect_sub,ht₂] at he
  have hval : 1/32 ≤ Q.expect t := by linarith only [he,ht₄]
  have heq : Q.expect t = (Q.expect (fun s => |iidSumStatistic g s|))/(4*S) := by
    unfold t
    simp only [div_eq_inv_mul,Law.expect_mul_left]
  rw [heq] at hval
  have hbound := (le_div_iff₀ (show 0 < 4*S by positivity)).mp hval
  change S/8 ≤ Q.expect _
  linarith only [hbound]

/-- If the binomial variance is at least a quarter, the mean absolute deviation
of the number of observations in `E` is at least a fixed fraction of its deviation scale. -/
theorem iid_indicator_absDeviation_lower {Z : Type*} [Fintype Z] (p : Law Z) (E : Z → Prop) (n : ℕ)
    (hvar : (1/4 : ℝ) ≤ (n : ℝ)*(p.eventMass E*(1-p.eventMass E))) :
    Real.sqrt ((n : ℝ)*(p.eventMass E*(1-p.eventMass E)))/8 ≤
      (Law.pi (fun _ : Fin n => p)).expect (fun s =>
        |(∑ i, @ite ℝ (E (s i)) (Classical.propDecidable _) 1 0)-(n : ℝ)*p.eventMass E|) := by
  let μ := p.eventMass E
  let ind (z : Z) : ℝ := if E z then 1 else 0
  let g (z : Z) := ind z-μ
  have hmean : p.expect ind = μ := rfl
  have hμ₀ : 0 ≤ μ := p.expect_nonneg _ (fun _ => by split <;> norm_num)
  have hμ₁ : μ ≤ 1 := p.expect_le_one _ (fun _ => by split <;> norm_num)
  have hg : p.expect g = 0 := by unfold g; rw [Law.expect_sub,hmean,Law.expect_const,sub_self]
  have hb (z : Z) : |g z| ≤ 1 := by
    unfold g ind
    split <;> apply abs_le.mpr <;> constructor <;> linarith only [hμ₀,hμ₁]
  have hs : p.expect (fun a => (g a)^2) = μ*(1-μ) := by
    have hpoint (z : Z) : (g z)^2 = (1-2*μ)*ind z+μ^2 := by
      unfold g ind
      split <;> ring
    simp only [hpoint,Law.expect_add,Law.expect_mul_left,hmean,Law.expect_const]
    ring
  have hv : (1/4 : ℝ) ≤ (n : ℝ)*p.expect (fun a => (g a)^2) := by rwa [hs]
  have h := iid_centered_sum_abs_lower p g hg hb n hv
  rw [hs] at h
  simp only [iidSumStatistic,g,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  exact h

end LeanPapers.DirectSums.Risk
