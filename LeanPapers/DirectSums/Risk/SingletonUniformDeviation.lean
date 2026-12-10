import LeanPapers.DirectSums.Risk.MarginContraction
import LeanPapers.DirectSums.Risk.BernoulliDeviation
import LeanPapers.DirectSums.Graph

/-! The finite graph-dimension-zero case of the uniform deviation theorem. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

private theorem expected_abs_le_sqrt_square {Z : Type*} [Fintype Z] (p : Law Z) (g : Z → ℝ) :
    p.expect (fun a => |g a|) ≤ Real.sqrt (p.expect (fun a => (g a)^2)) := by
  let b := p.expect (fun a => |g a|)
  have hb : 0 ≤ b := p.expect_nonneg _ (fun _ => abs_nonneg _)
  have h (a : Z) : (|g a|-b)^2 = (g a)^2 - 2*b*|g a| + b^2 := by rw [sub_pow_two,sq_abs]; ring
  have he := p.expect_nonneg (fun a => (|g a|-b)^2) (fun _ => sq_nonneg _)
  simp only [h,Law.expect_add,Law.expect_sub,Law.expect_mul_left,Law.expect_const] at he
  change 0 ≤ p.expect (fun a => (g a)^2)-2*b*b+b^2 at he
  exact (Real.le_sqrt hb (p.expect_nonneg _ (fun _ => sq_nonneg _))).mpr (by nlinarith only [he])

private theorem expect_singleton_deviation_le {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y)
    (p : Law (X × Y)) {n : ℕ} (hn : 0 < n) :
    (Law.pi (fun _ : Fin n => p)).expect (fun s => |empiricalLoss s f-populationLoss p f|) ≤
      1/Real.sqrt (n : ℝ) := by
  let μ := populationLoss p f
  let g (z : X × Y) := error (f z.1) z.2 - μ
  have hμ₀ : 0 ≤ μ := p.expect_nonneg _ (fun _ => error_nonneg _ _)
  have hμ₁ : μ ≤ 1 := p.expect_le_one _ (fun _ => error_le_one _ _)
  have hg : p.expect g = 0 := by unfold g μ populationLoss; rw [Law.expect_sub,Law.expect_const,sub_self]
  have hg₁ (z : X×Y) : (g z)^2 ≤ 1 := by
    have he : |g z| ≤ 1 := abs_le.mpr ⟨by unfold g; linarith [error_nonneg (f z.1) z.2],
      by unfold g; linarith [error_le_one (f z.1) z.2]⟩
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) he 2
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let Q := Law.pi (fun _ : Fin n => p)
  have he (s : Fin n → X×Y) : |empiricalLoss s f-populationLoss p f| = (n : ℝ)⁻¹ * |iidSumStatistic g s| := by
    have hs : empiricalLoss s f-populationLoss p f = iidSumStatistic g s/(n : ℝ) := by
      unfold empiricalLoss iidSumStatistic g μ
      simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp
    rw [hs,abs_div,abs_of_nonneg hn'.le,div_eq_inv_mul]
  rw [show (Law.pi (fun _ : Fin n => p)).expect (fun s => |empiricalLoss s f-populationLoss p f|) =
    Q.expect (fun s => (n : ℝ)⁻¹ * |iidSumStatistic g s|) from congrArg Q.expect (funext he),Law.expect_mul_left]
  have hVar : Q.expect (fun s => (iidSumStatistic g s)^2) ≤ n := by
    rw [iid_centered_sum_square p g hg n]
    exact (mul_le_mul_of_nonneg_left (p.expect_le_one _ hg₁) hn'.le).trans_eq (mul_one _)
  calc
    _ ≤ (n : ℝ)⁻¹ * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_left
        ((expected_abs_le_sqrt_square Q _).trans (Real.sqrt_le_sqrt hVar)) (by positivity)
    _ = _ := by
      rw [show (n : ℝ)⁻¹ = (Real.sqrt (n : ℝ)*Real.sqrt n)⁻¹ from congrArg Inv.inv (Real.mul_self_sqrt hn'.le).symm,
        mul_inv,mul_assoc,inv_mul_cancel₀ (Real.sqrt_pos.mpr hn').ne',mul_one,one_div]

private theorem sign_sum_abs_lower {n : ℕ} (hn : 0 < n) :
    Real.sqrt (n : ℝ)/8 ≤ (Law.pi (fun _ : Fin n => fairBit)).expect (fun s => |iidSumStatistic rademacherSign s|) := by
  have hsg : fairBit.expect rademacherSign = 0 := by rw [fairBit_expect]; norm_num [rademacherSign]
  have hsq : fairBit.expect (fun b => rademacherSign b ^ 2) = 1 := by rw [fairBit_expect]; norm_num [rademacherSign]
  have hu : (1/4 : ℝ) ≤ (n : ℝ)*fairBit.expect (fun b => rademacherSign b ^ 2) := by
    rw [hsq,mul_one]
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  simpa only [hsq,mul_one] using iid_centered_sum_abs_lower fairBit rademacherSign hsg
    (fun b => (abs_rademacherSign b).le) n hu

private theorem expect_singleton_deviation_lower {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y) (x : X) (y : Y)
    (hy : y ≠ f x) {n : ℕ} (hn : 0 < n) :
    1/(16*Real.sqrt (n : ℝ)) ≤ uniformDeviation {f} n := by
  let z (b : Bool) : X×Y := (x,if b then y else f x)
  let p := fairBit.map z
  let Q := Law.pi (fun _ : Fin n => fairBit)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn'
  have he (b : Bool) : error (f (z b).1) (z b).2 = (1+rademacherSign b)/2 := by
    cases b <;> norm_num [error,z,rademacherSign,Ne.symm hy]
  have hPop : populationLoss p f = 1/2 := by
    unfold populationLoss p
    rw [Law.expect_map,fairBit_expect]
    change (error (f (z false).1) (z false).2+error (f (z true).1) (z true).2)/2 = _
    rw [he,he]
    norm_num [rademacherSign]
  have hEval (s : Fin n → Bool) : |empiricalLoss (fun i => z (s i)) f - populationLoss p f| =
      (2*(n : ℝ))⁻¹ * |iidSumStatistic rademacherSign s| := by
    have hs : empiricalLoss (fun i => z (s i)) f - populationLoss p f = iidSumStatistic rademacherSign s/(2*(n : ℝ)) := by
      unfold empiricalLoss
      simp only [he,hPop,iidSumStatistic,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib,
        Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fin,mul_one]
      field_simp
      ring
    rw [hs,abs_div,abs_of_nonneg (by positivity : 0≤2*(n : ℝ)),div_eq_inv_mul]
  unfold uniformDeviation
  let φ (μ : Law (X × Y)) := (Law.pi (fun _ : Fin n => μ)).expect (fun s => |empiricalLoss s f-populationLoss μ f|)
  simp only [Set.image_singleton,csSup_singleton]
  change 1/(16*Real.sqrt (n : ℝ)) ≤ sSup (Set.range φ)
  have hbdd : BddAbove (Set.range φ) := by
    refine ⟨1/Real.sqrt (n : ℝ),?_⟩
    rintro _ ⟨μ,rfl⟩
    exact expect_singleton_deviation_le f μ hn
  apply le_trans _ (le_csSup hbdd (Set.mem_range_self p))
  unfold φ
  rw [show (Law.pi (fun _ : Fin n => p)) = Q.map (fun s i => z (s i)) from (Law.map_pi _ _).symm,Law.expect_map]
  change _ ≤ Q.expect (fun s => |empiricalLoss (fun i => z (s i)) f-populationLoss p f|)
  simp only [hEval,Law.expect_mul_left]
  have h := mul_le_mul_of_nonneg_left (sign_sum_abs_lower hn) (show 0 ≤ (2*(n : ℝ))⁻¹ by positivity)
  change (2*(n : ℝ))⁻¹ * (Real.sqrt (n : ℝ)/8) ≤ _ at h
  apply le_trans _ h
  field_simp
  rw [Real.sq_sqrt hn'.le]
  linarith

/-- The finite singleton class has the square-root deviation rate when two different
labels are available at some input. -/
theorem uniformDeviation_singleton_sqrt {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    (f : X → Y) (hne : ∃ y z : Y, y ≠ z) {n : ℕ} (hn : 0 < n) :
    1/(16*Real.sqrt (n : ℝ)) ≤ uniformDeviation {f} n ∧ uniformDeviation {f} n ≤ 1/Real.sqrt (n : ℝ) := by
  let x := Classical.choice ‹Nonempty X›
  obtain ⟨y,z,hyz⟩ := hne
  have hb : ∃ y : Y, y ≠ f x := by
    by_cases h : y = f x
    · exact ⟨z,fun he => hyz (h.trans he.symm)⟩
    · exact ⟨y,h⟩
  obtain ⟨b,hb⟩ := hb
  refine ⟨expect_singleton_deviation_lower f x b hb hn,?_⟩
  unfold uniformDeviation
  letI : Nonempty (Law (X × Y)) := ⟨Law.point (x,f x)⟩
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨p,rfl⟩
  simpa only [Set.image_singleton,csSup_singleton] using expect_singleton_deviation_le f p hn

/-- With a one-element label space every loss vanishes, including empirical deviation. -/
theorem uniformDeviation_eq_zero_subsingleton_labels {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [Subsingleton Y]
    {H : Set (X → Y)} (hH : H.Nonempty) (n : ℕ) : uniformDeviation H n = 0 := by
  have he (a b : Y) : error a b = 0 := by rw [Subsingleton.elim b a]; simp [error]
  have h (p : Law (X×Y)) (s : Fin n → X×Y) (f : X→Y) : |empiricalLoss s f-populationLoss p f| = 0 := by
    simp [empiricalLoss,populationLoss,he]
  have hs (p : Law (X×Y)) (s : Fin n → X×Y) :
      ((fun f => |empiricalLoss s f-populationLoss p f|) '' H) = {0} := by
    obtain ⟨f,hf⟩ := hH
    ext z
    constructor
    · rintro ⟨g,_,rfl⟩
      exact Set.mem_singleton_iff.mpr (h p s g)
    · rintro (rfl : z = 0)
      exact ⟨f,hf,h p s f⟩
  unfold uniformDeviation
  simp only [hs,csSup_singleton,Law.expect_const]
  letI : Nonempty (Law (X×Y)) := ⟨Law.point (Classical.choice ‹Nonempty X›,Classical.choice ‹Nonempty Y›)⟩
  rw [Set.range_const,csSup_singleton]

/-- A graph-dimension-zero class contains exactly one concept. -/
theorem singleton_of_hasGraphDim_zero {X Y : Type*} {H : Set (X → Y)} (hH : HasGraphDim H 0) :
    ∃ f : X → Y, H = {f} := by
  obtain ⟨x,lab,hsel⟩ := hH.1
  obtain ⟨f,hf,_⟩ := hsel (fun _ => false)
  refine ⟨f,Set.ext fun g => ⟨fun hg => Set.mem_singleton_iff.mpr ?_, fun hg => (Set.mem_singleton_iff.mp hg).symm ▸ hf⟩⟩
  by_contra hne
  have hx : ∃ x, g x ≠ f x := by
    by_contra! he
    exact hne (funext he)
  obtain ⟨z,hz⟩ := hx
  have hshat : GraphShatters H (fun _ : Fin 1 => z) := by
    refine ⟨fun _ => f z, fun b => ?_⟩
    cases hb : b 0 with
    | false => exact ⟨g,hg,fun i => by rw [Subsingleton.elim i 0]; simp [hb,hz]⟩
    | true => exact ⟨f,hf,fun i => by rw [Subsingleton.elim i 0]; simp [hb]⟩
  exact Nat.not_succ_le_zero _ (hH.2 1 _ hshat)

/-- The actual graph-zero branch of Theorem 4.1 on finite alphabets with two labels. -/
theorem uniformDeviation_graphZero_sqrt {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    {H : Set (X → Y)} (hH : HasGraphDim H 0) (hne : ∃ y z : Y, y ≠ z) {n : ℕ} (hn : 0 < n) :
    1/(16*Real.sqrt (n : ℝ)) ≤ uniformDeviation H n ∧ uniformDeviation H n ≤ 1/Real.sqrt (n : ℝ) := by
  obtain ⟨f,rfl⟩ := singleton_of_hasGraphDim_zero hH
  exact uniformDeviation_singleton_sqrt f hne hn

end LeanPapers.DirectSums.Risk
