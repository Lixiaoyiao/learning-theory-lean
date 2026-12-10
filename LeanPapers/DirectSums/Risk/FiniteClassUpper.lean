import LeanPapers.DirectSums.Risk.AdaptiveEntropy
import LeanPapers.DirectSums.Risk.AgnosticRate

/-! A deterministic finite-class agnostic learner, with no game-value premise. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

variable {X Y : Type*} [Fintype X] [Fintype Y]

private def centeredLoss (p : Law (X × Y)) (h : X → Y) (z : X × Y) : ℝ :=
  populationLoss p h - error (h z.1) z.2

private theorem centeredLoss_mgf (p : Law (X × Y)) (h : X → Y) (θ : ℝ) (hθ : |θ| ≤ 1) :
    p.expect (fun z => Real.exp (θ * centeredLoss p h z - θ ^ 2)) ≤ 1 := by
  have hpop₀ : 0 ≤ populationLoss p h := p.expect_nonneg _ fun z => error_nonneg _ _
  have hpop₁ : populationLoss p h ≤ 1 := p.expect_le_one _ fun z => error_le_one _ _
  have hc (z : X × Y) : |centeredLoss p h z| ≤ 1 := by
    unfold centeredLoss
    have h₀ := error_nonneg (h z.1) z.2
    have h₁ := error_le_one (h z.1) z.2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hmean : p.expect (centeredLoss p h) = 0 := by
    unfold centeredLoss
    rw [Law.expect_sub, Law.expect_const]
    exact sub_self _
  have hvar : p.expect (fun z => centeredLoss p h z ^ 2) ≤ 1 := by
    apply p.expect_le_one
    intro z
    have h := pow_le_pow_left₀ (abs_nonneg (centeredLoss p h z)) (hc z) 2
    simpa only [sq_abs, one_pow] using h
  have hf : ∀ z, |θ * centeredLoss p h z| ≤ 1 := by
    intro z
    rw [abs_mul]
    exact (mul_le_mul hθ (hc z) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have he := Law.exp_expect_step_le p (centeredLoss p h) 1 θ hmean hvar hf
  rw [mul_one] at he
  have hEq : p.expect (fun z => Real.exp (θ * centeredLoss p h z - θ ^ 2)) =
      (Real.exp (θ ^ 2))⁻¹ * p.expect (fun z => Real.exp (θ * centeredLoss p h z)) := by
    rw [← Law.expect_mul_left]
    apply congrArg p.expect
    funext z
    rw [Real.exp_sub, div_eq_mul_inv, mul_comm]
  rw [hEq, ← inv_mul_cancel₀ (Real.exp_pos (θ ^ 2)).ne']
  exact mul_le_mul_of_nonneg_left he (by positivity)

private theorem iid_centeredLoss_mgf (p : Law (X × Y)) (h : X → Y) (m : ℕ) (θ : ℝ) (hθ : |θ| ≤ 1) :
    (Law.pi (fun _ : Fin m => p)).expect (fun s =>
      Real.exp (θ * (∑ i, centeredLoss p h (s i)) - θ ^ 2 * (m : ℝ))) ≤ 1 := by
  have hf (s : LabeledSample X Y m) : Real.exp (θ * (∑ i, centeredLoss p h (s i)) - θ ^ 2 * (m : ℝ)) =
      ∏ i, Real.exp (θ * centeredLoss p h (s i) - θ ^ 2) := by
    rw [← Real.exp_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [nsmul_eq_mul, mul_comm]
  simp_rw [hf]
  rw [Law.expect_pi (fun _ : Fin m => p) (fun _ z => Real.exp (θ * centeredLoss p h z - θ ^ 2))]
  calc
    _ ≤ ∏ _i : Fin m, (1 : ℝ) := Finset.prod_le_prod (fun _ _ => p.expect_nonneg _ fun _ => (Real.exp_pos _).le)
      (fun _ _ => centeredLoss_mgf p h θ hθ)
    _ = _ := Finset.prod_const_one

private theorem exists_finiteERM {H : Set (X → Y)} (hH : H.Nonempty) (m : ℕ) :
    ∃ A : LabeledSample X Y m → H, ∀ s (h : H), empiricalLoss s (A s).val ≤ empiricalLoss s h.val := by
  letI : Nonempty H := ⟨⟨hH.some, hH.some_mem⟩⟩
  have hmin (s : LabeledSample X Y m) : ∃ a : H, ∀ h : H, empiricalLoss s a.val ≤ empiricalLoss s h.val := by
    obtain ⟨a, _, ha⟩ := Finset.exists_min_image (Finset.univ : Finset H)
      (fun h => empiricalLoss s h.val) Finset.univ_nonempty
    exact ⟨a, fun h => ha h (Finset.mem_univ h)⟩
  choose A hA using hmin
  exact ⟨A, hA⟩

private theorem finiteERM_excess_le {H : Set (X → Y)} (hH : H.Nonempty) {n : ℕ}
    (A : LabeledSample X Y (n + 1) → H) (hA : ∀ s (h : H), empiricalLoss s (A s).val ≤ empiricalLoss s h.val)
    (p : Law (X × Y)) {θ : ℝ} (hθ : 0 < θ) (hθmax : θ ≤ 1) :
    agnosticExcess H p (fun s => (A s).val) ≤ Real.log (Fintype.card H : ℝ) / (θ * ((n : ℝ) + 1)) + θ := by
  letI : Nonempty H := ⟨⟨hH.some, hH.some_mem⟩⟩
  let Q := Law.pi (fun _ : Fin (n + 1) => p)
  let m := (n : ℝ) + 1
  let S (h : H) (s : LabeledSample X Y (n + 1)) : ℝ := ∑ i, centeredLoss p h.val (s i)
  have hm : 0 < m := by dsimp [m]; positivity
  have hs := Law.expected_adaptive_score_le Q A S (fun _ _ => m) hθ (fun h => by
    simpa only [Nat.cast_add, Nat.cast_one] using iid_centeredLoss_mgf p h.val (n + 1) θ (by simpa [abs_of_pos hθ]))
  rw [Law.expect_const] at hs
  have hscore (s : LabeledSample X Y (n + 1)) :
      S (A s) s = m * (populationLoss p (A s).val - empiricalLoss s (A s).val) := by
    simp only [S, centeredLoss, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_add, Nat.cast_one, nsmul_eq_mul, empiricalLoss, m]
    rw [mul_sub]
    congr 1
    symm
    rw [mul_comm, div_mul_cancel₀ _ hm.ne']
  have hE (h : X → Y) : Q.expect (fun s => empiricalLoss s h) = populationLoss p h := by
    let F (s : LabeledSample X Y (n + 1)) : ℝ := ∑ i, error (h (s i).1) (s i).2
    have hF : Q.expect F = m * populationLoss p h := by
      have hi (i : Fin (n + 1)) : Q.expect (fun s => error (h (s i).1) (s i).2) = populationLoss p h :=
        Law.expect_iid_coord p i (fun z => error (h z.1) z.2)
      unfold F
      rw [Law.expect_sum]
      simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one, m]
    have heq (s : LabeledSample X Y (n + 1)) : empiricalLoss s h = m⁻¹ * F s := by
      unfold empiricalLoss m F
      push_cast
      exact div_eq_inv_mul _ _
    simp_rw [heq]
    rw [Law.expect_mul_left, hF, ← mul_assoc, inv_mul_cancel₀ hm.ne', one_mul]
  let B := Real.log (Fintype.card H : ℝ) / (θ * m) + θ
  have hcomp (h : X → Y) (hh : h ∈ H) : expectedLoss p (fun s => (A s).val) - B ≤ populationLoss p h := by
    have hpt (s : LabeledSample X Y (n + 1)) :
        m * (populationLoss p (A s).val - empiricalLoss s h) ≤ S (A s) s := by
      rw [hscore]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hA s ⟨h, hh⟩) _) hm.le
    have ht := (Q.expect_mono hpt).trans hs
    rw [Law.expect_mul_left, Law.expect_sub, hE h] at ht
    change m * (expectedLoss p (fun s => (A s).val) - populationLoss p h) ≤ _ at ht
    have hB : m * B = Real.log (Fintype.card H : ℝ) / θ + θ * m := by
      dsimp [B]
      field_simp
    rw [← hB] at ht
    have h := le_of_mul_le_mul_left ht hm
    linarith
  unfold agnosticExcess
  change expectedLoss p (fun s => (A s).val) - sInf (populationLoss p '' H) ≤ B
  obtain ⟨h, hh⟩ := hH
  have hInf : expectedLoss p (fun s => (A s).val) - B ≤ sInf (populationLoss p '' H) := by
    have hn : (populationLoss p '' H).Nonempty := ⟨populationLoss p h, h, hh, rfl⟩
    apply le_csInf hn
    rintro _ ⟨g, hg, rfl⟩
    exact hcomp g hg
  linarith

/-- A deterministic empirical minimizer has a sample-length upper bound depending only
on the logarithm of the number of distinct concepts. -/
theorem exists_finiteClass_agnosticUpper {H : Set (X → Y)} (hH : H.Nonempty) (n : ℕ) :
    ∃ A : Learner X Y (n + 1), ∀ p : Law (X × Y), agnosticExcess H p A ≤
      min 1 (2 * Real.sqrt ((1 + Real.log (Fintype.card H : ℝ)) / ((n : ℝ) + 1))) := by
  obtain ⟨A, hA⟩ := exists_finiteERM hH (n + 1)
  refine ⟨fun s => (A s).val, fun p => ?_⟩
  have hp₀ (h : X → Y) : 0 ≤ populationLoss p h := p.expect_nonneg _ (fun _ => error_nonneg _ _)
  have hp₁ (h : X → Y) : populationLoss p h ≤ 1 := p.expect_le_one _ (fun _ => error_le_one _ _)
  have hh' := hH
  obtain ⟨h, hh⟩ := hh'
  have hInf : 0 ≤ sInf (populationLoss p '' H) := le_csInf ⟨_, ⟨h, hh, rfl⟩⟩ (by rintro _ ⟨g, _, rfl⟩; exact hp₀ g)
  have hOne : agnosticExcess H p (fun s => (A s).val) ≤ 1 := by
    unfold agnosticExcess expectedLoss
    have hp := (Law.pi (fun _ : Fin (n + 1) => p)).expect_le_one _ (fun s => hp₁ (A s).val)
    linarith
  apply le_min hOne
  let L := 1 + Real.log (Fintype.card H : ℝ)
  let m := (n : ℝ) + 1
  letI : Nonempty H := ⟨⟨h, hh⟩⟩
  have hcard : (1 : ℝ) ≤ Fintype.card H := by exact_mod_cast Fintype.card_pos
  have hL : 0 < L := by dsimp [L]; linarith [Real.log_nonneg hcard]
  have hm : 0 < m := by dsimp [m]; positivity
  let θ := Real.sqrt (L / m)
  have hθ : 0 < θ := Real.sqrt_pos.mpr (div_pos hL hm)
  by_cases hθmax : θ ≤ 1
  · have he := finiteERM_excess_le hH A hA p hθ hθmax
    have hD : 0 < θ * m := mul_pos hθ hm
    have hB : Real.log (Fintype.card H : ℝ) / (θ * m) ≤ θ := by
      apply (div_le_iff₀ hD).mpr
      have hsq : θ ^ 2 = L / m := Real.sq_sqrt (div_nonneg hL.le hm.le)
      have h := (eq_div_iff hm.ne').mp hsq
      dsimp [L] at h
      nlinarith
    change _ ≤ 2 * θ
    exact he.trans (by change Real.log _ / (θ * m) + θ ≤ 2 * θ; linarith)
  · change _ ≤ 2 * θ
    exact hOne.trans (by linarith [lt_of_not_ge hθmax])

/-- Finite-class upper bound for the distribution-free agnostic curve. -/
theorem agnosticRisk_le_finiteClass {H : Set (X → Y)} [Nonempty X] (hH : H.Nonempty) (n : ℕ) :
    agnosticRisk H (n + 1) ≤ min 1 (2 * Real.sqrt ((1 + Real.log (Fintype.card H : ℝ)) / ((n : ℝ) + 1))) := by
  obtain ⟨A, hA⟩ := exists_finiteClass_agnosticUpper hH n
  obtain ⟨h, hh⟩ := hH
  unfold agnosticRisk
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro v ⟨B, hB⟩
    let px := Law.point (Classical.choice ‹Nonempty X›)
    have he := hB (graphLaw px h)
    rw [agnosticExcess, populationLoss_inf_graphLaw hh px, sub_zero] at he
    apply (Law.expect_nonneg _ _ (fun s => (graphLaw px h).expect_nonneg _ (fun _ => error_nonneg _ _))).trans he
  · exact ⟨A, hA⟩

/-- Theorem 3.2's finite-iid upper envelope holds for classes whose logarithmic size is
bounded by a fixed multiple of the Natarajan term. -/
theorem agnosticRisk_le_envelope_of_log_card {H : Set (X → Y)} [Nonempty X] (hH : H.Nonempty)
    (n d v : ℕ) {C : ℝ} (hC : 1 ≤ C)
    (hsize : 1 + Real.log (Fintype.card H : ℝ) ≤ C ^ 2 * (v : ℝ)) :
    agnosticRisk H (n + 1) ≤ 2 * C * agnosticEnvelope ((n : ℝ) + 1) (d : ℝ) (v : ℝ) := by
  let m := (n : ℝ) + 1
  let L := 1 + Real.log (Fintype.card H : ℝ)
  let S := (d : ℝ) / m + Real.sqrt ((v : ℝ) / m)
  have hm : 0 < m := by dsimp [m]; positivity
  have hC₀ : 0 ≤ C := by linarith
  have hS : Real.sqrt (L / m) ≤ C * Real.sqrt ((v : ℝ) / m) := by
    calc
      _ ≤ Real.sqrt ((C ^ 2 * (v : ℝ)) / m) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hsize hm.le)
      _ = _ := by rw [mul_div_assoc, Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC₀]
  have he := agnosticRisk_le_finiteClass hH n
  change _ ≤ 2 * C * min 1 S
  by_cases hsmall : S ≤ 1
  · rw [min_eq_right hsmall]
    apply he.trans ((min_le_right _ _).trans ?_)
    change 2 * Real.sqrt (L / m) ≤ 2 * C * S
    have hd : 0 ≤ (d : ℝ) / m := by positivity
    have hprod := mul_nonneg hC₀ hd
    dsimp [S]
    nlinarith
  · rw [min_eq_left (le_of_not_ge hsmall), mul_one]
    exact he.trans ((min_le_left _ _).trans (by linarith))

end LeanPapers.DirectSums.Risk
