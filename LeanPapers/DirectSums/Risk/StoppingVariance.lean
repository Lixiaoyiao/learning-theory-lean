import LeanPapers.DirectSums.Risk.CoverConflicts
import LeanPapers.DirectSums.Risk.Stopping

/-! Normalized hit updates and their finite conditional variance bounds. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

variable {Y : Type*} [Fintype Y]

/-- Total probability of the real-label hits. -/
def hitTotal (q : Law (Option Y)) : ℝ := ∑ y, q.mass (some y)

/-- Sum over the cross-layer pairs that have different hit labels. -/
def crossHitConflict (p q : Law (Option Y)) : ℝ :=
  hitTotal p * hitTotal q - ∑ y, p.mass (some y) * q.mass (some y)

/-- Predict proportionally to the hit masses when their total is positive. -/
def normalizedHit (p : Law (Option Y)) (h : 0 < hitTotal p) : Law Y where
  mass y := p.mass (some y) / hitTotal p
  mass_nonneg y := div_nonneg (p.mass_nonneg _) h.le
  sum_mass := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ h.ne'

theorem crossHitConflict_nonneg (p q : Law (Option Y)) : 0 ≤ crossHitConflict p q := by
  unfold crossHitConflict
  apply sub_nonneg.mpr
  rw [hitTotal, Finset.sum_mul]
  refine Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left ?_ (p.mass_nonneg (some y)))
  exact Finset.single_le_sum (f := fun z => q.mass (some z)) (fun z _ => q.mass_nonneg _) (Finset.mem_univ y)

theorem normalizedHit_inner (p q : Law (Option Y)) (hp : 0 < hitTotal p) (hq : 0 < hitTotal q) :
    (∑ y, (normalizedHit p hp).mass y * (normalizedHit q hq).mass y) =
      (∑ y, p.mass (some y) * q.mass (some y)) / (hitTotal p * hitTotal q) := by
  simp only [div_eq_mul_inv, Finset.sum_mul, normalizedHit]
  apply Finset.sum_congr rfl
  intro y _
  rw [mul_inv]
  ring

/-- The unfrozen normalized update has the paper's `8 * crossConflict / oldHit` bound. -/
theorem normalizedHit_update_variance (p q : Law (Option Y)) (hp : 0 < hitTotal p) (hq : 0 < hitTotal q)
    (b : ℝ) (hb : b ≤ 4 * hitTotal q) :
    b * (∑ y, ((normalizedHit q hq).mass y - (normalizedHit p hp).mass y) ^ 2) ≤
      8 * crossHitConflict p q / hitTotal p := by
  let D := ∑ y, ((normalizedHit q hq).mass y - (normalizedHit p hp).mass y) ^ 2
  have hD : 0 ≤ D := Finset.sum_nonneg (fun y _ => sq_nonneg _)
  have he := simplex_sq_distance_le (normalizedHit q hq) (normalizedHit p hp)
  rw [show (∑ y, (normalizedHit q hq).mass y * (normalizedHit p hp).mass y) =
      ∑ y, (normalizedHit p hp).mass y * (normalizedHit q hq).mass y from
        Finset.sum_congr rfl (fun _ _ => mul_comm _ _), normalizedHit_inner] at he
  calc
    _ ≤ (4 * hitTotal q) * D := mul_le_mul_of_nonneg_right hb hD
    _ ≤ (4 * hitTotal q) * (2 * (1 - (∑ y, p.mass (some y) * q.mass (some y)) /
        (hitTotal p * hitTotal q))) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by
      unfold crossHitConflict
      field_simp
      ring

variable {P : Type*} [Fintype P]

/-- Averaging the next-layer hit law restores the current posterior hit law. -/
theorem hitTotal_mix (r : Law P) (f : P → Law (Option Y)) :
    hitTotal (r.mix f) = r.expect (fun a => hitTotal (f a)) := by
  unfold hitTotal
  rw [Law.expect_sum]
  rfl

/-- The mean normalized cross conflict equals the residual of the current normalized hit
law. This is the finite conditional expectation identity in Appendix B, Step 4. -/
theorem expect_crossHitConflict_div (r : Law P) (f : P → Law (Option Y))
    (p : Law (Option Y)) (hp : r.mix f = p) :
    r.expect (fun a => crossHitConflict p (f a) / hitTotal p) =
      (hitTotal p ^ 2 - ∑ y, p.mass (some y) ^ 2) / hitTotal p := by
  have hhit : r.expect (fun a => hitTotal (f a)) = hitTotal p := (hitTotal_mix r f).symm.trans (congrArg hitTotal hp)
  have hmass (y : Y) : r.expect (fun a => (f a).mass (some y)) = p.mass (some y) :=
    congrArg (fun q : Law (Option Y) => q.mass (some y)) hp
  unfold crossHitConflict
  simp_rw [div_eq_inv_mul]
  rw [Law.expect_mul_left, Law.expect_sub, Law.expect_mul_left, hhit, Law.expect_sum]
  simp only [Law.expect_mul_left, hmass, pow_two]

/-- The averaged cross-layer conflict at a live coordinate is bounded by the square root
of the current conflict, including the zero-hit degenerate case. -/
theorem expect_crossHitConflict_div_le_sqrt (r : Law P) (f : P → Law (Option Y))
    (p : Law (Option Y)) (hp : r.mix f = p) :
    r.expect (fun a => crossHitConflict p (f a) / hitTotal p) ≤ Real.sqrt (crossHitConflict p p) := by
  rw [expect_crossHitConflict_div r f p hp]
  have hnonneg : 0 ≤ hitTotal p := Finset.sum_nonneg (fun y _ => p.mass_nonneg (some y))
  rcases hnonneg.eq_or_lt with hz | hv
  · simp [← hz, Real.sqrt_nonneg]
  · have hsq : 0 ≤ ∑ y, p.mass (some y) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have heq : crossHitConflict p p = hitTotal p ^ 2 - ∑ y, p.mass (some y) ^ 2 := by
      simp only [crossHitConflict, pow_two]
    have hc := crossHitConflict_nonneg p p
    rw [heq] at hc
    have hle : (∑ y, p.mass (some y) ^ 2) ≤ hitTotal p ^ 2 := sub_nonneg.mp hc
    rw [heq, sub_div, pow_two, mul_div_cancel_right₀ _ hv.ne']
    simpa only [pow_two] using hit_residual_le_sqrt_conflict hv hsq hle

private theorem Law.map_mix {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (p : Law A) (q : A → Law B) (f : B → C) : (p.mix q).map f = p.mix (fun a => (q a).map f) := by
  classical
  ext c
  have hm (Q : Law B) : (Q.map f).mass c = Q.expect (fun a => if f a = c then 1 else 0) :=
    (Law.eventMass_eq_sum Q _).symm
  rw [hm, Law.expect_mix]
  change _ = p.expect (fun a => ((q a).map f).mass c)
  simp only [hm]

/-- Refining a posterior by one more representative has exactly the mean property used
in the stopped variance estimate. Here `q` is already conditioned on the old prefix. -/
theorem refined_hit_conflict_le_sqrt {Ω : Type*} [Fintype Ω] (q : Law Ω)
    (nextPrefix : Ω → P) (hit : Ω → Option Y) :
    (q.map nextPrefix).expect (fun u => crossHitConflict (q.map hit)
      ((q.condition (fun a => nextPrefix a = u)).map hit) / hitTotal (q.map hit)) ≤
      Real.sqrt (conditionalHitConflict q hit) := by
  have hmix : (q.map nextPrefix).mix (fun u => (q.condition (fun a => nextPrefix a = u)).map hit) = q.map hit := by
    rw [← Law.map_mix, Law.mix_condition_map]
  have h := expect_crossHitConflict_div_le_sqrt (q.map nextPrefix) _ (q.map hit) hmix
  simpa only [conditionalHitConflict, crossHitConflict, hitTotal, pow_two] using h

/-- The norm bound for the one mixing update when a coordinate freezes. -/
theorem frozenHit_update_variance (old uniform new : Law Y) {b v c : ℝ} (hb : 0 < b)
    (hv : v ≤ b / 4) (hc₀ : 0 ≤ c) (hcv : c ≤ v)
    (hupdate : ∀ y, new.mass y = (1 - 2 * c / b) * old.mass y + (2 * c / b) * uniform.mass y) :
    b * (∑ y, (new.mass y - old.mass y) ^ 2) ≤ 2 * c := by
  let δ := 2 * c / b
  have heq (y : Y) : (new.mass y - old.mass y) ^ 2 = δ ^ 2 * (uniform.mass y - old.mass y) ^ 2 := by
    rw [hupdate]
    dsimp [δ]
    ring
  have hsum : (∑ y, (uniform.mass y - old.mass y) ^ 2) ≤ 2 := by
    have h := simplex_sq_distance_le uniform old
    have hdot : 0 ≤ ∑ y, uniform.mass y * old.mass y :=
      Finset.sum_nonneg (fun y _ => mul_nonneg (uniform.mass_nonneg y) (old.mass_nonneg y))
    linarith
  have hB : 2 * b * δ ^ 2 ≤ 2 * c := (freeze_mixture_bounds hb hv hc₀ hcv).2.2.2
  simp only [heq, ← Finset.mul_sum]
  have hx := mul_le_mul_of_nonneg_left hsum (show 0 ≤ b * δ ^ 2 by positivity)
  nlinarith

variable {Ω I : Type*} [Fintype Ω] [Fintype I]

/-- Cauchy–Schwarz over a law and the finite coordinate index set. -/
theorem Law.expect_sum_sqrt_le (p : Law Ω) (C : Ω → I → ℝ) (hC : ∀ a i, 0 ≤ C a i) :
    p.expect (fun a => ∑ i, Real.sqrt (C a i)) ≤
      Real.sqrt (Fintype.card I : ℝ) * Real.sqrt (p.expect (fun a => ∑ i, C a i)) := by
  let f (z : Ω × I) := p.mass z.1
  let g (z : Ω × I) := p.mass z.1 * C z.1 z.2
  have hb := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset (Ω × I))
    (fun z => p.mass_nonneg z.1) (fun z => mul_nonneg (p.mass_nonneg z.1) (hC z.1 z.2))
  have hfg (z : Ω × I) : Real.sqrt (f z) * Real.sqrt (g z) = p.mass z.1 * Real.sqrt (C z.1 z.2) := by
    simp only [f, g, Real.sqrt_mul (p.mass_nonneg z.1), ← mul_assoc, Real.mul_self_sqrt (p.mass_nonneg z.1)]
  have hl : (∑ z : Ω × I, Real.sqrt (f z) * Real.sqrt (g z)) = p.expect (fun a => ∑ i, Real.sqrt (C a i)) := by
    rw [Fintype.sum_prod_type]
    simp only [hfg, Law.expect, Finset.mul_sum]
  have hf : (∑ z : Ω × I, f z) = (Fintype.card I : ℝ) := by
    rw [Fintype.sum_prod_type]
    simp only [f, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, p.sum_mass, mul_one]
  have hg : (∑ z : Ω × I, g z) = p.expect (fun a => ∑ i, C a i) := by
    rw [Fintype.sum_prod_type]
    simp only [g, Law.expect, Finset.mul_sum]
  change (∑ z : Ω × I, Real.sqrt (f z) * Real.sqrt (g z)) ≤ Real.sqrt (∑ z, f z) * Real.sqrt (∑ z, g z) at hb
  simpa only [hl, hf, hg] using hb

/-- The square-root conflict estimate used for the aggregate residual and variance of
the stopped process. The hypothesis states only the error guarantee of the shared cover. -/
theorem expected_cover_conflict_sqrt_le (p : Law Ω) (prefixOf : Ω → P) (hit : Ω → I → Option Y)
    (W : I → Y → ℝ) (hW : ∀ i y, 0 ≤ W i y) (D : ℝ) (hD : 0 < D)
    (represent : P → I → Y) (err : ℝ)
    (hcover : ∀ a, (∑ i, (hit a i).elim (0 : ℝ) (fun y => if W i y ≤ D ∧ y ≠ represent (prefixOf a) i then 1 else 0)) ≤ err) :
    (p.map prefixOf).expect (fun u => ∑ i, Real.sqrt (conditionalHitConflict
      (p.condition (fun a => prefixOf a = u)) (fun a => hit a i))) ≤
      Real.sqrt (Fintype.card I : ℝ) * Real.sqrt (2 * (err + (p.expect (fun a => ∑ i, (hit a i).elim 0 (W i))) / D)) := by
  apply (Law.expect_sum_sqrt_le _ _ (fun u i => conditionalHitConflict_nonneg _ (fun a => hit a i))).trans
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (expected_conditionalHitConflict_le p prefixOf hit W hW D hD represent err hcover)) (Real.sqrt_nonneg _)

end LeanPapers.DirectSums.Risk
