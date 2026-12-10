import LeanPapers.DirectSums.Risk.DyadicAdaptiveBound
import LeanPapers.DirectSums.Risk.PoolPathStatistics

/-! The square-root regret bound for the concrete finite menu game. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

private theorem centeredIncrement_sub {Y : Type*} [Fintype Y] (q : Law (Option Y))
    (f g : Y → ℝ) (a : Option Y) :
    centeredIncrement q (fun y => f y - g y) a = centeredIncrement q f a - centeredIncrement q g a := by
  unfold centeredIncrement
  have h (b : Option Y) : b.elim 0 (fun y => f y - g y) = b.elim 0 f - b.elim 0 g := by cases b <;> simp
  simp only [h, Law.expect_sub]
  ring

private theorem sqrt_moment_product {m M q : ℝ} (hm : 0 ≤ m) (hM : 0 ≤ M) :
    Real.sqrt m * Real.sqrt (2*(m+m*M)*q) ≤ 2*m*Real.sqrt (1+M)*Real.sqrt q := by
  have he : 2*(m+m*M)*q = (2*m)*(1+M)*q := by ring
  rw [he, Real.sqrt_mul (show 0 ≤ 2*m*(1+M) by positivity), Real.sqrt_mul (show 0 ≤ 2*m by positivity),
    Real.sqrt_mul (show 0 ≤ (2 : ℝ) by norm_num)]
  have h₂ : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hh := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ m*Real.sqrt (1+M)*Real.sqrt q by positivity)
  calc
    _ = Real.sqrt 2 * (Real.sqrt m * Real.sqrt m) * Real.sqrt (1+M) * Real.sqrt q := by ring
    _ ≤ _ := by rw [Real.mul_self_sqrt hm]; nlinarith only [hh]

private def erasedComparatorTrace {X Y : Type*} [Fintype Y] {m : ℕ} (w : X → Law Y) (γ : ℝ)
    (xs : Fin m → X) (h : X → Y) (i : Fin m) : Option Y :=
  let y := h (xs i)
  if 0 < (w (xs i)).mass y ∧ γ*(w (xs i)).mass y ^ (-(1/8 : ℝ)) < 1 then some y else none

private def traceHit {Y : Type*} (trace label : Option Y) : Option Y :=
  if trace = label then trace else none

private theorem traceHit_defined {Y : Type*} {t l : Option Y} {y : Y} (h : traceHit t l = some y) :
    t = some y ∧ l = some y := by
  by_cases he : t = l
  · have ht : t = some y := by simpa [traceHit, he] using h
    exact ⟨ht, he.symm.trans ht⟩
  · simp [traceHit, he] at h

private theorem erasedComparatorTrace_compatible {X Y : Type*} [Fintype Y] {m : ℕ}
    (w : X → Law Y) (γ : ℝ) (xs : Fin m → X) (h : X → Y) (i : Fin m) (y : Y)
    (he : erasedComparatorTrace w γ xs h i = some y) : h (xs i) = y := by
  change (if 0 < (w (xs i)).mass (h (xs i)) ∧ γ*(w (xs i)).mass (h (xs i)) ^ (-(1/8 : ℝ)) < 1 then
    some (h (xs i)) else none) = some y at he
  split at he <;> simp_all

private theorem penalizedHit_eq_erased {X Y : Type*} [Fintype Y] {m : ℕ} (w : X → Law Y) (γ : ℝ)
    (xs : Fin m → X) (h : X → Y) (i : Fin m) (label : Option Y) :
    label.elim 0 (fun y => penalizedHit w γ h (xs i,y)) =
      (traceHit (erasedComparatorTrace w γ xs h i) label).elim 0 (fun _ => 1) -
        γ*(traceHit (erasedComparatorTrace w γ xs h i) label).elim 0 (fun y => (w (xs i)).mass y ^ (-(1/8 : ℝ))) := by
  cases label with
  | none =>
    cases erasedComparatorTrace w γ xs h i <;> simp [traceHit]
  | some a =>
    by_cases hy : h (xs i) = a
    · by_cases hp : 0 < (w (xs i)).mass a
      · by_cases hw : γ*(w (xs i)).mass a ^ (-(1/8 : ℝ)) < 1
        · have ht : erasedComparatorTrace w γ xs h i = some a := by
            change (if 0 < (w (xs i)).mass (h (xs i)) ∧ γ*(w (xs i)).mass (h (xs i)) ^ (-(1/8 : ℝ)) < 1 then
              some (h (xs i)) else none) = some a
            rw [hy, if_pos ⟨hp,hw⟩]
          have hs : 0 ≤ 1-γ*(w (xs i)).mass a ^ (-(1/8 : ℝ)) := by linarith
          have htest : h (xs i) = a ∧ 0 < (w (xs i)).mass a := ⟨hy,hp⟩
          have hh : traceHit (erasedComparatorTrace w γ xs h i) (some a) = some a := by simp [ht, traceHit]
          simp only [hh, Option.elim_some, penalizedHit, if_pos htest, max_eq_right hs]
        · have ht : erasedComparatorTrace w γ xs h i = none := by
            change (if 0 < (w (xs i)).mass (h (xs i)) ∧ γ*(w (xs i)).mass (h (xs i)) ^ (-(1/8 : ℝ)) < 1 then
              some (h (xs i)) else none) = none
            rw [hy, if_neg (fun hz => hw hz.2)]
          have hs : 1-γ*(w (xs i)).mass a ^ (-(1/8 : ℝ)) ≤ 0 := by linarith [le_of_not_gt hw]
          have htest : h (xs i) = a ∧ 0 < (w (xs i)).mass a := ⟨hy,hp⟩
          have hh : traceHit (erasedComparatorTrace w γ xs h i) (some a) = none := by simp [ht, traceHit]
          simp only [hh, Option.elim_none, Option.elim_some, mul_zero, sub_zero, penalizedHit,
            if_pos htest, max_eq_left hs]
      · simp [traceHit, erasedComparatorTrace, penalizedHit, hy, hp]
    · have ht : erasedComparatorTrace w γ xs h i ≠ some a := fun he => hy (erasedComparatorTrace_compatible w γ xs h i a he)
      simp [traceHit, penalizedHit, hy, ht]

def poolGameRegretConstant : ℝ :=
  dyadicAdaptiveConstant 3397386240 16 2 + (dyadicAdaptiveConstant 3397386240 16 2)^2/4

/-- The no-logarithm value bound for the actual finite menu-restricted prediction game. -/
theorem poolComparatorGame_value_le_sqrt {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    {H : Set (X → Y)} {v m : ℕ} (hH : H.Nonempty) (hN : natarajanAtMost H v) (hv : 0 < v) (hvm : v < m)
    (w : X → Law Y) (default : Y) (hdefault : ∀ x, 0 < (w x).mass default) (xs : Fin m → X) :
    (poolGame w default hdefault xs (poolComparatorValue w (Real.sqrt ((v : ℝ)/m)) H xs)).value ≤
      Real.sqrt ((v : ℝ)*m)*poolGameRegretConstant := by
  let γ := Real.sqrt ((v : ℝ)/m)
  let V := poolComparatorValue w γ H xs
  let g := poolGame w default hdefault xs V
  have hm : 0 < m := hv.trans hvm
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hv' : 0 < (v : ℝ) := by exact_mod_cast hv
  obtain ⟨q,hqs,hq⟩ := g.exists_simple_adversary
  let p := g.pathLaw q
  let labels := poolGameLabels w default hdefault xs V
  let prior := poolGamePriors w default hdefault xs V q
  let uniform (i : Fin m) := poolUniform w default hdefault (xs i)
  let b a i := maxLabelMass (prior a i)
  have hb (a : g.Path) (i : Fin m) : 0 ≤ b a i :=
    ((prior a i).mass_nonneg _).trans (mass_le_maxLabelMass (prior a i) default)
  have hopt (a : g.Path) : ∃ h ∈ H, V (labels a) = ∑ i, (labels a i).elim 0 (fun y => penalizedHit w γ h (xs i,y)) := by
    let f (h : X → Y) := ∑ i, (labels a i).elim 0 (fun y => penalizedHit w γ h (xs i,y))
    have hs := (hH.image f).csSup_mem (Set.toFinite (f '' H))
    obtain ⟨h,hh,he⟩ := hs
    exact ⟨h,hh,he.symm⟩
  choose h hlaw hscore using hopt
  let trace (a : g.Path) := erasedComparatorTrace w γ xs (h a)
  let hit (a : g.Path) (i : Fin m) := traceHit (trace a i) (labels a i)
  have ht (a : g.Path) : ∃ f ∈ H, ∀ i y, trace a i = some y → f (xs i) = y :=
    ⟨h a, hlaw a, fun i y => erasedComparatorTrace_compatible w γ xs (h a) i y⟩
  have hhit (a : g.Path) (i : Fin m) (y : Y) (he : hit a i = some y) :
      trace a i = some y ∧ 0 < (w (xs i)).mass y :=
    ⟨(traceHit_defined he).1, poolGame_label_supported w default hdefault xs V a i y (traceHit_defined he).2⟩
  let weight (a : g.Path) := ∑ i, (hit a i).elim 0 (fun y => (w (xs i)).mass y ^ (-(1/8 : ℝ)))
  let M := p.expect weight / (m : ℝ)
  have hW : 0 ≤ p.expect weight := p.expect_nonneg _ (fun a => Finset.sum_nonneg (fun i _ => by
    cases hit a i with
    | none => exact le_rfl
    | some y => exact Real.rpow_nonneg ((w (xs i)).mass_nonneg y) _))
  have hM : 0 ≤ M := div_nonneg hW hm'.le
  have hweight : p.expect weight = (m : ℝ)*M := by unfold M; field_simp
  have hγ : γ*(m : ℝ) = Real.sqrt ((v : ℝ)*m) := by
    calc
      _ = γ*Real.sqrt ((m : ℝ)^2) := by rw [Real.sqrt_sq hm'.le]
      _ = _ := by unfold γ; rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
  obtain ⟨C, rep, hcov⟩ := exists_lowWeightTrace_stopped_estimates hv hN hm xs (fun i => w (xs i)) default p trace hit ht hhit b hb uniform
  obtain ⟨J,hlo,hhi⟩ := exists_dyadic_cutoff hv' (show (v : ℝ)<m by exact_mod_cast hvm)
  let s := stoppedTraceState p rep hit b hb uniform
  let f (j : ℕ) (u : TraceCoverPrefix C j) (i : Fin m) (y : Y) := (s j u i).predict.mass y
  let pre := tracePrefixSelect rep
  let f₀ := f 0 (fun i => i.elim0)
  let d (j : ℕ) (u : TraceCoverPrefix C (j+1)) (i : Fin m) (y : Y) := f (j+1) u i y - f j (tracePrefixDrop j u) i y
  let start := poolGameIncrement w default hdefault xs V f₀
  let Δ (j : Fin J) (u : TraceCoverPrefix C (j.val+1)) := poolGameIncrement w default hdefault xs V (d j.val u)
  let R (a : g.Path) := ∑ i, centeredHitResidual (prior a i) (labels a i) (hit a i) (s J (pre J a) i).predict
  let residual (a : g.Path) := R a - γ*weight a
  have hpath : Nonempty g.Path := by
    have hp : 0 < p.eventMass (fun _ => True) := by simp [Law.eventMass]
    obtain ⟨a,_,_⟩ := (p.eventMass_pos_iff _).mp hp
    exact ⟨a⟩
  letI (j : Fin J) : Nonempty (TraceCoverPrefix C (j.val+1)) := ⟨pre (j.val+1) (Classical.choice hpath)⟩
  refine g.value_le_dyadic_layers q hq start Δ ?_ (fun j => pre (j.val+1))
    (E := 3397386240) (V := 16) (R := 2) (v := v) (m := m) (M := M)
    (by norm_num) (by norm_num) (by norm_num) hv' hm' hM hlo hhi ?_ ?_ residual ?_ ?_
  · intro j u
    apply poolGame_increment_bounded
    intro i y
    apply abs_le.mpr
    change -(1 : ℝ) ≤ f (j.val+1) u i y - f j.val (tracePrefixDrop j.val u) i y ∧
      f (j.val+1) u i y - f j.val (tracePrefixDrop j.val u) i y ≤ 1
    have hp₁ := (s (j.val+1) u i).predict.mass_nonneg y
    have hp₂ := (s j.val (tracePrefixDrop j.val u) i).predict.mass_nonneg y
    have hu₁ := (s (j.val+1) u i).predict.mass_le_one y
    have hu₂ := (s j.val (tracePrefixDrop j.val u) i).predict.mass_le_one y
    unfold f
    exact ⟨by linarith, by linarith⟩
  · intro j
    have hc := (hcov (j.val+1)).1
    have harg : ((j.val+1 : ℕ) : ℝ)+1 = (j.val : ℝ)+2 := by push_cast; ring
    rw [harg] at hc
    exact Real.log_le_iff_le_exp (by positivity) |>.mpr hc
  · intro j
    have hvar := (hcov j.val).2.2
    change p.expect (fun a => ∑ i, b a i * (∑ y, (d j.val (pre (j.val+1) a) i y)^2)) ≤
      8*Real.sqrt (m : ℝ)*Real.sqrt (2*((m : ℝ)+p.expect weight)*(1/2 : ℝ)^j.val) at hvar
    rw [hweight] at hvar
    have hpoint (a : g.Path) := poolGame_incrementVariance_le w default hdefault xs V q a (d j.val (pre (j.val+1) a))
    apply (p.expect_mono hpoint).trans (hvar.trans ?_)
    have hs := sqrt_moment_product (q := (1/2 : ℝ)^j.val) hm'.le hM
    nlinarith only [hs]
  · have hR := expected_centered_stoppedTrace_residual_le p rep prior labels hit
      (fun a i y he => (traceHit_defined he).2)
      (fun a i ha => poolGame_prior_label_pos w default hdefault xs V q a ha i) uniform
      (fun a i ha => poolGame_uniform_centered_zero w default hdefault xs V q hqs a ha i) J
    have hconf := (hcov J).2.1
    change ((p.map (pre J)).expect (fun u => ∑ i, conditionalHitConflict (tracePrefixLaw p rep J u) (fun a => hit a i))) ≤
      2*((m : ℝ)+p.expect weight)*(1/2 : ℝ)^J at hconf
    rw [hweight] at hconf
    have hs := (p.map (pre J)).expect_sum_sqrt_le
      (fun u i => conditionalHitConflict (tracePrefixLaw p rep J u) (fun a => hit a i))
      (fun u i => conditionalHitConflict_nonneg _ (fun a => hit a i))
    simp only [Fintype.card_fin] at hs
    have hR' : p.expect R ≤ 2*(m : ℝ)*Real.sqrt ((1+M)*(1/2 : ℝ)^J) := by
      apply hR.trans (hs.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hconf) (Real.sqrt_nonneg _)).trans ?_))
      rw [Real.sqrt_mul (show 0 ≤ 1+M by positivity)]
      simpa only [mul_assoc] using sqrt_moment_product (q := (1/2 : ℝ)^J) hm'.le hM
    change p.expect (fun a => R a - γ*weight a) ≤ _
    rw [Law.expect_sub, Law.expect_mul_left, hweight, ← mul_assoc, hγ]
    exact sub_le_sub_right hR' _
  · intro a
    let score (j : ℕ) := g.incrementScore q (poolGameIncrement w default hdefault xs V (f j (pre j a))) a
    have hstart : g.incrementScore q start a = score 0 := by
      have he : pre 0 a = fun i => i.elim0 := funext (fun i => i.elim0)
      unfold start f₀ score
      rw [he]
    have hinc (j : Fin J) : g.incrementScore q (Δ j (pre (j.val+1) a)) a = score (j.val+1) - score j.val := by
      unfold score Δ
      rw [poolGame_incrementScore_eq, poolGame_incrementScore_eq, poolGame_incrementScore_eq, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => centeredIncrement_sub (prior a i) _ _ (labels a i))
    have htel : score J = g.incrementScore q start a + ∑ j : Fin J, g.incrementScore q (Δ j (pre (j.val+1) a)) a := by
      rw [hstart]
      simp only [hinc]
      rw [Fin.sum_univ_eq_sum_range (fun j => score (j+1) - score j), Finset.sum_range_sub]
      ring
    have hterm : g.terminalScore a = (∑ i, (hit a i).elim 0 (fun _ => 1)) - γ*weight a := by
      rw [poolGame_terminalScore_eq, hscore]
      simp_rw [penalizedHit_eq_erased w γ xs (h a)]
      change (∑ i, ((hit a i).elim 0 (fun _ => 1) - γ*(hit a i).elim 0 (fun y => (w (xs i)).mass y ^ (-(1/8 : ℝ))))) = _
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [add_assoc, ← htel, hterm, poolGame_pathBaseline_eq]
    unfold residual R score
    rw [poolGame_incrementScore_eq]
    change (∑ i, (hit a i).elim 0 (fun _ => 1))-γ*weight a - (∑ i,b a i) ≤
      (∑ i, centeredHitResidual (prior a i) (labels a i) (hit a i) (s J (pre J a) i).predict) - γ*weight a +
        ∑ i, centeredIncrement (prior a i) (f J (pre J a) i) (labels a i)
    have hpoint (i : Fin m) : centeredHitResidual (prior a i) (labels a i) (hit a i) (s J (pre J a) i).predict =
        (hit a i).elim 0 (fun _ => 1) - b a i - centeredIncrement (prior a i) (f J (pre J a) i) (labels a i) := rfl
    simp only [hpoint, Finset.sum_sub_distrib]
    linarith

end LeanPapers.DirectSums.Risk
