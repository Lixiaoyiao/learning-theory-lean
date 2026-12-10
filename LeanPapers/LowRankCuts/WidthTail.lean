import LeanPapers.LowRankCuts.WalshMajorant
import LeanPapers.LowRankCuts.ReadHolder
import LeanPapers.LowRankCuts.WidthCutRank

/-! Turning local positive moment bounds into a tail bound at a cut. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical

noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J]

def widthCutTail {Ω R : Type*} [CommSemiring R] (q d : J → Ω → R)
    (w : J → ℝ) (T : ℝ) (x : Ω) : R :=
  ∑ U ∈ Finset.univ.powerset.filter (fun U : Finset J => T < ∑ i ∈ U, w i),
    (∏ i ∈ U, d i x) * ∏ i ∈ Finset.univ \ U, q i x

private theorem positive_widthTail_le {Ω : Type*} (q d : J → Ω → ℝ)
    (x : Ω) (hq : ∀ i, 0 ≤ q i x) (hd : ∀ i, 0 ≤ d i x)
    (w : J → ℝ) (T : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    widthCutTail q d w T x ≤ Real.exp (-b*T) * ∏ i, (q i x + Real.exp (b*w i) * d i x) := by
  let F := Finset.univ.powerset.filter (fun U : Finset J => T < ∑ i ∈ U, w i)
  let d' (i : J) := Real.exp (b*w i) * d i x
  let g (U : Finset J) := (∏ i ∈ U, d' i) * ∏ i ∈ Finset.univ \ U, q i x
  have hg (U : Finset J) : 0 ≤ g U := mul_nonneg
    (Finset.prod_nonneg (fun i _ => mul_nonneg (Real.exp_pos _).le (hd i)))
    (Finset.prod_nonneg (fun i _ => hq i))
  calc
    _ ≤ ∑ U ∈ F, Real.exp (-b*T) * g U := by
      apply Finset.sum_le_sum
      intro U hU
      have hu := (Finset.mem_filter.mp hU).2
      have he : Real.exp (-b*T) * g U = Real.exp (b*(∑ i ∈ U, w i) - b*T) *
          ((∏ i ∈ U, d i x) * ∏ i ∈ Finset.univ \ U, q i x) := by
        unfold g d'
        rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
        rw [show -(b*T) = -b*T by ring]
        ring
      rw [he]
      exact le_mul_of_one_le_left (mul_nonneg (Finset.prod_nonneg (fun i _ => hd i))
        (Finset.prod_nonneg (fun i _ => hq i)))
        (Real.one_le_exp_iff.mpr (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hu.le hb)))
    _ ≤ Real.exp (-b*T) * ∑ U ∈ Finset.univ.powerset, g U := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun U _ _ => hg U))
        (Real.exp_pos _).le
    _ = _ := by
      have hswap : (∏ i, (q i x + Real.exp (b*w i) * d i x)) = ∏ i, (d' i + q i x) :=
        Finset.prod_congr rfl (fun i _ => add_comm _ _)
      rw [hswap]
      rw [Fintype.prod_add]
      rfl

/-- A fourth-moment tail at a cut. Local `4r`-moment estimates for the
tilted positive envelopes are combined using the read-r property. -/
theorem widthCutTail_fourthMoment_le {n r : ℕ} (hr : 0 < r)
    (q d : J → Cube (Fin n) → ℂ) (Q D : J → Cube (Fin n) → ℝ)
    (hq : ∀ i, WalshMajorized (q i) (Q i)) (hd : ∀ i, WalshMajorized (d i) (D i))
    (hQ : ∀ i x, 0 ≤ Q i x) (hD : ∀ i x, 0 ≤ D i x)
    (S : J → Finset (Fin n)) (hQdep : ∀ i, CubeDependsOn (S i) (Q i))
    (hDdep : ∀ i, CubeDependsOn (S i) (D i))
    (hread : ∀ j, (Finset.univ.filter (fun i => j ∈ S i)).card ≤ r)
    (w μ : J → ℝ) (T : ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hm : ∀ i, average (fun x => (Q i x + Real.exp (b*w i) * D i x)^(4*r)) ≤ 1 + μ i) :
    average (fun x => ‖widthCutTail q d w T x‖^4) ≤ Real.exp (-4*b*T + (∑ i, μ i)/(r:ℝ)) := by
  let f (i : J) (x : Cube (Fin n)) := Q i x + Real.exp (b*w i) * D i x
  have hf (i x) : 0 ≤ f i x := add_nonneg (hQ i x) (mul_nonneg (Real.exp_pos _).le (hD i x))
  have hma : WalshMajorized (widthCutTail q d w T) (widthCutTail Q D w T) := by
    apply WalshMajorized.sum
    intro U _
    exact (WalshMajorized.prod U d D (fun i _ => hd i)).mul
      (WalshMajorized.prod _ q Q (fun i _ => hq i))
  have hpoint (x : Cube (Fin n)) : (widthCutTail Q D w T x)^4 ≤
      Real.exp (-4*b*T) * ∏ i, (f i x)^4 := by
    have h := positive_widthTail_le Q D x (fun i => hQ i x) (fun i => hD i x) w T hb
    have h₀ : 0 ≤ widthCutTail Q D w T x := Finset.sum_nonneg (fun _ _ =>
      mul_nonneg (Finset.prod_nonneg (fun i _ => hD i x)) (Finset.prod_nonneg (fun i _ => hQ i x)))
    calc
      _ ≤ (Real.exp (-b*T) * ∏ i, f i x)^4 := pow_le_pow_left₀ h₀ h 4
      _ = _ := by
        rw [mul_pow, ← Real.exp_nat_mul, Finset.prod_pow]
        congr 1
        congr 1
        push_cast
        ring
  have hdep (i : J) : CubeDependsOn (S i) (fun x => (f i x)^4) := by
    intro x y h
    simp only [f, hQdep i x y h, hDdep i x y h]
  have hholder := read_holder hr S (fun i x => (f i x)^4) (fun i x => pow_nonneg (hf i x) _)
    hdep hread
  simp only [← pow_mul] at hholder
  have hmom (i : J) : 0 ≤ average (fun x => (f i x)^(4*r)) :=
    average_nonneg (fun x => pow_nonneg (hf i x) _)
  refine hma.fourthMoment_le.trans ((average_mono hpoint).trans ?_)
  rw [average_const_mul, Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine hholder.trans ?_
  rw [div_eq_mul_inv, Finset.sum_mul, Real.exp_sum]
  apply Finset.prod_le_prod (fun i _ => Real.rpow_nonneg (hmom i) _)
  intro i _
  rw [Real.exp_mul]
  exact Real.rpow_le_rpow (hmom i) ((hm i).trans (by linarith [Real.add_one_le_exp (μ i)])) (by positivity)

/-- The error and rank parts of a real approximation at a fixed cut.
The pointwise exact expansion connects the width tail to the difference
between the regular-cluster product and its truncated matrix. -/
theorem widthCut_real_certificate {Ω X Y : Type*} [Fintype Ω] [Fintype Y]
    (view : Ω → X × Y) (D : J → Matrix X Y ℂ) (L : J → X → ℂ) (R : J → Y → ℂ)
    (w : J → ℝ) (T : ℝ) {b δ m : ℝ} (hb : 0 ≤ b) (hδ : 0 ≤ δ)
    (hbudget : ∑ i, Real.exp (-b*w i) * ((D i).rank : ℝ) ≤ m)
    (htail : average (fun x => ‖widthCutTail
      (fun i x => L i (view x).1 * R i (view x).2) (fun i x => D i (view x).1 (view x).2) w T x‖^4) ≤ δ^4) :
    let M := (widthCutTruncation D L R w T).map Complex.re
    (M.rank : ℝ) ≤ 2 * Real.exp (b*T+m) ∧
    l2Norm (fun x => (∏ i, (L i (view x).1 * R i (view x).2 + D i (view x).1 (view x).2)).re -
      M (view x).1 (view x).2) ≤ δ := by
  let C := widthCutTruncation D L R w T
  let q (i : J) (x : Ω) := L i (view x).1 * R i (view x).2
  let d (i : J) (x : Ω) := D i (view x).1 (view x).2
  let tail := widthCutTail q d w T
  refine ⟨?_, ?_⟩
  · change ((C.map Complex.re).rank : ℝ) ≤ _
    have h : ((C.map Complex.re).rank : ℝ) ≤ 2 * (C.rank : ℝ) := by
      exact_mod_cast rank_real_part_le C
    exact h.trans (mul_le_mul_of_nonneg_left (widthCutTruncation_rank_le_exp D L R w T hb hbudget)
      (by norm_num))
  have he (x : Ω) : (∏ i, (q i x + d i x)) - C (view x).1 (view x).2 = tail x := by
    have hswap : (∏ i, (q i x + d i x)) = ∏ i, (d i x + q i x) :=
      Finset.prod_congr rfl (fun i _ => add_comm _ _)
    have hsum := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset J).powerset
      (fun U => (∑ i ∈ U, w i) ≤ T)
      (fun U => (∏ i ∈ U, d i x) * ∏ i ∈ Finset.univ \ U, q i x)
    rw [hswap, Fintype.prod_add]
    change (∑ U ∈ (Finset.univ : Finset J).powerset,
      (∏ i ∈ U, d i x) * ∏ i ∈ Finset.univ \ U, q i x) - C (view x).1 (view x).2 = tail x
    simp only [not_le] at hsum
    rw [← hsum]
    change C (view x).1 (view x).2 + tail x - C (view x).1 (view x).2 = tail x
    ring
  have hfun : (fun x => (∏ i, (q i x + d i x)).re - (C.map Complex.re) (view x).1 (view x).2) =
      fun x => (tail x).re := by
    funext x
    exact congrArg Complex.re (he x)
  change l2Norm (fun x => (∏ i, (q i x + d i x)).re - (C.map Complex.re) (view x).1 (view x).2) ≤ δ
  rw [hfun]
  have ht : l2Norm (fun x => ‖tail x‖^2) ≤ δ^2 := by
    have h := Real.sqrt_le_sqrt htail
    have hs (x : Ω) : (‖tail x‖^2)^2 = ‖tail x‖^4 := by ring
    change Real.sqrt (average (fun x => (‖tail x‖^2)^2)) ≤ δ^2
    rw [show δ^4 = (δ^2)^2 by ring, Real.sqrt_sq (sq_nonneg δ)] at h
    simpa only [hs] using h
  have hs := abs_correlation_le (fun x => ‖tail x‖^2) (fun _ => 1)
  have hOne : l2Norm (fun _ : Ω => 1) ≤ 1 := by
    -- An empty uniform cube has zero mass under `average`.
    classical
    cases isEmpty_or_nonempty Ω with
    | inl h =>
      letI := h
      simp [l2Norm, l2Sq, average]
    | inr h =>
      letI := h
      simp [l2Norm, l2Sq, average_const]
  have hsq : average (fun x => ‖tail x‖^2) ≤ δ^2 := by
    simp only [correlation, mul_one] at hs
    have hnorm : l2Norm (fun x => ‖tail x‖^2) * l2Norm (fun _ : Ω => 1) ≤
        l2Norm (fun x => ‖tail x‖^2) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hOne (Real.sqrt_nonneg _)
    exact (le_abs_self _).trans (hs.trans (hnorm.trans ht))
  have hpoint (x : Ω) : ((tail x).re)^2 ≤ ‖tail x‖^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  exact (Real.sqrt_le_sqrt ((average_mono hpoint).trans hsq)).trans_eq (Real.sqrt_sq hδ)

/-- Keep the complex matrix through coefficient extraction, retaining
the full fourth-moment error of the regular-product tail. -/
theorem widthCut_complex_certificate {Ω X Y : Type*} [Fintype Ω] [Fintype Y]
    (view : Ω → X × Y) (D : J → Matrix X Y ℂ) (L : J → X → ℂ) (R : J → Y → ℂ)
    (w : J → ℝ) (T : ℝ) {b δ m : ℝ} (hb : 0 ≤ b)
    (hbudget : ∑ i, Real.exp (-b*w i) * ((D i).rank : ℝ) ≤ m)
    (htail : average (fun x => ‖widthCutTail
      (fun i x => L i (view x).1 * R i (view x).2) (fun i x => D i (view x).1 (view x).2) w T x‖^4) ≤ δ^4) :
    let M := widthCutTruncation D L R w T
    (M.rank : ℝ) ≤ Real.exp (b*T+m) ∧
    average (fun x => ‖(∏ i, (L i (view x).1 * R i (view x).2 + D i (view x).1 (view x).2)) -
      M (view x).1 (view x).2‖^4) ≤ δ^4 := by
  let C := widthCutTruncation D L R w T
  let q (i : J) (x : Ω) := L i (view x).1 * R i (view x).2
  let d (i : J) (x : Ω) := D i (view x).1 (view x).2
  let tail := widthCutTail q d w T
  refine ⟨widthCutTruncation_rank_le_exp D L R w T hb hbudget, ?_⟩
  have he (x : Ω) : (∏ i, (q i x + d i x)) - C (view x).1 (view x).2 = tail x := by
    have hswap : (∏ i, (q i x + d i x)) = ∏ i, (d i x + q i x) :=
      Finset.prod_congr rfl (fun i _ => add_comm _ _)
    have hsum := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset J).powerset
      (fun U => (∑ i ∈ U, w i) ≤ T)
      (fun U => (∏ i ∈ U, d i x) * ∏ i ∈ Finset.univ \ U, q i x)
    rw [hswap, Fintype.prod_add]
    change (∑ U ∈ (Finset.univ : Finset J).powerset,
      (∏ i ∈ U, d i x) * ∏ i ∈ Finset.univ \ U, q i x) - C (view x).1 (view x).2 = tail x
    simp only [not_le] at hsum
    rw [← hsum]
    change C (view x).1 (view x).2 + tail x - C (view x).1 (view x).2 = tail x
    ring
  change average (fun x => ‖(∏ i, (q i x + d i x)) - C (view x).1 (view x).2‖^4) ≤ δ^4
  simpa only [he] using htail

end
end LeanPapers.LowRankCuts
