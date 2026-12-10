import LeanPapers.DirectSums.Risk.MenuStageIID
import Mathlib.Algebra.Ring.GeomSum

/-! Weighted menus from a finite sequence of widening lists. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

variable {X Y : Type*} [Fintype Y]

private theorem halfShareSum (J : ℕ) :
    (∑ j : Fin J, (1 / 2 : ℝ) ^ (j.val + 2)) = (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ J) := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 2))]
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ih, pow_add, pow_succ (1 / 2 : ℝ) J]
    ring

/-- Return the uniform distribution on a nonempty list, or the default atom. -/
def listLaw (default : Y) (L : Finset Y) : Law Y :=
  if h : L.Nonempty then
    { mass := fun y => if y ∈ L then 1 / (L.card : ℝ) else 0
      mass_nonneg := fun _ => by split <;> positivity
      sum_mass := by
        have hL : 0 < (L.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr h
        have hfilter : Finset.univ.filter (fun y => y ∈ L) = L := by ext y; simp
        rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul, mul_comm, div_mul_cancel₀ _ hL.ne'] }
  else Law.point default

/-- Stage shares `2^(-j-2)` for zero-based stage indices, with the remaining mass on the
default label. Empty stages also send their share to the default label. -/
def weightedStageMenu {J : ℕ} (default : Y) (L : Fin J → X → Finset Y) (x : X) : Law Y where
  mass y := (1 - ∑ j : Fin J, (1 / 2 : ℝ) ^ (j.val + 2)) * (Law.point default).mass y +
    ∑ j : Fin J, (1 / 2 : ℝ) ^ (j.val + 2) * (listLaw default (L j x)).mass y
  mass_nonneg y := by
    apply add_nonneg
    · apply mul_nonneg _ (Law.mass_nonneg _ _)
      rw [halfShareSum]
      linarith [pow_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)) J]
    · exact Finset.sum_nonneg (fun j _ => mul_nonneg (by positivity) (Law.mass_nonneg _ _))
  sum_mass := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Law.sum_mass, mul_one]
    rw [Finset.sum_comm (s := (Finset.univ : Finset Y))]
    simp only [← Finset.mul_sum, Law.sum_mass, mul_one]
    ring

theorem half_le_weightedStageMenu_default {J : ℕ} (default : Y) (L : Fin J → X → Finset Y) (x : X) :
    1 / 2 ≤ (weightedStageMenu default L x).mass default := by
  have hsum : 0 ≤ ∑ j : Fin J, (1 / 2 : ℝ) ^ (j.val + 2) * (listLaw default (L j x)).mass default :=
    Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (Law.mass_nonneg _ _)
  change 1 / 2 ≤ (1 - ∑ j : Fin J, (1 / 2 : ℝ) ^ (j.val + 2)) * (Law.point default).mass default + _
  have hpoint : (Law.point default).mass default = 1 := by simp [Law.point]
  rw [hpoint, mul_one, halfShareSum]
  linarith [pow_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)) J]

theorem weightedStageMenu_ge_share {J : ℕ} (default : Y) (L : Fin J → X → Finset Y)
    (x : X) (j : Fin J) {y : Y} (hy : y ∈ L j x) :
    (1 / 2 : ℝ) ^ (j.val + 2) / ((L j x).card : ℝ) ≤ (weightedStageMenu default L x).mass y := by
  have hsum : (1 / 2 : ℝ) ^ (j.val + 2) * (listLaw default (L j x)).mass y ≤
      ∑ k : Fin J, (1 / 2 : ℝ) ^ (k.val + 2) * (listLaw default (L k x)).mass y :=
    Finset.single_le_sum (f := fun k : Fin J => (1 / 2 : ℝ) ^ (k.val + 2) * (listLaw default (L k x)).mass y)
      (fun k _ => mul_nonneg (by positivity) (Law.mass_nonneg _ _)) (Finset.mem_univ j)
  have hpoint : 0 ≤ (1 - ∑ k : Fin J, (1 / 2 : ℝ) ^ (k.val + 2)) * (Law.point default).mass y := by
    apply mul_nonneg _ (Law.mass_nonneg _ _)
    rw [halfShareSum]
    linarith [pow_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)) J]
  have hL : (L j x).Nonempty := ⟨y, hy⟩
  simp only [listLaw, dif_pos hL, if_pos hy, mul_one_div] at hsum
  exact hsum.trans (le_add_of_nonneg_left hpoint)

theorem weightedStageMenu_mass_zero {J : ℕ} (default : Y) (L : Fin J → X → Finset Y)
    (x : X) {y : Y} (hy : y ≠ default) (hL : ∀ j, y ∉ L j x) :
    (weightedStageMenu default L x).mass y = 0 := by
  have hpoint : (Law.point default).mass y = 0 := by simp [Law.point, hy]
  have hlist (j : Fin J) : (listLaw default (L j x)).mass y = 0 := by
    unfold listLaw
    split
    · simp [hL j]
    · exact hpoint
  simp [weightedStageMenu, hpoint, hlist]

omit [Fintype Y] in
/-- Correct labels first retained at stage `j`. -/
def firstStageHit {J : ℕ} (L : Fin J → X → Finset Y) (h : X → Y) (j : Fin J) (z : X × Y) : ℝ :=
  if h z.1 = z.2 ∧ z.2 ∈ L j z.1 ∧ ∀ i < j, z.2 ∉ L i z.1 then 1 else 0

/-- The weighted menu loses at most the mass still outside the union of the stages. -/
theorem omittedHit_weightedStageMenu_le {J : ℕ} (default : Y) (L : Fin J → X → Finset Y)
    (h : X → Y) (z : X × Y) :
    omittedHit (weightedStageMenu default L) h z ≤ residualHit h (fun x => Finset.univ.biUnion fun j => L j x) z := by
  by_cases hh : h z.1 = z.2
  · by_cases hex : ∃ j, z.2 ∈ L j z.1
    · obtain ⟨j, hj⟩ := hex
      have hm : 0 < (weightedStageMenu default L z.1).mass z.2 := by
        have hc : 0 < ((L j z.1).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨z.2, hj⟩
        exact lt_of_lt_of_le (by positivity) (weightedStageMenu_ge_share default L z.1 j hj)
      have hout : ¬ ∀ j : Fin J, z.2 ∉ L j z.1 := fun hmem => hmem j hj
      simp [omittedHit, hh, hm.ne', residualHit, hout]
    · have hout : z.2 ∉ (Finset.univ : Finset (Fin J)).biUnion (fun j => L j z.1) := by simpa using hex
      unfold omittedHit
      split <;> simp [residualHit, hh, hout]
  · simp [omittedHit, residualHit, hh]

/-- The inverse weight of a hit is bounded using the mass guaranteed at its first stage. -/
theorem weightedHit_weightedStageMenu_le {J : ℕ} (default : Y) (L : Fin J → X → Finset Y)
    (lower : Fin J → ℝ) (hlower : ∀ j, 0 < lower j)
    (hwidth : ∀ j x, lower j * ((L j x).card : ℝ) ≤ (1 / 2 : ℝ) ^ (j.val + 2))
    (h : X → Y) (z : X × Y) :
    weightedHit (weightedStageMenu default L) h z ≤ (1 / 2 : ℝ) ^ (-(1 / 8 : ℝ)) +
      ∑ j, lower j ^ (-(1 / 8 : ℝ)) * firstStageHit L h j z := by
  let c := -(1 / 8 : ℝ)
  let δ := (1 / 2 : ℝ) ^ c
  let f (j : Fin J) := lower j ^ c * firstStageHit L h j z
  have hf (j : Fin J) : 0 ≤ f j := by
    apply mul_nonneg (Real.rpow_nonneg (hlower j).le _)
    unfold firstStageHit
    split <;> norm_num
  have hsum : 0 ≤ ∑ j, f j := Finset.sum_nonneg (fun j _ => hf j)
  have hδ : 0 ≤ δ := Real.rpow_nonneg (by norm_num) _
  change _ ≤ δ + ∑ j, f j
  by_cases hh : h z.1 = z.2
  · by_cases hd : z.2 = default
    · have hm : 1 / 2 ≤ (weightedStageMenu default L z.1).mass z.2 :=
        hd ▸ half_le_weightedStageMenu_default default L z.1
      have hp : 0 < (weightedStageMenu default L z.1).mass z.2 := lt_of_lt_of_le (by norm_num) hm
      have hw := Real.rpow_le_rpow_of_nonpos (by norm_num : 0 < (1 / 2 : ℝ)) hm (show c ≤ 0 by norm_num [c])
      exact (by simpa only [weightedHit, hh, hp, and_self, if_true] using hw :
        weightedHit (weightedStageMenu default L) h z ≤ δ).trans (le_add_of_nonneg_right hsum)
    · let S := (Finset.univ : Finset (Fin J)).filter (fun j => z.2 ∈ L j z.1)
      by_cases hs : S.Nonempty
      · let j := S.min' hs
        have hj : z.2 ∈ L j z.1 := (Finset.mem_filter.mp (Finset.min'_mem S hs)).2
        have hearlier (i : Fin J) (hi : i < j) : z.2 ∉ L i z.1 := by
          intro hmem
          exact (not_le_of_gt hi) (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩))
        have hc : 0 < ((L j z.1).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨z.2, hj⟩
        have hm := ((le_div_iff₀ hc).mpr (hwidth j z.1)).trans (weightedStageMenu_ge_share default L z.1 j hj)
        have hp := lt_of_lt_of_le (hlower j) hm
        have hw := Real.rpow_le_rpow_of_nonpos (hlower j) hm (show c ≤ 0 by norm_num [c])
        have hevent : h z.1 = z.2 ∧ z.2 ∈ L j z.1 ∧ ∀ i < j, z.2 ∉ L i z.1 := ⟨hh, hj, hearlier⟩
        have hval : f j = lower j ^ c := by simp only [f, firstStageHit, if_pos hevent, mul_one]
        have hterm : f j ≤ ∑ i, f i :=
          Finset.single_le_sum (f := f) (fun i _ => hf i) (Finset.mem_univ j)
        rw [hval] at hterm
        exact (by simpa only [weightedHit, hh, hp, and_self, if_true] using hw :
          weightedHit (weightedStageMenu default L) h z ≤ lower j ^ c).trans
            (hterm.trans (le_add_of_nonneg_left hδ))
      · have hnone (j : Fin J) : z.2 ∉ L j z.1 := fun hj => hs ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
        simpa [weightedHit, weightedStageMenu_mass_zero default L z.1 hd hnone] using add_nonneg hδ hsum
  · simpa [weightedHit, hh] using add_nonneg hδ hsum

variable [Fintype X]

/-- Average over the independent data and random choices used to produce the stage lists. -/
theorem expect_weightedHit_weightedStageMenu_le {G : Type*} [Fintype G] {J : ℕ}
    (p : Law (X × Y)) (q : Law G) (default : Y) (L : G → Fin J → X → Finset Y)
    (lower : Fin J → ℝ) (hlower : ∀ j, 0 < lower j)
    (hwidth : ∀ b j x, lower j * ((L b j x).card : ℝ) ≤ (1 / 2 : ℝ) ^ (j.val + 2))
    (h : X → Y) (rate : Fin J → ℝ)
    (hfirst : ∀ j, q.expect (fun b => p.expect (firstStageHit (L b) h j)) ≤ rate j) :
    q.expect (fun b => p.expect (weightedHit (weightedStageMenu default (L b)) h)) ≤
      (1 / 2 : ℝ) ^ (-(1 / 8 : ℝ)) + ∑ j, lower j ^ (-(1 / 8 : ℝ)) * rate j := by
  have he := q.expect_mono (fun b => p.expect_mono (weightedHit_weightedStageMenu_le default (L b) lower hlower (hwidth b) h))
  simp_rw [Law.expect_add, Law.expect_sum, Law.expect_const, Law.expect_mul_left] at he
  apply he.trans (add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_))
  exact mul_le_mul_of_nonneg_left (hfirst j) (Real.rpow_nonneg (hlower j).le _)

/-- Width growing as `4^j` and first-cover mass decreasing as `2^(-j)` yield an inverse
moment bounded uniformly in the number of stages. -/
theorem expect_weightedHit_geometricStages_le {G : Type*} [Fintype G] {J : ℕ}
    (p : Law (X × Y)) (q : Law G) (default : Y) (L : G → Fin J → X → Finset Y)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    (hwidth : ∀ b j x, ((L b j x).card : ℝ) ≤ B * (4 : ℝ) ^ j.val)
    (h : X → Y)
    (hfirst : ∀ j, q.expect (fun b => p.expect (firstStageHit (L b) h j)) ≤ A * (1 / 2 : ℝ) ^ j.val) :
    q.expect (fun b => p.expect (weightedHit (weightedStageMenu default (L b)) h)) ≤
      (1 / 2 : ℝ) ^ (-(1 / 8 : ℝ)) +
        A * (1 / 4 / B) ^ (-(1 / 8 : ℝ)) / (1 - ((1 / 8 : ℝ) ^ (-(1 / 8 : ℝ)) * (1 / 2))) := by
  let c := -(1 / 8 : ℝ)
  let D : ℝ := 1 / 4 / B
  let lower (j : Fin J) := D * (1 / 8 : ℝ) ^ j.val
  let R := (1 / 8 : ℝ) ^ c * (1 / 2)
  have hD : 0 < D := by dsimp [D]; positivity
  have hlower (j : Fin J) : 0 < lower j := by dsimp [lower]; positivity
  have hbound (b : G) (j : Fin J) (x : X) :
      lower j * ((L b j x).card : ℝ) ≤ (1 / 2 : ℝ) ^ (j.val + 2) := by
    apply (mul_le_mul_of_nonneg_left (hwidth b j x) (hlower j).le).trans_eq
    calc
      _ = (D * B) * ((1 / 8 : ℝ) * 4) ^ j.val := by rw [mul_pow]; unfold lower; ring
      _ = _ := by unfold D; rw [div_mul_cancel₀ _ hB.ne', pow_add]; norm_num [mul_comm]
  have he := expect_weightedHit_weightedStageMenu_le p q default L lower hlower hbound h
    (fun j => A * (1 / 2 : ℝ) ^ j.val) hfirst
  apply he.trans (add_le_add le_rfl ?_)
  change (∑ j : Fin J, lower j ^ c * (A * (1 / 2 : ℝ) ^ j.val)) ≤ A * D ^ c / (1 - R)
  have hR : 0 ≤ R := mul_nonneg (Real.rpow_nonneg (by norm_num) _) (by norm_num)
  have hbase : (1 / 8 : ℝ) = (2 : ℝ) ^ (-(3 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num)]
    norm_num [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hRlt : R < 1 := by
    have ht : (1 / 8 : ℝ) ^ c < 2 := by
      rw [hbase, ← Real.rpow_mul (by norm_num)]
      simpa only [Real.rpow_one] using
        (Real.rpow_lt_rpow_of_exponent_lt (x := 2) (z := 1) (by norm_num) (by norm_num [c]))
    dsimp [R]
    linarith
  have hsum : (∑ j : Fin J, R ^ j.val) ≤ 1 / (1 - R) := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => R ^ j)]
    apply (le_div_iff₀ (sub_pos.mpr hRlt)).mpr
    rw [geom_sum_mul_neg R J]
    exact sub_le_self _ (pow_nonneg hR _)
  calc
    _ = (A * D ^ c) * ∑ j : Fin J, R ^ j.val := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hp : ((1 / 8 : ℝ) ^ j.val) ^ c = ((1 / 8 : ℝ) ^ c) ^ j.val := by
        rw [← Real.rpow_natCast_mul (by norm_num) j.val c, mul_comm (j.val : ℝ) c,
          Real.rpow_mul (by norm_num), Real.rpow_natCast]
      unfold lower R
      rw [Real.mul_rpow hD.le (by positivity), hp, mul_pow]
      ring
    _ ≤ _ := by
      rw [← mul_one_div]
      exact mul_le_mul_of_nonneg_left hsum (mul_nonneg hA (Real.rpow_nonneg hD.le _))

/-- All labels appearing in the first `k` stages. -/
def stagePrefix {J : ℕ} (L : Fin J → X → Finset Y) (k : ℕ) (x : X) : Finset Y :=
  (Finset.univ.filter (fun j : Fin J => j.val < k)).biUnion fun j => L j x

omit [Fintype X] [Fintype Y] in
theorem firstStageHit_le_residual {J : ℕ} (L : Fin J → X → Finset Y)
    (h : X → Y) (j : Fin J) (z : X × Y) :
    firstStageHit L h j z ≤ residualHit h (stagePrefix L j.val) z := by
  unfold firstStageHit
  split
  · rename_i hevent
    have hout : z.2 ∉ stagePrefix L j.val z.1 := by
      intro hin
      obtain ⟨i, hi, hy⟩ := Finset.mem_biUnion.mp hin
      exact hevent.2.2 i (Finset.mem_filter.mp hi).2 hy
    simp [residualHit, hevent.1, hout]
  · unfold residualHit
    split <;> norm_num

/-- The two menu inputs to the excess-risk transfer follow from prefix residual decay and
the width guarantee. Both averages are taken under the same menu-state law. -/
theorem weightedStageMenu_bounds {G : Type*} [Fintype G] {J : ℕ}
    (p : Law (X × Y)) (q : Law G) (default : Y) (L : G → Fin J → X → Finset Y)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    (hwidth : ∀ b j x, ((L b j x).card : ℝ) ≤ B * (4 : ℝ) ^ j.val) (h : X → Y)
    (hres : ∀ k ≤ J, q.expect (fun b => p.expect (residualHit h (stagePrefix (L b) k))) ≤ A * (1 / 2 : ℝ) ^ k) :
    q.expect (fun b => p.expect (omittedHit (weightedStageMenu default (L b)) h)) ≤ A * (1 / 2 : ℝ) ^ J ∧
    q.expect (fun b => p.expect (weightedHit (weightedStageMenu default (L b)) h)) ≤
      (1 / 2 : ℝ) ^ (-(1 / 8 : ℝ)) +
        A * (1 / 4 / B) ^ (-(1 / 8 : ℝ)) / (1 - ((1 / 8 : ℝ) ^ (-(1 / 8 : ℝ)) * (1 / 2))) := by
  constructor
  · have hpoint (b : G) (z : X × Y) :
        omittedHit (weightedStageMenu default (L b)) h z ≤ residualHit h (stagePrefix (L b) J) z := by
      have heq : stagePrefix (L b) J = fun x => Finset.univ.biUnion fun j => L b j x := by
        funext x
        simp [stagePrefix]
      rw [heq]
      exact omittedHit_weightedStageMenu_le default (L b) h z
    exact (q.expect_mono (fun b => p.expect_mono (hpoint b))).trans (hres J le_rfl)
  · apply expect_weightedHit_geometricStages_le p q default L hA hB hwidth h
    intro j
    exact (q.expect_mono (fun b => p.expect_mono (firstStageHit_le_residual (L b) h j))).trans
      (hres j.val j.isLt.le)

/-- A stage recurrence with residual contraction `1/4` and geometrically decreasing error. -/
theorem residual_decay_of_stage_contraction (a : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (ha : a 0 ≤ 1) (hstage : ∀ j, a (j + 1) ≤ a j / 4 + C * (1 / 2 : ℝ) ^ (j + 1)) (j : ℕ) :
    a j ≤ (1 + 2 * C) * (1 / 2 : ℝ) ^ j := by
  induction j with
  | zero => simp only [pow_zero, mul_one]; linarith
  | succ j ih =>
    have hbase := pow_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)) j
    have h := hstage j
    rw [pow_succ] at h ⊢
    nlinarith

end LeanPapers.DirectSums.Risk
