import LeanPapers.DirectSums.Risk.CandidatePool

/-! The conditional conflict estimate from two independent copies with a shared cover prefix. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

namespace Law

variable {Ω : Type*} [Fintype Ω]

/-- Expected inequalities need only hold at atoms carrying positive probability. -/
theorem expect_mono_of_mass_pos (p : Law Ω) {f g : Ω → ℝ} (h : ∀ a, 0 < p.mass a → f a ≤ g a) :
    p.expect f ≤ p.expect g := by
  unfold expect
  apply Finset.sum_le_sum
  intro a _
  rcases (p.mass_nonneg a).eq_or_lt with hz | hp
  · simp [← hz]
  · exact mul_le_mul_of_nonneg_left (h a hp) hp.le

theorem condition_event_of_mass_pos (p : Law Ω) (event : Ω → Prop) (he : 0 < p.eventMass event)
    (a : Ω) (ha : 0 < (p.condition event).mass a) : event a := by
  by_contra hn
  have h := p.condition_mass_mul event a
  rw [if_neg hn] at h
  exact (mul_pos he ha).ne' h

end Law

variable {Y Ω P I : Type*} [Fintype Y] [Fintype Ω] [Fintype P] [Fintype I]

omit [Fintype Y] in
/-- Two paths conflict only when both hit and their hit labels differ. -/
def hitConflict : Option Y → Option Y → ℝ
  | some y, some z => if y ≠ z then 1 else 0
  | _, _ => 0

omit [Fintype Ω] [Fintype P] [Fintype I] in
private theorem hitConflict_expect (q : Law (Option Y)) :
    q.expect (fun a => q.expect (hitConflict a)) =
      (∑ y, q.mass (some y)) ^ 2 - ∑ y, q.mass (some y) ^ 2 := by
  let v := ∑ y : Y, q.mass (some y)
  have hnone : q.expect (hitConflict none) = 0 := by
    have h : hitConflict (none : Option Y) = fun _ => (0 : ℝ) := by funext z; cases z <;> rfl
    rw [h, Law.expect_const]
  have hsome (y : Y) : q.expect (hitConflict (some y)) = v - q.mass (some y) := by
    rw [Law.expect, Fintype.sum_option]
    simp only [hitConflict, mul_zero, zero_add]
    have hterm (z : Y) : q.mass (some z) * (if y ≠ z then 1 else 0) =
        q.mass (some z) - if z = y then q.mass (some z) else 0 := by
      by_cases hz : z = y
      · subst z
        simp
      · have hn := Ne.symm hz
        simp [hn, hz]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, v]
  rw [Law.expect, Fintype.sum_option]
  simp only [hnone, mul_zero, zero_add, hsome, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  change v * v - (∑ y, q.mass (some y) * q.mass (some y)) = _
  simp only [pow_two, v]

/-- Conflict mass expressed through the vector of hit probabilities. -/
def conditionalHitConflict (q : Law Ω) (hit : Ω → Option Y) : ℝ :=
  (∑ y, (q.map hit).mass (some y)) ^ 2 - ∑ y, (q.map hit).mass (some y) ^ 2

private theorem conditionalHitConflict_eq (q : Law Ω) (hit : Ω → Option Y) :
    conditionalHitConflict q hit = q.expect (fun a => q.expect (fun b => hitConflict (hit a) (hit b))) := by
  unfold conditionalHitConflict
  rw [← hitConflict_expect (q.map hit), Law.expect_map]
  simp [Function.comp_def]

theorem conditionalHitConflict_nonneg (q : Law Ω) (hit : Ω → Option Y) : 0 ≤ conditionalHitConflict q hit := by
  rw [conditionalHitConflict_eq]
  exact q.expect_nonneg _ (fun a => q.expect_nonneg _ (fun b => by
    cases hit a with
    | none => cases hit b <;> simp [hitConflict]
    | some y =>
      cases hit b with
      | none => simp [hitConflict]
      | some z => simp only [hitConflict]; split <;> norm_num))

omit [Fintype Ω] [Fintype P] [Fintype I] [Fintype Y] in
private def badCoverHit (W : I → Y → ℝ) (D : ℝ) (represent : P → I → Y) (prefixOf : Ω → P)
    (hit : Ω → I → Option Y) (a : Ω) (i : I) : ℝ :=
  (hit a i).elim 0 (fun y => if D < W i y ∨ y ≠ represent (prefixOf a) i then 1 else 0)

omit [Fintype Ω] [Fintype P] [Fintype I] [Fintype Y] in
private theorem hitConflict_le_shared_prefix (W : I → Y → ℝ) (D : ℝ) (represent : P → I → Y) (prefixOf : Ω → P)
    (hit : Ω → I → Option Y) (a b : Ω) (i : I) (hsame : prefixOf a = prefixOf b) :
    hitConflict (hit a i) (hit b i) ≤ badCoverHit W D represent prefixOf hit a i + badCoverHit W D represent prefixOf hit b i := by
  cases ha : hit a i with
  | none =>
    cases hb : hit b i with
    | none => simp [hitConflict, badCoverHit, ha, hb]
    | some z => simp only [hitConflict, badCoverHit, ha, hb, Option.elim_none, Option.elim_some, zero_add]; split <;> norm_num
  | some y =>
    cases hb : hit b i with
    | none => simp only [hitConflict, badCoverHit, ha, hb, Option.elim_none, Option.elim_some, add_zero]; split <;> norm_num
    | some z =>
      simp only [hitConflict, badCoverHit, ha, hb, Option.elim_some, hsame]
      by_cases hy : D < W i y ∨ y ≠ represent (prefixOf b) i
      · rw [if_pos hy]
        split <;> split <;> norm_num
      · by_cases hz : D < W i z ∨ z ≠ represent (prefixOf b) i
        · rw [if_neg hy, if_pos hz]
          split <;> norm_num
        · have he : y = z := (not_ne_iff.mp (not_or.mp hy).2).trans (not_ne_iff.mp (not_or.mp hz).2).symm
          simp [he, hz]

/-- On the low-weight hit coordinates, disagreement with the shared representative is the
only way to create a conflict. `err` bounds this disagreement count on each path. -/
theorem expected_conditionalHitConflict_le (p : Law Ω) (prefixOf : Ω → P) (hit : Ω → I → Option Y)
    (W : I → Y → ℝ) (hW : ∀ i y, 0 ≤ W i y) (D : ℝ) (hD : 0 < D)
    (represent : P → I → Y) (err : ℝ)
    (hcover : ∀ a, (∑ i, (hit a i).elim (0 : ℝ) (fun y => if W i y ≤ D ∧ y ≠ represent (prefixOf a) i then 1 else 0)) ≤ err) :
    (p.map prefixOf).expect (fun u => ∑ i, conditionalHitConflict (p.condition (fun a => prefixOf a = u)) (fun a => hit a i)) ≤
      2 * (err + (p.expect (fun a => ∑ i, (hit a i).elim 0 (W i))) / D) := by
  let q (u : P) := p.condition (fun a => prefixOf a = u)
  let bad := badCoverHit W D represent prefixOf hit
  have hcond (u : P) (hu : 0 < (p.map prefixOf).mass u) (i : I) :
      conditionalHitConflict (q u) (fun a => hit a i) ≤ 2 * (q u).expect (fun a => bad a i) := by
    have hm : (p.map prefixOf).mass u = p.eventMass (fun a => prefixOf a = u) := (Law.eventMass_eq_sum p _).symm
    rw [hm] at hu
    have ha (a : Ω) (hp : 0 < (q u).mass a) : prefixOf a = u := p.condition_event_of_mass_pos _ hu a hp
    rw [conditionalHitConflict_eq]
    calc
      _ ≤ (q u).expect (fun a => (q u).expect (fun b => bad a i + bad b i)) := by
        apply (q u).expect_mono_of_mass_pos
        intro a hea
        apply (q u).expect_mono_of_mass_pos
        intro b heb
        exact hitConflict_le_shared_prefix W D represent prefixOf hit a b i ((ha a hea).trans (ha b heb).symm)
      _ = _ := by simp only [Law.expect_add, Law.expect_const]; ring
  have hsum := (p.map prefixOf).expect_mono_of_mass_pos
    (fun u hu => Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => hcond u hu i))
  simp only [← Finset.mul_sum, Law.expect_mul_left, ← Law.expect_sum, ← Law.expect_mix, Law.mix_condition_map, q] at hsum
  apply hsum.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  let loss (a : Ω) (i : I) : ℝ := (hit a i).elim 0
    (fun y => if W i y ≤ D ∧ y ≠ represent (prefixOf a) i then 1 else 0)
  let weight (a : Ω) (i : I) : ℝ := (hit a i).elim 0 (W i)
  have hp (a : Ω) (i : I) : bad a i ≤ loss a i + weight a i / D := by
    cases hh : hit a i with
    | none => simp [bad, badCoverHit, loss, weight, hh]
    | some y =>
      simp only [bad, badCoverHit, loss, weight, hh, Option.elim_some]
      by_cases hhi : D < W i y
      · simp only [hhi, true_or, if_true, not_le.mpr hhi, false_and, if_false, zero_add]
        exact (one_le_div₀ hD).mpr hhi.le
      · have hle := le_of_not_gt hhi
        simp only [hhi, false_or, hle, true_and]
        exact le_add_of_nonneg_right (div_nonneg (hW i y) hD.le)
  have hpath (a : Ω) : (∑ i, bad a i) ≤ err + (∑ i, weight a i) / D := by
    calc
      _ ≤ ∑ i, (loss a i + weight a i / D) := Finset.sum_le_sum (fun i _ => hp a i)
      _ = (∑ i, loss a i) + (∑ i, weight a i) / D := by
        rw [Finset.sum_add_distrib]
        simp only [div_eq_mul_inv, Finset.sum_mul]
      _ ≤ _ := add_le_add (hcover a) le_rfl
  have he := p.expect_mono hpath
  rw [Law.expect_add, Law.expect_const] at he
  have heq : p.expect (fun a => (∑ i, weight a i) / D) = (p.expect (fun a => ∑ i, weight a i)) / D := by
    simp_rw [div_eq_inv_mul, Law.expect_mul_left]
  rwa [heq] at he

end LeanPapers.DirectSums.Risk
