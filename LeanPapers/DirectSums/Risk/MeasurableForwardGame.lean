import LeanPapers.DirectSums.Risk.SequentialGame
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Measurable exact backward induction for finite sequential prediction. -/

open MeasureTheory Set
open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

variable {Q A : Type*} [MeasurableSpace Q] [Fintype A] [Nonempty A]

private def stageCandidate (u : Option A → ℝ) : Option {s : Finset A // s.Nonempty} → ℝ :=
  fun c => c.elim (u none) (fun s => subsetValue u s.val)

private def waterValue (u : Option A → ℝ) : ℝ := sSup (Set.range (stageCandidate u))

omit [Nonempty A] in
private theorem candidate_le_waterValue (u : Option A → ℝ) (c : Option {s : Finset A // s.Nonempty}) :
    stageCandidate u c ≤ waterValue u :=
  le_csSup (Set.finite_range (stageCandidate u)).bddAbove (Set.mem_range_self c)

private def waterWeight (u : Option A → ℝ) (a : A) : ℝ := max 0 (u (some a)-waterValue u)

omit [Nonempty A] in
private theorem waterWeight_sum_le_one (u : Option A → ℝ) : (∑ a, waterWeight u a) ≤ 1 := by
  let S := (Finset.univ : Finset A).filter (fun a => waterValue u < u (some a))
  have hSum : (∑ a, waterWeight u a) = ∑ a ∈ S, (u (some a)-waterValue u) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : waterValue u < u (some a)
    · simp [waterWeight,ha,max_eq_right (sub_nonneg.mpr ha.le)]
    · simp [waterWeight,ha,max_eq_left (sub_nonpos.mpr (le_of_not_gt ha))]
  rw [hSum]
  by_cases hS : S.Nonempty
  · have hc : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
    have ht : subsetValue u S ≤ waterValue u := candidate_le_waterValue u (some ⟨S,hS⟩)
    have h := (div_le_iff₀ hc).mp ht
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS,Finset.sum_empty]
    norm_num

/-- The explicit optimal one-step weights, with all unused mass assigned
to a fixed valid label. -/
def measurableStageLaw (default : A) (u : Option A → ℝ) : Law A :=
  ⟨fun a => waterWeight u a + if a = default then 1 - ∑ b, waterWeight u b else 0,
    fun a => add_nonneg (le_max_left _ _) (by
      split
      · exact sub_nonneg.mpr (waterWeight_sum_le_one u)
      · exact le_rfl),by
        rw [Finset.sum_add_distrib]
        simp⟩

omit [Nonempty A] in
private theorem stageLaw_regret_le_waterValue (default : A) (u : Option A → ℝ) (a : Option A) :
    u a - stageCharge (measurableStageLaw default u) a ≤ waterValue u := by
  cases a with
  | none => simpa only [stageCharge,Option.elim_none,sub_zero] using candidate_le_waterValue u none
  | some y =>
    have hw : u (some y)-waterValue u ≤ waterWeight u y := le_max_right _ _
    have hRest : 0 ≤ if y = default then 1-∑ b, waterWeight u b else 0 := by
      split
      · exact sub_nonneg.mpr (waterWeight_sum_le_one u)
      · exact le_rfl
    change u (some y) - (waterWeight u y + if y = default then 1-∑ b, waterWeight u b else 0) ≤ waterValue u
    linarith

omit [Nonempty A] in
private theorem waterValue_eq_stageValue (default : A) (u : Option A → ℝ) :
    waterValue u = stageValue u := by
  refine le_antisymm ?_ ?_
  · apply csSup_le (Set.range_nonempty (stageCandidate u))
    rintro _ ⟨a,rfl⟩
    cases a with
    | none => exact neutral_le_stageValue u
    | some s => exact subsetValue_le_stageValue u s.val s.property
  · obtain ⟨a,ha⟩ := stageValue_le_any_rule u (measurableStageLaw default u)
    exact ha.trans (stageLaw_regret_le_waterValue default u a)

omit [Nonempty A] in
/-- The constructed one-step rule attains the exact minimax upper bound. -/
theorem stageLaw_regret_le_stageValue (default : A) (u : Option A → ℝ) (a : Option A) :
    u a - stageCharge (measurableStageLaw default u) a ≤ stageValue u :=
  (stageLaw_regret_le_waterValue default u a).trans_eq (waterValue_eq_stageValue default u)

omit [Nonempty A] in
private theorem measurable_waterValue (u : Q → Option A → ℝ)
    (h : ∀ a, Measurable (fun q => u q a)) : Measurable (fun q => waterValue (u q)) := by
  apply Measurable.iSup
  intro a
  cases a with
  | none => exact h none
  | some s =>
    exact ((Finset.measurable_sum s.val (fun y _ => h (some y))).sub measurable_const).div_const _

theorem measurable_stageValue (u : Q → Option A → ℝ) (h : ∀ a, Measurable (fun q => u q a)) :
    Measurable (fun q => stageValue (u q)) := by
  simp_rw [← waterValue_eq_stageValue (Classical.choice ‹Nonempty A›)]
  exact measurable_waterValue u h

omit [Nonempty A] in
theorem measurable_stageLaw_mass (default : A) (u : Q → Option A → ℝ)
    (h : ∀ a, Measurable (fun q => u q a)) (a : A) :
    Measurable (fun q => (measurableStageLaw default (u q)).mass a) := by
  have hWeight (b : A) : Measurable (fun q => waterWeight (u q) b) :=
    measurable_const.max ((h (some b)).sub (measurable_waterValue u h))
  by_cases ha : a = default
  · simpa only [measurableStageLaw,if_pos ha] using (hWeight a).add
      (measurable_const.sub (Finset.measurable_sum Finset.univ (fun b _ => hWeight b)))
  · simpa only [measurableStageLaw,if_neg ha,add_zero] using hWeight a

/-- Finite prediction game with a fixed finite slot alphabet at each stage. -/
def fixedAlphabetGame (A : Type*) [Fintype A] [Nonempty A] :
    (m : ℕ) → ((Fin m → Option A) → ℝ) → SequentialGame
  | 0, value => .terminal (value Fin.elim0)
  | m+1, value => .stage A (fun a => fixedAlphabetGame A m (fun ys => value (Fin.cons a ys)))

/-- Exact measurable backward induction. The prediction at a position
depends only on the earlier revealed slot outcomes. -/
theorem exists_measurable_optimal_fixedAlphabetRule (default : A) (m : ℕ)
    (V : Q → (Fin m → Option A) → ℝ) (hV : ∀ path, Measurable (fun q => V q path)) :
    Measurable (fun q => (fixedAlphabetGame A m (V q)).value) ∧
    ∃ P : Q → (Fin m → Option A) → Fin m → Law A,
      (∀ path i a, Measurable (fun q => (P q path i).mass a)) ∧
      (∀ q path alt i, (∀ j < i, path j = alt j) → P q path i = P q alt i) ∧
      ∀ q path, V q path - ∑ i, stageCharge (P q path i) (path i) ≤ (fixedAlphabetGame A m (V q)).value := by
  induction m with
  | zero =>
    refine ⟨hV Fin.elim0,fun _ _ => Fin.elim0,fun _ i => i.elim0,fun _ _ _ i => i.elim0,?_⟩
    intro q path
    rw [show path = Fin.elim0 from funext (fun i => i.elim0)]
    simp [fixedAlphabetGame,SequentialGame.value]
  | succ m ih =>
    let W (a : Option A) (q : Q) (path : Fin m → Option A) := V q (Fin.cons a path)
    let u (q : Q) (a : Option A) := (fixedAlphabetGame A m (W a q)).value
    have hChild (a : Option A) := ih (W a) (fun path => hV (Fin.cons a path))
    have hu (a : Option A) : Measurable (fun q => u q a) := (hChild a).1
    choose P hPM hC hR using fun a => (hChild a).2
    let R (q : Q) (ys : Fin (m+1) → Option A) :=
      Fin.cons (α := fun _ : Fin (m+1) => Law A)
        (measurableStageLaw default (u q)) (P (ys 0) q (Fin.tail ys))
    refine ⟨measurable_stageValue u hu,R,fun path i a => ?_,fun q path alt i he => ?_,fun q path => ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · simp only [R,Fin.cons_zero]
        exact measurable_stageLaw_mass default u hu a
      · simp only [R,Fin.cons_succ]
        exact hPM (path 0) (Fin.tail path) j a
    · revert he
      refine Fin.cases ?_ (fun j => ?_) i
      · intro _
        simp only [R,Fin.cons_zero]
      · intro he
        have h0 := he 0 (Fin.succ_pos j)
        simp only [R,Fin.cons_succ,h0]
        exact hC (alt 0) q _ _ j (fun k hk => he k.succ (Fin.succ_lt_succ_iff.mpr hk))
    · have ht : Fin.cons (path 0) (Fin.tail path) = path := Fin.cons_self_tail path
      have hTail := hR (path 0) q (Fin.tail path)
      have hStart := stageLaw_regret_le_stageValue default (u q) (path 0)
      change _ ≤ stageValue (u q)
      unfold W at hTail
      rw [ht] at hTail
      rw [Fin.sum_univ_succ]
      simp only [R,Fin.cons_zero,Fin.cons_succ]
      have hh : V q path - (∑ i, stageCharge (P (path 0) q (Fin.tail path) i) (path i.succ)) ≤ u q (path 0) :=
        hTail
      linarith only [hh,hStart]

end LeanPapers.DirectSums.Risk
