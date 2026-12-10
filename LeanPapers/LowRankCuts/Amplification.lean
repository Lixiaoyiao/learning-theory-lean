import LeanPapers.LowRankCuts.Sampling

/-!
Amplification and the conditional union bound for a sequence of adaptively
chosen tests on independent sample pools.
-/

namespace LeanPapers.LowRankCuts

noncomputable section

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

omit [Fintype Ω] [Nonempty Ω] in
theorem indicator_or_le (p q : Ω → Prop) (x : Ω) :
    indicator (fun z => p z ∨ q z) x ≤ indicator p x + indicator q x := by
  classical
  by_cases hp : p x <;> by_cases hq : q x <;> norm_num [indicator, hp, hq]

omit [Nonempty Ω] in
theorem eventMass_or_le (p q : Ω → Prop) :
    eventMass (fun z => p z ∨ q z) ≤ eventMass p + eventMass q := by
  unfold eventMass
  rw [← average_add]
  exact average_mono (indicator_or_le p q)

omit [Nonempty Ω] in
theorem eventMass_nonneg (p : Ω → Prop) : 0 ≤ eventMass p := by
  classical
  apply average_nonneg
  intro x
  unfold indicator
  split_ifs <;> norm_num

def failureCount (bad : Ω → Prop) : (b : ℕ) → Samples Ω b → ℕ := by
  classical
  exact fun b =>
    match b with
    | 0 => fun _ => 0
    | k + 1 => fun z => (if bad z.1 then 1 else 0) + failureCount bad k z.2

theorem failure_moment (bad : Ω → Prop) (b : ℕ) :
    average (fun z => (4 : ℝ) ^ failureCount bad b z) = (1 + 3 * eventMass bad) ^ b := by
  classical
  induction b with
  | zero => simp [failureCount, average_const]
  | succ k ih =>
    let cap (x : Ω) : ℝ := (4 : ℝ) ^ (if bad x then (1 : ℕ) else 0)
    have hc : cap = fun x => 1 + 3 * indicator bad x := by
      funext x
      by_cases h : bad x <;> norm_num [cap, indicator, h]
    have factor (z : Ω × Samples Ω k) :
        (4 : ℝ) ^ failureCount bad (k + 1) z =
          cap z.1 * (4 : ℝ) ^ failureCount bad k z.2 := by
      change (4 : ℝ) ^ ((if bad z.1 then 1 else 0) + failureCount bad k z.2) = _
      rw [pow_add]
    change average (fun z : Ω × Samples Ω k => (4 : ℝ) ^ failureCount bad (k + 1) z) = _
    simp_rw [factor]
    rw [average_prod_mul cap (fun z => (4 : ℝ) ^ failureCount bad k z), ih, hc, average_add,
      average_const, average_const_mul, pow_succ]
    exact mul_comm _ _

theorem majority_failure_bound (bad : Ω → Prop) (b : ℕ)
    (h : eventMass bad ≤ 1 / 16) :
    eventMass (fun z => b ≤ 2 * failureCount bad b z) ≤ (19 / 32 : ℝ) ^ b := by
  have hpos : 0 < (2 : ℝ) ^ b := by positivity
  have hbound :
      eventMass (fun z => b ≤ 2 * failureCount bad b z) * (2 : ℝ) ^ b ≤
        average (fun z => (4 : ℝ) ^ failureCount bad b z) := by
    unfold eventMass
    rw [← average_mul_const]
    apply average_mono
    intro z
    classical
    unfold indicator
    by_cases hb : b ≤ 2 * failureCount bad b z
    · rw [if_pos hb, one_mul]
      calc
        (2 : ℝ) ^ b ≤ (2 : ℝ) ^ (2 * failureCount bad b z) :=
          pow_le_pow_right₀ (by norm_num) hb
        _ = _ := by rw [pow_mul]; norm_num
    · rw [if_neg hb, zero_mul]
      positivity
  rw [failure_moment] at hbound
  refine ((le_div_iff₀ hpos).mpr hbound).trans ?_
  rw [← div_pow]
  apply pow_le_pow_left₀
  · have h₀ := eventMass_nonneg bad
    positivity
  · linarith

theorem covariance_block_majority_bound (f : Ω → ℝ) (hf : l2Sq f ≤ 1)
    {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) (hsize : 64 / t ^ 2 ≤ (m : ℝ))
    (b : ℕ) :
    eventMass (fun z => b ≤ 2 * failureCount
      (fun samples => t / 2 < |sampleMean f m samples - average f|) b z) ≤ (19 / 32 : ℝ) ^ b :=
  majority_failure_bound _ b (block_mean_failure_bound f hf hm ht hsize)

def anyAdaptiveFailure {State : Type*}
    (step : State → Ω → State) (bad : State → Ω → Prop) :
    (rounds : ℕ) → State → Samples Ω rounds → Prop
  | 0, _, _ => False
  | i + 1, s, z => bad s z.1 ∨ anyAdaptiveFailure step bad i (step s z.1) z.2

theorem adaptive_failure_le {State : Type*}
    (step : State → Ω → State) (bad : State → Ω → Prop)
    {δ : ℝ} (hbad : ∀ s, eventMass (bad s) ≤ δ) (rounds : ℕ) (s : State) :
    eventMass (anyAdaptiveFailure step bad rounds s) ≤ (rounds : ℝ) * δ := by
  classical
  induction rounds generalizing s with
  | zero =>
    have h : indicator (fun _ : Samples Ω 0 => False) = fun _ => 0 := by
      funext z
      simp [indicator]
    simp [eventMass, anyAdaptiveFailure, h, average_const]
  | succ j ih =>
    change eventMass (fun z : Ω × Samples Ω j =>
      bad s z.1 ∨ anyAdaptiveFailure step bad j (step s z.1) z.2) ≤ _
    unfold eventMass
    rw [average_prod]
    have h : (fun x => average (fun y => indicator (fun z : Ω × Samples Ω j =>
      bad s z.1 ∨ anyAdaptiveFailure step bad j (step s z.1) z.2) (x, y))) ≤
        fun x => indicator (bad s) x + (j : ℝ) * δ := by
      intro x
      let p : Samples Ω j → Prop := fun _ => bad s x
      let q := anyAdaptiveFailure step bad j (step s x)
      have h₁ : eventMass p = indicator (bad s) x := by
        unfold eventMass indicator
        exact average_const (Ω := Samples Ω j) (if bad s x then 1 else 0)
      change eventMass (fun y => p y ∨ q y) ≤ _
      calc
        _ ≤ eventMass p + eventMass q := eventMass_or_le _ _
        _ ≤ _ := by rw [h₁]; exact add_le_add_right (ih (step s x)) _
    refine (average_mono h).trans ?_
    rw [average_add, average_const]
    change eventMass (bad s) + (j : ℝ) * δ ≤ _
    push_cast
    linarith [hbad s]

end

end LeanPapers.LowRankCuts
