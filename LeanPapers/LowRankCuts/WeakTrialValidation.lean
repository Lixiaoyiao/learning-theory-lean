import LeanPapers.LowRankCuts.RationalSampling
import LeanPapers.LowRankCuts.EnergySampling

/-! Independent candidate trials and a fresh median-of-means validation pool. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators
open LeanPapers.DirectSums.Risk (Law)

def rationalTrialEstimate {Ω : Type*} (g h : Ω → ℚ) (m b : ℕ)
    (pool : Samples (Samples Ω m) b) : ℚ :=
  rationalMedianOfMeans (fun x => g x * h x) m b pool

def rationalTrialChoice {Ω Seed : Type*} (weak : Seed → Ω → ℚ) (g : Ω → ℚ)
    (γ : ℚ) (a m b : ℕ) (trials : Samples Seed a) (pool : Samples (Samples Ω m) b) :
    Option (Ω → ℚ) :=
  (sampleValues weak a trials).find? (fun h => decide (3 * γ / 4 ≤ rationalTrialEstimate g h m b pool))

def rationalValidatedTrials {Ω Seed : Type*} (weak : Seed → Ω → ℚ) (g : Ω → ℚ)
    (γ : ℚ) (a m b : ℕ) (trials : Samples Seed a) (pool : Samples (Samples Ω m) b) : Ω → ℚ :=
  (rationalTrialChoice weak g γ a m b trials pool).getD (fun _ => 0)

private theorem sampleValues_exists_seed {Ω Seed : Type*} (weak : Seed → Ω → ℚ) (a : ℕ)
    (trials : Samples Seed a) {h : Ω → ℚ} (hh : h ∈ sampleValues weak a trials) :
    ∃ seed, weak seed = h := by
  induction a with
  | zero => simp [sampleValues] at hh
  | succ n ih =>
    change h ∈ weak trials.1 :: sampleValues weak n trials.2 at hh
    rcases List.mem_cons.mp hh with he | he
    · exact ⟨trials.1, he.symm⟩
    · exact ih trials.2 he

theorem rationalValidatedTrials_bounded {Ω Seed : Type*} (weak : Seed → Ω → ℚ) (g : Ω → ℚ)
    (γ : ℚ) (a m b : ℕ) (trials : Samples Seed a) (pool : Samples (Samples Ω m) b)
    (hweak : ∀ s, IsBounded (realCast (weak s))) :
    IsBounded (realCast (rationalValidatedTrials weak g γ a m b trials pool)) := by
  cases hs : rationalTrialChoice weak g γ a m b trials pool with
  | none => intro x; norm_num [rationalValidatedTrials, hs]
  | some c =>
    have hmem : c ∈ sampleValues weak a trials := List.mem_of_find?_eq_some hs
    obtain ⟨s, rfl⟩ := sampleValues_exists_seed weak a trials hmem
    simpa only [rationalValidatedTrials, hs, Option.getD_some] using hweak s

noncomputable section

variable {Ω Seed : Type*} [Fintype Ω] [Nonempty Ω]

def trialHasEdge (g : Ω → ℚ) (γ : ℚ) (h : Ω → ℚ) : Prop :=
  (γ : ℝ) ≤ correlation (realCast g) (realCast h)

def trialBadValidation (g : Ω → ℚ) (γ : ℚ) (m b : ℕ)
    (h : Ω → ℚ) (pool : Samples (Samples Ω m) b) : Prop :=
  (γ : ℝ) / 4 < |(rationalTrialEstimate g h m b pool : ℝ) - correlation (realCast g) (realCast h)|

omit [Nonempty Ω] in
theorem validatedTrial_correlation_of_good (weak : Seed → Ω → ℚ) (g : Ω → ℚ)
    (γ : ℚ) (a m b : ℕ) (trials : Samples Seed a) (pool : Samples (Samples Ω m) b)
    (hedge : ∃ h ∈ sampleValues weak a trials, trialHasEdge g γ h)
    (hvalid : ∀ h ∈ sampleValues weak a trials, ¬ trialBadValidation g γ m b h pool) :
    (γ : ℝ) / 2 ≤ correlation (realCast g)
      (realCast (rationalValidatedTrials weak g γ a m b trials pool)) := by
  let accepted (h : Ω → ℚ) := decide (3 * γ / 4 ≤ rationalTrialEstimate g h m b pool)
  have he (h) (hh : h ∈ sampleValues weak a trials) :
      |(rationalTrialEstimate g h m b pool : ℝ) - correlation (realCast g) (realCast h)| ≤ (γ : ℝ) / 4 :=
    le_of_not_gt (hvalid h hh)
  have hthreshold : ((3 * γ / 4 : ℚ) : ℝ) = 3 * (γ : ℝ) / 4 := by push_cast; rfl
  cases hs : rationalTrialChoice weak g γ a m b trials pool with
  | none =>
    obtain ⟨h, hh, heh⟩ := hedge
    have hreal : 3 * (γ : ℝ) / 4 ≤ (rationalTrialEstimate g h m b pool : ℝ) := by
      have hlow := (abs_le.mp (he h hh)).1
      unfold trialHasEdge at heh
      linarith
    have hr : 3 * γ / 4 ≤ rationalTrialEstimate g h m b pool := by
      rw [← hthreshold] at hreal
      exact_mod_cast hreal
    have hnone : (sampleValues weak a trials).find? accepted = none := hs
    exact False.elim ((List.find?_eq_none.mp hnone h hh) (decide_eq_true hr))
  | some h =>
    have hsome : (sampleValues weak a trials).find? accepted = some h := hs
    have htest : accepted h = true := List.find?_some hsome
    have hpass : 3 * γ / 4 ≤ rationalTrialEstimate g h m b pool := of_decide_eq_true htest
    have hreal : ((3 * γ / 4 : ℚ) : ℝ) ≤ (rationalTrialEstimate g h m b pool : ℝ) := by exact_mod_cast hpass
    rw [hthreshold] at hreal
    have hhi := (abs_le.mp (he h (List.mem_of_find?_eq_some hsome))).2
    simp only [rationalValidatedTrials, hs, Option.getD_some]
    linarith

theorem rationalTrialEstimate_bad_le (g h : Ω → ℚ) (γ : ℚ) (hγ : 0 < (γ : ℝ))
    (hg : IsBounded (realCast g)) (hh : IsBounded (realCast h))
    {m b : ℕ} (hm : 0 < m) (hb : 0 < b) (hsize : 64 / ((γ : ℝ) / 2) ^ 2 ≤ (m : ℝ)) :
    eventMass (trialBadValidation g γ m b h) ≤ (19 / 32 : ℝ) ^ b := by
  let f (x : Ω) := realCast g x * realCast h x
  have hl : l2Sq f ≤ 1 := by
    unfold l2Sq
    rw [← average_const (Ω := Ω) (1 : ℝ)]
    apply average_mono
    intro x
    have hc : |f x| ≤ 1 := by
      unfold f
      rw [abs_mul, ← one_mul (1 : ℝ)]
      exact mul_le_mul (hg x) (hh x) (abs_nonneg _) zero_le_one
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hc 2
  have H := medianOfMeans_failure f hl hm hb (show 0 < (γ : ℝ) / 2 by positivity) hsize
  apply (eventMass_mono ?_).trans H
  intro pool he
  unfold trialBadValidation rationalTrialEstimate at he
  rw [rationalMedianOfMeans_cast] at he
  have hf : realCast (fun x => g x * h x) = f := by funext x; simp [f]
  rw [hf] at he
  change (γ : ℝ) / 2 / 2 < |medianOfMeans f m b pool - correlation (realCast g) (realCast h)|
  rw [div_div]
  norm_num
  exact he

private theorem list_eventMass_union_le {X Y : Type*} [Fintype Y]
    (xs : List X) (P : X → Y → Prop) (δ : ℝ)
    (h : ∀ x ∈ xs, eventMass (P x) ≤ δ) :
    eventMass (fun y => ∃ x ∈ xs, P x y) ≤ (xs.length : ℝ) * δ := by
  classical
  induction xs with
  | nil =>
    have he : indicator (fun y : Y => ∃ x ∈ ([] : List X), P x y) = fun _ => 0 := by
      funext y
      simp [indicator]
    unfold eventMass
    rw [he]
    simp [average]
  | cons x xs ih =>
    have he (y : Y) : (∃ z ∈ x :: xs, P z y) ↔ P x y ∨ ∃ z ∈ xs, P z y := by
      constructor
      · rintro ⟨z, hz, hp⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · exact Or.inl hp
        · exact Or.inr ⟨z, hz, hp⟩
      · rintro (hp | ⟨z, hz, hp⟩)
        · exact ⟨x, List.mem_cons_self, hp⟩
        · exact ⟨z, List.mem_cons_of_mem _ hz, hp⟩
    calc
      _ ≤ eventMass (P x) + eventMass (fun y => ∃ z ∈ xs, P z y) :=
        (eventMass_mono fun y hy => (he y).mp hy).trans (eventMass_or_le _ _)
      _ ≤ δ + (xs.length : ℝ) * δ := add_le_add (h x List.mem_cons_self)
        (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)))
      _ = _ := by simp; ring

def trialUniformLaw (X : Type*) [Fintype X] [Nonempty X] : Law X where
  mass := fun _ => (Fintype.card X : ℝ)⁻¹
  mass_nonneg _ := by positivity
  sum_mass := by
    have h : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [h]

private theorem trialUniform_expect {X : Type*} [Fintype X] [Nonempty X] (f : X → ℝ) :
    (trialUniformLaw X).expect f = average f := by
  simp only [trialUniformLaw, Law.expect, average, Finset.mul_sum]

private theorem trialLaw_product_expect {X Y : Type*} [Fintype X] [Fintype Y] (p : Law X) (q : Law Y)
    (f : X × Y → ℝ) :
    (p.prod q).expect f = p.expect (fun x => q.expect (fun y => f (x, y))) := by
  simp only [Law.expect, Law.prod, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

theorem independentTrialFailure_exact {Seed : Type*} [Fintype Seed] (p : Law Seed)
    {X : Type*} (weak : Seed → X) (Good : X → Prop) (a : ℕ) :
    (sampleLaw p a).expect (indicator (fun z => ¬ ∃ h ∈ sampleValues weak a z, Good h)) =
      (p.expect (indicator (fun s => ¬ Good (weak s)))) ^ a := by
  classical
  induction a with
  | zero => simp [sampleValues, sampleLaw, indicator]
  | succ a ih =>
    let P (s : Seed) := ¬ Good (weak s)
    let Q (z : Samples Seed a) := ¬ ∃ h ∈ sampleValues weak a z, Good h
    have hf (s : Seed) (z : Samples Seed a) :
        indicator (fun z : Seed × Samples Seed a =>
          ¬ ∃ h ∈ sampleValues weak (a + 1) z, Good h) (s, z) = indicator P s * indicator Q z := by
      have h : (¬ ∃ h ∈ sampleValues weak (a + 1) (s, z), Good h) ↔ P s ∧ Q z := by
        change (¬ ∃ h ∈ weak s :: sampleValues weak a z, Good h) ↔ _
        simp [P, Q]
      unfold indicator
      dsimp only
      by_cases h₁ : P s <;> by_cases h₂ : Q z <;> simp [h, h₁, h₂]
    change (p.prod (sampleLaw p a)).expect (indicator _) = _
    rw [trialLaw_product_expect]
    have hsplit (s : Seed) :
        (sampleLaw p a).expect (fun y => indicator (fun z : Seed × Samples Seed a =>
          ¬ ∃ h ∈ sampleValues weak (a + 1) z, Good h) (s, y)) =
        indicator P s * (sampleLaw p a).expect (indicator Q) := by
      simp_rw [hf]
      simp only [Law.expect, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring
    have hexpect :
      p.expect (fun s => (sampleLaw p a).expect (fun y =>
        indicator (fun z : Seed × Samples Seed a =>
          ¬ ∃ h ∈ sampleValues weak (a + 1) z, Good h) (s, y))) =
        p.expect (fun s => indicator P s * (sampleLaw p a).expect (indicator Q)) :=
      congrArg p.expect (funext hsplit)
    calc
      _ = p.expect (fun s => indicator P s * (sampleLaw p a).expect (indicator Q)) := hexpect
      _ = p.expect (indicator P) * (sampleLaw p a).expect (indicator Q) := by
        simp only [Law.expect, ← mul_assoc, Finset.sum_mul]
      _ = _ := by
        rw [show (sampleLaw p a).expect (indicator Q) = (p.expect (indicator P)) ^ a from ih, pow_succ]
        exact mul_comm _ _

variable [Fintype Seed]

/-- B.6 validation. The trial law may be biased, and the independent
validation pool is uniform. The output is a bounded standalone score. -/
theorem rationalValidatedTrials_failure_le (p : Law Seed) (weak : Seed → Ω → ℚ)
    (g : Ω → ℚ) (γ : ℚ) (hγ : 0 < (γ : ℝ))
    (hg : IsBounded (realCast g)) (hweak : ∀ seed, IsBounded (realCast (weak seed)))
    {σ : ℝ}
    (htrial : p.expect (indicator (fun s => ¬ trialHasEdge g γ (weak s))) ≤ 1 - σ)
    (a : ℕ) {m b : ℕ} (hm : 0 < m) (hb : 0 < b)
    (hsize : 64 / ((γ : ℝ) / 2) ^ 2 ≤ (m : ℝ)) :
    let validation := trialUniformLaw (Samples (Samples Ω m) b)
    ((sampleLaw p a).prod validation).expect (indicator (fun z =>
      correlation (realCast g) (realCast (rationalValidatedTrials weak g γ a m b z.1 z.2)) <
        (γ : ℝ) / 2)) ≤ (1 - σ) ^ a + (a : ℝ) * (19 / 32 : ℝ) ^ b := by
  let A (z : Samples Seed a) := ¬ ∃ h ∈ sampleValues weak a z, trialHasEdge g γ h
  let Q (z : Samples Seed a) (pool : Samples (Samples Ω m) b) :=
    ∃ h ∈ sampleValues weak a z, trialBadValidation g γ m b h pool
  let validation := trialUniformLaw (Samples (Samples Ω m) b)
  let μ := sampleLaw p a
  let δ := (a : ℝ) * (19 / 32 : ℝ) ^ b
  have hQ (z : Samples Seed a) : eventMass (Q z) ≤ δ := by
    have hh := list_eventMass_union_le (sampleValues weak a z) (trialBadValidation g γ m b) _
      (fun h hm' => by
        obtain ⟨s, rfl⟩ := sampleValues_exists_seed weak a z hm'
        exact rationalTrialEstimate_bad_le g _ γ hγ hg (hweak s) hm hb hsize)
    simpa only [Q, δ, sampleValues_length] using hh
  have hbad (z : Samples Seed a) (pool : Samples (Samples Ω m) b)
      (h : correlation (realCast g) (realCast (rationalValidatedTrials weak g γ a m b z pool)) < (γ : ℝ) / 2) :
      A z ∨ Q z pool := by
    classical
    by_contra hn
    have ha : ∃ h ∈ sampleValues weak a z, trialHasEdge g γ h := Classical.byContradiction (not_or.mp hn).1
    exact (not_lt_of_ge (validatedTrial_correlation_of_good weak g γ a m b z pool ha
      (fun c hc hbad => (not_or.mp hn).2 ⟨c, hc, hbad⟩))) h
  have hA : μ.expect (indicator A) ≤ (1 - σ) ^ a := by
    rw [show μ.expect (indicator A) =
      (p.expect (indicator (fun s => ¬ trialHasEdge g γ (weak s)))) ^ a from independentTrialFailure_exact
        p weak (trialHasEdge g γ) a]
    exact pow_le_pow_left₀ (p.expect_nonneg _ (fun _ => by unfold indicator; split <;> norm_num)) htrial _
  have hcond (z : Samples Seed a) :
      eventMass (fun pool => correlation (realCast g)
        (realCast (rationalValidatedTrials weak g γ a m b z pool)) < (γ : ℝ) / 2) ≤ indicator A z + δ := by
    refine (eventMass_mono (hbad z)).trans ((eventMass_or_le (fun _ => A z) (Q z)).trans ?_)
    have he : eventMass (fun _ : Samples (Samples Ω m) b => A z) = indicator A z := by
      unfold eventMass indicator
      exact average_const _
    rw [he]
    exact add_le_add_right (hQ z) _
  change (μ.prod validation).expect (indicator (fun z =>
    correlation (realCast g) (realCast (rationalValidatedTrials weak g γ a m b z.1 z.2)) <
      (γ : ℝ) / 2)) ≤ _
  rw [trialLaw_product_expect]
  calc
    _ ≤ μ.expect (fun z => indicator A z + δ) := by
      apply μ.expect_mono
      intro z
      change validation.expect (indicator (fun pool => correlation (realCast g)
        (realCast (rationalValidatedTrials weak g γ a m b z pool)) < (γ : ℝ) / 2)) ≤
          indicator A z + δ
      rw [trialUniform_expect]
      exact hcond z
    _ = μ.expect (indicator A) + δ := by
      simp only [Law.expect, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, μ.sum_mass, one_mul]
    _ ≤ _ := add_le_add_left hA _

/-- A shared validation pool needs only logarithmically many blocks. -/
def validationBlockCount (a : ℕ) : ℕ := 2 * (a.log2 + 4)

theorem validationBlockCount_bound (a : ℕ) :
    (a : ℝ) * (19 / 32 : ℝ) ^ validationBlockCount a ≤ 1 / 8 := by
  by_cases ha : a = 0
  · simp [ha]
  have hlt : a < 2 ^ (a.log2 + 1) :=
    (Nat.log2_lt ha).mp (Nat.lt_succ_self _)
  have hc : (a : ℝ) ≤ 2 ^ (a.log2 + 1) := by exact_mod_cast hlt.le
  have hsq : (19 / 32 : ℝ) ^ 2 ≤ 1 / 2 := by norm_num
  unfold validationBlockCount
  rw [pow_mul]
  calc
    _ ≤ (2 : ℝ) ^ (a.log2 + 1) * (1 / 2 : ℝ) ^ (a.log2 + 4) :=
      mul_le_mul hc (pow_le_pow_left₀ (by positivity) hsq _) (by positivity) (by positivity)
    _ = 1 / 8 := by
      rw [pow_add, pow_add, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, inv_pow]
      have hn : (2 : ℝ) ^ a.log2 ≠ 0 := by positivity
      norm_num
      field_simp
      ring

theorem trialCount_bound (a : ℕ) (σ : ℝ) (hσ : 0 ≤ σ) (hσ' : σ ≤ 1)
    (ha : 7 ≤ (a : ℝ) * σ) : (1 - σ) ^ a ≤ 1 / 8 := by
  have hnonneg : 0 ≤ 1 - σ := sub_nonneg.mpr hσ'
  have hle : 1 - σ ≤ (1 + σ)⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ (by positivity : 0 < 1 + σ)).mpr
    nlinarith [sq_nonneg σ]
  have hpow : (8 : ℝ) ≤ (1 + σ) ^ a :=
    (show (8 : ℝ) ≤ 1 + (a : ℝ) * σ by linarith).trans
      (one_add_mul_le_pow (show (-2 : ℝ) ≤ σ by linarith) a)
  calc
    _ ≤ ((1 + σ)⁻¹) ^ a := pow_le_pow_left₀ hnonneg hle _
    _ = ((1 + σ) ^ a)⁻¹ := inv_pow _ _
    _ ≤ 1 / 8 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) hpow

theorem rationalValidatedTrials_failure_quarter (p : Law Seed) (weak : Seed → Ω → ℚ)
    (g : Ω → ℚ) (γ : ℚ) (hγ : 0 < (γ : ℝ))
    (hg : IsBounded (realCast g)) (hweak : ∀ seed, IsBounded (realCast (weak seed)))
    {σ : ℝ} (hσ : 0 ≤ σ) (hσ' : σ ≤ 1)
    (htrial : p.expect (indicator (fun s => ¬ trialHasEdge g γ (weak s))) ≤ 1 - σ)
    (a : ℕ) (ha : 7 ≤ (a : ℝ) * σ) {m : ℕ} (hm : 0 < m)
    (hsize : 64 / ((γ : ℝ) / 2) ^ 2 ≤ (m : ℝ)) :
    let b := validationBlockCount a
    ((sampleLaw p a).prod (trialUniformLaw (Samples (Samples Ω m) b))).expect (indicator (fun z =>
      correlation (realCast g) (realCast (rationalValidatedTrials weak g γ a m b z.1 z.2)) <
        (γ : ℝ) / 2)) ≤ 1 / 4 := by
  have hb : 0 < validationBlockCount a := by unfold validationBlockCount; omega
  refine (rationalValidatedTrials_failure_le p weak g γ hγ hg hweak htrial a hm hb hsize).trans ?_
  linarith [trialCount_bound a σ hσ hσ' ha, validationBlockCount_bound a]

end
end LeanPapers.LowRankCuts
