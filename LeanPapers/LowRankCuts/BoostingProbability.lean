import LeanPapers.LowRankCuts.RandomizedBoosting

/-! Probability guarantees for the adaptive validation loop in Appendix A.2. -/

namespace LeanPapers.LowRankCuts

noncomputable section

theorem eventMass_mono {X : Type*} [Fintype X] {p q : X → Prop} (h : ∀ x, p x → q x) :
    eventMass p ≤ eventMass q := by
  classical
  apply average_mono
  intro x
  by_cases hp : p x
  · simp [indicator, hp, h x hp]
  · by_cases hq : q x <;> simp [indicator, hp, hq]

theorem eventMass_not {X : Type*} [Fintype X] [Nonempty X] (p : X → Prop) :
    eventMass (fun x => ¬p x) = 1 - eventMass p := by
  classical
  have h : indicator (fun x => ¬p x) = fun x => 1 - indicator p x := by
    funext x
    by_cases hp : p x <;> simp [indicator, hp]
  simp only [eventMass, h, average_sub, average_const]

theorem eventMass_prod_condition {X Y : Type*} [Fintype X] [Fintype Y] (p : X × Y → Prop) :
    eventMass p = average (fun x => eventMass (fun y => p (x, y))) := by
  unfold eventMass
  rw [average_prod]
  rfl

theorem eventMass_list_exists_le {X A : Type*} [Fintype X] [Nonempty X]
    (p : A → X → Prop) (choices : List A) {b : ℝ} (h : ∀ a ∈ choices, eventMass (p a) ≤ b) :
    eventMass (fun x => ∃ a ∈ choices, p a x) ≤ (choices.length : ℝ) * b := by
  induction choices with
  | nil =>
    have hzero : indicator (fun x => ∃ a ∈ ([] : List A), p a x) = fun _ => 0 := by
      funext x
      simp [indicator]
    unfold eventMass
    rw [hzero, average_const]
    norm_num
  | cons a tail ih =>
    have hEq : (fun x => ∃ u ∈ a :: tail, p u x) =
        fun x => p a x ∨ ∃ u ∈ tail, p u x := by
      funext x
      simp [List.mem_cons]
    rw [hEq]
    have h₁ := h a List.mem_cons_self
    have h₂ := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    have h₃ := eventMass_or_le (p a) (fun x => ∃ u ∈ tail, p u x)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

theorem eventMass_all_sampleValues {X A : Type*} [Fintype X] [Nonempty X]
    (v : X → A) (p : A → Prop) (n : ℕ) :
    eventMass (fun z => ∀ a ∈ sampleValues v n z, p a) =
      eventMass (fun x => p (v x)) ^ n := by
  classical
  induction n with
  | zero =>
    have h : indicator (fun z => ∀ a ∈ sampleValues v 0 z, p a) = fun _ => 1 := by
      funext z
      simp [sampleValues, indicator]
    simp [eventMass, h, average_const]
  | succ j ih =>
    change eventMass (fun z : X × Samples X j => ∀ a ∈ v z.1 :: sampleValues v j z.2, p a) = _
    unfold eventMass at ih ⊢
    have he : indicator (fun z : X × Samples X j => ∀ a ∈ v z.1 :: sampleValues v j z.2, p a) =
        fun z => indicator (fun x => p (v x)) z.1 *
          indicator (fun y => ∀ a ∈ sampleValues v j y, p a) z.2 := by
      funext z
      by_cases h₁ : p (v z.1) <;> by_cases h₂ : ∀ a ∈ sampleValues v j z.2, p a <;>
        simp [indicator, h₁, h₂]
    rw [he, average_prod_mul (indicator (fun x => p (v x))) _, ih, pow_succ, mul_comm]

theorem bounded_product_secondMoment {X : Type*} [Fintype X] [Nonempty X]
    {g h : X → ℝ} (hg : IsBounded g) (hh : IsBounded h) :
    l2Sq (fun z => g z * h z) ≤ 1 := by
  unfold l2Sq
  rw [← average_const (Ω := X) (1 : ℝ)]
  apply average_mono
  intro z
  have h : |g z * h z| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (hg z) (hh z) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2

variable {Ω Seed : Type*} [Fintype Ω] [Nonempty Ω] [Fintype Seed] [Nonempty Seed]

theorem boostRound_failure_bound (cfg : BoostParameters) (weak : WeakSearch Ω Seed)
    (hbound : ∀ g ω, IsBounded g → IsBounded (weak g ω))
    (C : Set (Ω → ℝ)) (f : Ω → ℝ) (hf : IsBounded f) {γ β : ℝ}
    (hsearch : ∀ g, IsBounded g → (∃ c ∈ C, γ ≤ correlation g c) →
      eventMass (fun ω => correlation g (weak g ω) < β) ≤ 1 / 4)
    (hη : 0 < cfg.step) (hm : 0 < cfg.blockSize) (hb : 0 < cfg.blocks)
    (hsize : 64 / (cfg.step / 2) ^ 2 ≤ (cfg.blockSize : ℝ)) (s : BoostState Ω) :
    eventMass (boostRoundFails cfg weak C γ β f s) ≤
      (1 / 4 : ℝ) ^ cfg.weakCalls + (cfg.weakCalls + 1 : ℝ) * (19 / 32 : ℝ) ^ cfg.blocks := by
  let a := evaluateScore cfg.step s.program
  let g := residual f a
  have hg : IsBounded g := residual_bounded hf (evaluateScore_bounded _ _)
  have hsearchMass :
      eventMass (fun d : BoostRound Ω Seed cfg => boostSearchFails cfg weak C γ β f s d.1) ≤
        (1 / 4 : ℝ) ^ cfg.weakCalls := by
    rw [eventMass_prod_condition]
    have he : (fun z : Samples Seed cfg.weakCalls =>
        eventMass (fun _ : Samples (Samples Ω cfg.blockSize) cfg.blocks =>
          boostSearchFails cfg weak C γ β f s z)) = fun z =>
        indicator (boostSearchFails cfg weak C γ β f s) z := by
      funext z
      exact average_const (Ω := Samples (Samples Ω cfg.blockSize) cfg.blocks) _
    rw [he]
    change eventMass (boostSearchFails cfg weak C γ β f s) ≤ _
    by_cases h : ∃ c ∈ C, γ ≤ correlation g c
    · have heq : boostSearchFails cfg weak C γ β f s =
          fun z => ∀ dir ∈ sampleValues (weak g) cfg.weakCalls z, correlation g dir < β := by
        funext z
        change ((∃ c ∈ C, γ ≤ correlation g c) ∧
          (∀ dir ∈ sampleValues (weak g) cfg.weakCalls z, correlation g dir < β)) = _
        simp [h]
      rw [heq, eventMass_all_sampleValues]
      exact pow_le_pow_left₀ (eventMass_nonneg _) (hsearch g hg h) _
    · have heq : indicator (boostSearchFails cfg weak C γ β f s) = fun _ => 0 := by
        funext z
        unfold indicator
        rw [if_neg (fun hz => h hz.1)]
      unfold eventMass
      rw [heq, average_const]
      positivity
  have hvalMass : eventMass (boostValidationFails cfg weak f s) ≤
      (cfg.weakCalls + 1 : ℝ) * (19 / 32 : ℝ) ^ cfg.blocks := by
    rw [eventMass_prod_condition]
    rw [← average_const (Ω := Samples Seed cfg.weakCalls)
      ((cfg.weakCalls + 1 : ℝ) * (19 / 32 : ℝ) ^ cfg.blocks)]
    apply average_mono
    intro seeds
    let L := boostCandidates cfg weak g seeds
    let bad (h : ScoreMove Ω) (pool : Samples (Samples Ω cfg.blockSize) cfg.blocks) :=
      cfg.step / 4 < |boostEstimate cfg g a pool h - correlation g (h.direction a)|
    change eventMass (fun pool => ∃ h ∈ L, bad h pool) ≤ _
    have hval (h : ScoreMove Ω) (hh : h ∈ L) :
        eventMass (bad h) ≤ (19 / 32 : ℝ) ^ cfg.blocks := by
      have hbnd := boostCandidate_bounded cfg weak hbound g a hg seeds hh
      have hv := medianOfMeans_failure (fun z => g z * h.direction a z)
        (bounded_product_secondMoment hg hbnd) hm hb (show 0 < cfg.step / 2 by positivity) hsize
      have ht : cfg.step / 2 / 2 = cfg.step / 4 := by ring
      rw [ht] at hv
      exact hv
    have hh := eventMass_list_exists_le bad L hval
    simpa [L, boostCandidates_length] using hh
  refine (eventMass_or_le (fun d : BoostRound Ω Seed cfg =>
    boostSearchFails cfg weak C γ β f s d.1) (boostValidationFails cfg weak f s)).trans ?_
  exact add_le_add hsearchMass hvalMass

/-- The actual validation and boosting loop succeeds with probability at least
two thirds, given a weak search with the stated per-call promise. -/
theorem boostPredict_success (cfg : BoostParameters) (weak : WeakSearch Ω Seed)
    (hbound : ∀ g ω, IsBounded g → IsBounded (weak g ω))
    (C : Set (Ω → ℝ)) (hC : ∀ c ∈ C, IsBounded c) (f : Ω → ℝ) (hf : IsBounded f)
    {γ β : ℝ}
    (hsearch : ∀ g, IsBounded g → (∃ c ∈ C, γ ≤ correlation g c) →
      eventMass (fun ω => correlation g (weak g ω) < β) ≤ 1 / 4)
    (hη : 0 < cfg.step) (hηγ : 9 * cfg.step / 4 ≤ γ) (hηβ : 9 * cfg.step / 4 ≤ β)
    (hm : 0 < cfg.blockSize) (hb : 0 < cfg.blocks)
    (hsize : 64 / (cfg.step / 2) ^ 2 ≤ (cfg.blockSize : ℝ))
    (rounds : ℕ) (hr : 4 / cfg.step ^ 2 < (rounds : ℝ))
    (budget : (rounds : ℝ) *
      ((1 / 4 : ℝ) ^ cfg.weakCalls + (cfg.weakCalls + 1 : ℝ) * (19 / 32 : ℝ) ^ cfg.blocks) ≤ 1 / 3) :
    2 / 3 ≤ eventMass (fun z => ∀ c ∈ C,
      signedError f (boostPredict cfg weak f rounds z) ≤ signedError f c + 2 * γ) := by
  let bad := anyAdaptiveFailure (boostStep cfg weak f) (boostRoundFails cfg weak C γ β f)
    rounds ⟨[], false⟩
  have hp := (adaptive_failure_le (boostStep cfg weak f) (boostRoundFails cfg weak C γ β f)
    (boostRound_failure_bound cfg weak hbound C f hf hsearch hη hm hb hsize) rounds ⟨[], false⟩).trans budget
  have hg := eventMass_mono (p := fun z => ¬bad z) (fun z hz =>
    boostPredict_correct_of_good cfg weak hbound C hC f hf hη hηγ hηβ rounds hr z hz)
  change eventMass bad ≤ _ at hp
  rw [eventMass_not] at hg
  linarith

end

end LeanPapers.LowRankCuts
