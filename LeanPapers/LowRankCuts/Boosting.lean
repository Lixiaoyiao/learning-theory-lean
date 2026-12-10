import LeanPapers.LowRankCuts.WeakPrediction
import LeanPapers.LowRankCuts.Halfspaces

/-! Lemma A.2: bounded residual boosting on the event that weak directions are available. -/

namespace LeanPapers.LowRankCuts

noncomputable section

variable {Ω : Type*} [Fintype Ω]

def residual (f a : Ω → ℝ) : Ω → ℝ := fun z => (f z - a z) / 2

def squaredLoss (f a : Ω → ℝ) : ℝ := l2Sq (fun z => f z - a z)

def signCorrection (a : Ω → ℝ) : Ω → ℝ := fun z => -signed (a z)

def clippedUpdate (η : ℝ) (a h : Ω → ℝ) : Ω → ℝ := fun z => clip (a z + η * h z)

inductive ScoreMove (Ω : Type*)
  | weak (score : Ω → ℝ)
  | correctSign

def ScoreMove.direction (m : ScoreMove Ω) (a : Ω → ℝ) : Ω → ℝ :=
  match m with
  | .weak h => h
  | .correctSign => signCorrection a

/-- The program is stored newest instruction first. Evaluation uses only the stored scores. -/
def evaluateScore (η : ℝ) : List (ScoreMove Ω) → Ω → ℝ
  | [] => fun _ => 0
  | m :: earlier => let a := evaluateScore η earlier; clippedUpdate η a (m.direction a)

omit [Fintype Ω] in
theorem evaluateScore_bounded (η : ℝ) (p : List (ScoreMove Ω)) :
    IsBounded (evaluateScore η p) := by
  intro z
  cases p with
  | nil => norm_num [evaluateScore]
  | cons m p => exact abs_clip_le_one _

omit [Fintype Ω] in
theorem residual_bounded {f a : Ω → ℝ} (hf : IsBounded f) (ha : IsBounded a) :
    IsBounded (residual f a) := by
  intro z
  have h := add_le_add (hf z) (ha z)
  unfold residual
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  exact (abs_sub_le (f z) 0 (a z)).trans (by
    simp only [sub_zero, zero_sub, abs_neg]
    linarith)

theorem correlation_sub_eq_twice_residual (f a h : Ω → ℝ) :
    correlation f h - correlation a h = 2 * correlation (residual f a) h := by
  have heq : (fun z => (f z - a z) / 2 * h z) =
      (fun z => (f z * h z - a z * h z) * (2 : ℝ)⁻¹) := by
    funext z
    ring
  unfold correlation residual
  rw [heq, average_mul_const, average_sub]
  ring

omit [Fintype Ω] in
theorem signCorrection_bounded (a : Ω → ℝ) : IsBounded (signCorrection a) := by
  intro z
  simpa only [signCorrection, abs_neg] using
    (IsSigned.isBounded (signed_isSigned a) z)

theorem correlation_signCorrection (f a : Ω → ℝ) :
    2 * correlation (residual f a) (signCorrection a) =
      average (fun z => |a z|) - correlation f (signed ∘ a) := by
  rw [← correlation_sub_eq_twice_residual]
  have hneg : correlation f (signCorrection a) = - correlation f (signed ∘ a) := by
    simp only [correlation, signCorrection, mul_neg, average_neg, Function.comp_apply]
  have hself : correlation a (signCorrection a) = - average (fun z => |a z|) := by
    unfold correlation
    rw [← average_neg]
    congr 1
    funext z
    unfold signCorrection signed
    split_ifs with hz
    · rw [abs_of_nonneg hz]
      ring
    · rw [abs_of_neg (lt_of_not_ge hz)]
      ring
  rw [hneg, hself]
  ring

theorem excess_of_residual_certificate {f a c : Ω → ℝ} {γ : ℝ}
    (hc : IsBounded c) (hcmp : correlation (residual f a) c ≤ γ)
    (hcorr : correlation (residual f a) (signCorrection a) ≤ γ) :
    signedError f (signed ∘ a) ≤ signedError f c + 2 * γ := by
  have ha : correlation a c ≤ average (fun z => |a z|) := by
    apply average_mono
    intro z
    calc
      _ ≤ |a z * c z| := le_abs_self _
      _ = |a z| * |c z| := abs_mul _ _
      _ ≤ _ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hc z) (abs_nonneg (a z))
  have h₁ := correlation_sub_eq_twice_residual f a c
  have h₂ := correlation_signCorrection f a
  unfold signedError
  linarith

theorem squaredLoss_nonneg (f a : Ω → ℝ) : 0 ≤ squaredLoss f a :=
  l2Sq_nonneg _

theorem squaredLoss_zero_le_four [Nonempty Ω] {f : Ω → ℝ} (hf : IsBounded f) :
    squaredLoss f (fun _ => 0) ≤ 4 := by
  unfold squaredLoss l2Sq
  rw [← average_const (Ω := Ω) (4 : ℝ)]
  apply average_mono
  intro z
  have h : f z ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hf z) 2
  simp only [sub_zero]
  linarith

theorem squaredLoss_clippedUpdate [Nonempty Ω] {f a h : Ω → ℝ} {η : ℝ}
    (hf : IsBounded f) (hh : IsBounded h) (hη : 0 ≤ η)
    (hedge : η ≤ correlation (residual f a) h) :
    squaredLoss f (clippedUpdate η a h) ≤ squaredLoss f a - 3 * η ^ 2 := by
  have hclip : squaredLoss f (clippedUpdate η a h) ≤ l2Sq (fun z => f z - a z - η * h z) := by
    apply average_mono
    intro z
    have hc := abs_clip_sub_clip_le (f z) (a z + η * h z)
    rw [clip_of_abs_le_one (hf z), ← sub_sub] at hc
    have hs := pow_le_pow_left₀ (abs_nonneg _) hc 2
    simpa [sq_abs, clippedUpdate] using hs
  have hn : l2Sq h ≤ 1 := by
    unfold l2Sq
    rw [← average_const (Ω := Ω) (1 : ℝ)]
    apply average_mono
    intro z
    have hs := pow_le_pow_left₀ (abs_nonneg _) (hh z) 2
    simpa [sq_abs] using hs
  have hr : correlation (fun z => f z - a z) h = 2 * correlation (residual f a) h := by
    have heq : (fun z => (f z - a z) * h z) = (fun z => f z * h z - a z * h z) := by
      funext z
      ring
    unfold correlation
    rw [heq, average_sub]
    exact correlation_sub_eq_twice_residual f a h
  have hx := l2Sq_sub_scaled (fun z => f z - a z) h η
  rw [hr] at hx
  change _ = squaredLoss f a - _ + _ at hx
  rw [hx] at hclip
  have hmul := mul_le_mul_of_nonneg_left hedge (show 0 ≤ 4 * η by positivity)
  have hmul' := mul_le_mul_of_nonneg_left hn (sq_nonneg η)
  linarith

def HasWeakDirections (C : Set (Ω → ℝ)) (γ β : ℝ) : Prop :=
  ∀ g, IsBounded g → (∃ c ∈ C, γ ≤ correlation g c) →
    ∃ h, IsBounded h ∧ β ≤ correlation g h

/-- A uniformly valid weak-direction guarantee yields a bounded-length score program. -/
theorem bounded_residual_boosting [Nonempty Ω] {C : Set (Ω → ℝ)} {f : Ω → ℝ}
    (hf : IsBounded f) (hC : ∀ c ∈ C, IsBounded c)
    {γ β η : ℝ} (hη : 0 < η) (hηγ : η ≤ γ) (hηβ : η ≤ β)
    (hweak : HasWeakDirections C γ β) :
    ∃ p : List (ScoreMove Ω), p.length ≤ ⌈4 / η ^ 2⌉₊ + 1 ∧
      ∀ c ∈ C, signedError f (signed ∘ evaluateScore η p) ≤ signedError f c + 2 * γ := by
  let Good (p : List (ScoreMove Ω)) : Prop :=
    ∀ c ∈ C, signedError f (signed ∘ evaluateScore η p) ≤ signedError f c + 2 * γ
  have progress (m : ℕ) : ∃ p : List (ScoreMove Ω), p.length ≤ m ∧
      (Good p ∨ squaredLoss f (evaluateScore η p) ≤ 4 - (m : ℝ) * (3 * η ^ 2)) := by
    induction m with
    | zero =>
      refine ⟨[], by simp, Or.inr ?_⟩
      simpa [evaluateScore] using squaredLoss_zero_le_four hf
    | succ j ih =>
      obtain ⟨p, hp, hs⟩ := ih
      by_cases hstop : Good p
      · exact ⟨p, hp.trans (Nat.le_succ j), Or.inl hstop⟩
      have hl := hs.resolve_left hstop
      let a := evaluateScore η p
      let g := residual f a
      have hdir : ∃ m : ScoreMove Ω, IsBounded (m.direction a) ∧
          η ≤ correlation g (m.direction a) := by
        by_cases he : ∃ c ∈ C, γ ≤ correlation g c
        · obtain ⟨h, hb, hc⟩ := hweak g (residual_bounded hf (evaluateScore_bounded η p)) he
          exact ⟨.weak h, hb, hηβ.trans hc⟩
        · have hcorr : γ ≤ correlation g (signCorrection a) := by
            by_contra h
            apply hstop
            intro c hc
            have hcmp : correlation g c ≤ γ := by
              exact le_of_lt (lt_of_not_ge (fun hc' => he ⟨c, hc, hc'⟩))
            exact excess_of_residual_certificate (hC c hc) hcmp (le_of_lt (lt_of_not_ge h))
          exact ⟨.correctSign, signCorrection_bounded a, hηγ.trans hcorr⟩
      obtain ⟨m, hb, hc⟩ := hdir
      refine ⟨m :: p, by simpa using Nat.succ_le_succ hp, Or.inr ?_⟩
      have hu := squaredLoss_clippedUpdate hf hb hη.le hc
      change squaredLoss f (clippedUpdate η a (m.direction a)) ≤ _
      change squaredLoss f a ≤ _ at hl
      push_cast
      linarith
  let cap : ℕ := ⌈4 / η ^ 2⌉₊ + 1
  obtain ⟨p, hp, hg | hbad⟩ := progress cap
  · exact ⟨p, hp, hg⟩
  · have hcap : 4 / η ^ 2 < (cap : ℝ) := by
      have hc : 4 / η ^ 2 ≤ (↑⌈4 / η ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      dsimp [cap]
      push_cast
      linarith
    have hv := (div_lt_iff₀ (show 0 < η ^ 2 by positivity)).mp hcap
    have hnn := squaredLoss_nonneg f (evaluateScore η p)
    exfalso
    linarith

theorem validation_accepts_soundly {estimate actual η : ℝ}
    (hη : 0 ≤ η) (hacc : |estimate - actual| ≤ η / 4)
    (haccept : 2 * η ≤ estimate) : η ≤ actual := by
  linarith [(abs_le.mp hacc).2]

theorem validation_passes_strong_direction {estimate actual η : ℝ}
    (hacc : |estimate - actual| ≤ η / 4)
    (hstrong : 9 * η / 4 ≤ actual) : 2 * η ≤ estimate := by
  linarith [(abs_le.mp hacc).1]

theorem signedError_le_inf_add {C : Set (Ω → ℝ)} {f h : Ω → ℝ} {ε : ℝ}
    (hC : C.Nonempty) (hcmp : ∀ c ∈ C, signedError f h ≤ signedError f c + ε) :
    signedError f h ≤ sInf (signedError f '' C) + ε := by
  apply sub_le_iff_le_add.mp
  apply le_csInf (hC.image (signedError f))
  rintro _ ⟨c, hc, rfl⟩
  linarith [hcmp c hc]

/-- Successful weak searches at the supplied precision, for signed witnesses. -/
def LowRankWeakDirections {n : ℕ} (order : Equiv.Perm (Fin n)) (R : ℕ) (γ : ℝ) : Prop :=
  ∀ g : Cube (Fin n) → ℝ, IsBounded g →
    (∃ c : Cube (Fin n) → ℝ, IsSigned c ∧ HasLowRankCuts order c R (γ / (16 * (n : ℝ))) ∧
      γ ≤ correlation g c) →
    ∃ h, IsBounded h ∧ γ ^ 2 / 64 ≤ correlation g h

set_option maxHeartbeats 1200000 in
/-- Deterministic reduction in Theorem 2.2 from a successful weak-search guarantee. -/
theorem agnostic_lowRankCuts_of_weakDirections {n R : ℕ} {order : Equiv.Perm (Fin n)}
    {C : Set (Cube (Fin n) → ℝ)} {f : Cube (Fin n) → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hε' : ε < 1 / 2) (hC : C.Nonempty) (hf : IsSigned f)
    (hcut : ∀ c ∈ C, IsSigned c ∧ HasLowRankCuts order c R (ε / (128 * (n : ℝ))))
    (hweak : LowRankWeakDirections order R (ε / 8)) :
    ∃ η > 0, ∃ p : List (ScoreMove (Cube (Fin n))),
      p.length ≤ ⌈4 / η ^ 2⌉₊ + 1 ∧
      signedError f (signed ∘ evaluateScore η p) ≤ sInf (signedError f '' C) + ε := by
  let γ : ℝ := ε / 8
  let η : ℝ := γ ^ 2 / 2048
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hγ' : γ < 1 := by dsimp [γ]; linarith
  have hηγ : η ≤ γ := by
    dsimp [η]
    nlinarith [mul_nonneg hγ.le (sub_nonneg.mpr hγ'.le)]
  have hηβ : η ≤ γ ^ 2 / 64 := by
    dsimp [η]
    nlinarith [sq_nonneg γ]
  have hall : HasWeakDirections C γ (γ ^ 2 / 64) := by
    intro g hg hex
    obtain ⟨c, hc, hcorr⟩ := hex
    obtain ⟨hcs, hcut'⟩ := hcut c hc
    have hparam : γ / (16 * (n : ℝ)) = ε / (128 * (n : ℝ)) := by
      dsimp [γ]
      rw [div_div]
      congr 1
      ring
    have hc' : HasLowRankCuts order c R (γ / (16 * (n : ℝ))) := by
      rw [hparam]
      exact hcut'
    exact hweak g hg ⟨c, hcs, hc', hcorr⟩
  obtain ⟨p, hp, he⟩ := bounded_residual_boosting hf.isBounded
    (fun c hc => (hcut c hc).1.isBounded) hη hηγ hηβ hall
  refine ⟨η, hη, p, hp, signedError_le_inf_add hC ?_⟩
  intro c hc
  have h := he c hc
  dsimp [γ] at h
  linarith

def halfspaceClass (n : ℕ) : Set (Cube (Fin n) → ℝ) :=
  {c | ∃ (w : Fin n → ℝ) (θ : ℝ), c = halfspace w θ}

/-- Theorem 1.1's comparison guarantee, conditional on successful low-rank weak searches. -/
theorem agnostic_halfspaces_of_weakDirections {n : ℕ} (hn : 0 < n) (ε : ℝ)
    (hε : 0 < ε) (hε' : ε < 1 / 2) {f : Cube (Fin n) → ℝ} (hf : IsSigned f)
    (order : Equiv.Perm (Fin n))
    (hweak : LowRankWeakDirections order (⌈4 / (ε / (128 * (n : ℝ))) ^ 2⌉₊ + 1) (ε / 8)) :
    ∃ η > 0, ∃ p : List (ScoreMove (Cube (Fin n))),
      p.length ≤ ⌈4 / η ^ 2⌉₊ + 1 ∧
      signedError f (signed ∘ evaluateScore η p) ≤ sInf (signedError f '' halfspaceClass n) + ε := by
  have hnonempty : (halfspaceClass n).Nonempty :=
    ⟨halfspace (fun _ => 0) 0, _, 0, rfl⟩
  apply agnostic_lowRankCuts_of_weakDirections hε hε' hnonempty hf _ hweak
  intro c hc
  obtain ⟨w, θ, rfl⟩ := hc
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨signed_isSigned _, halfspace_lowRankCuts order w θ _ ?_⟩
  positivity

end

end LeanPapers.LowRankCuts
