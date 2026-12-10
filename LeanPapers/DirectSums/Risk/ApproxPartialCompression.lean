import LeanPapers.DirectSums.Risk.PartialOneInclusion
import LeanPapers.DirectSums.Risk.CandidatePool
import Mathlib.Data.Fintype.Lattice

/-! Multiplicative-weight construction of approximate binary-partial compression. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

section Boost

variable {I E : Type*} [Fintype I] [Nonempty I]

/-- Accumulated disagreement of a sequence of weak predictions with the target bit. -/
def accumulatedErrors {t : ℕ} (predict : E → I → Bool) (target : I → Bool) (votes : Fin t → E) (i : I) : ℕ :=
  ∑ j, if predict (votes j) i = target i then 0 else 1

/-- Strict majority of the positive bits. -/
def majorityPrediction {t : ℕ} (predict : E → I → Bool) (votes : Fin (2 * t) → E) (i : I) : Bool :=
  decide (t < ∑ j, if predict (votes j) i then 1 else 0)

omit [Fintype I] [Nonempty I] in
private theorem majority_error_implies_many {t : ℕ} (predict : E → I → Bool) (target : I → Bool)
    (votes : Fin (2 * t) → E) (i : I) (h : majorityPrediction predict votes i ≠ target i) :
    t ≤ accumulatedErrors predict target votes i := by
  let u : ℕ := ∑ j, if predict (votes j) i then 1 else 0
  let v : ℕ := ∑ j, if predict (votes j) i then 0 else 1
  have hsum : u + v = 2 * t := by
    unfold u v
    rw [← Finset.sum_add_distrib]
    have hterm (j : Fin (2 * t)) : ((if predict (votes j) i then 1 else 0) +
        (if predict (votes j) i then 0 else 1) : ℕ) = 1 := by cases predict (votes j) i <;> decide
    simp [hterm]
  cases ht : target i with
  | false =>
      have hmaj : majorityPrediction predict votes i = true := by cases hh : majorityPrediction predict votes i <;> simp_all
      have hlt : t < u := of_decide_eq_true hmaj
      change t ≤ ∑ j, if predict (votes j) i = target i then (0 : ℕ) else 1
      simp only [ht, Bool.eq_false_iff, ite_not]
      exact hlt.le
  | true =>
      have hmaj : majorityPrediction predict votes i = false := by cases hh : majorityPrediction predict votes i <;> simp_all
      have hn : ¬t < u := of_decide_eq_false hmaj
      change t ≤ ∑ j, if predict (votes j) i = target i then (0 : ℕ) else 1
      simp only [ht]
      change t ≤ v
      omega

private def boostWeight {t : ℕ} (predict : E → I → Bool) (target : I → Bool) (votes : Fin t → E) (i : I) : ℝ :=
  (2 : ℝ) ^ accumulatedErrors predict target votes i

omit [Fintype I] [Nonempty I] in
private theorem boostWeight_pos {t : ℕ} (predict : E → I → Bool) (target : I → Bool) (votes : Fin t → E) (i : I) :
    0 < boostWeight predict target votes i := by unfold boostWeight; positivity

private def weightLaw (w : I → ℝ) (hw : ∀ i, 0 < w i) : Law I := by
  have hW : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  refine ⟨fun i => w i / ∑ j, w j, fun i => div_nonneg (hw i).le hW.le, ?_⟩
  simp only [div_eq_mul_inv, ← Finset.sum_mul, mul_inv_cancel₀ hW.ne']

private theorem exists_boostWeight_le (predict : E → I → Bool) (target : I → Bool)
    (hweak : ∀ p : Law I, ∃ a : E, p.expect (fun i => error (predict a i) (target i)) ≤ 1 / 3)
    (t : ℕ) : ∃ votes : Fin t → E, (∑ i, boostWeight predict target votes i) ≤ (Fintype.card I : ℝ) * (4 / 3 : ℝ) ^ t := by
  induction t with
  | zero => exact ⟨Fin.elim0, by simp [boostWeight, accumulatedErrors]⟩
  | succ t ih =>
      obtain ⟨votes, hvotes⟩ := ih
      let w := boostWeight predict target votes
      let W := ∑ i, w i
      have hw (i : I) : 0 < w i := boostWeight_pos predict target votes i
      have hW : 0 < W := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
      obtain ⟨a, ha⟩ := hweak (weightLaw w hw)
      refine ⟨Fin.snoc votes a, ?_⟩
      have hstep (i : I) : boostWeight predict target (Fin.snoc votes a) i =
          w i * (1 + error (predict a i) (target i)) := by
        unfold w boostWeight accumulatedErrors
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        by_cases h : predict a i = target i <;> norm_num [error, h, pow_succ]
      have hsum : (∑ i, w i * error (predict a i) (target i)) ≤ W / 3 := by
        rw [div_eq_mul_inv]
        have heq : (weightLaw w hw).expect (fun i => error (predict a i) (target i)) =
            (∑ i, w i * error (predict a i) (target i)) / W := by
          unfold Law.expect
          change (∑ i, (w i / W) * error (predict a i) (target i)) = _
          simp only [div_eq_mul_inv, Finset.sum_mul]
          exact Finset.sum_congr rfl (fun _ _ => by ring)
        rw [heq, div_le_iff₀ hW] at ha
        linarith
      calc
        _ = W + ∑ i, w i * error (predict a i) (target i) := by
          simp only [hstep, mul_add, mul_one, Finset.sum_add_distrib, W]
        _ ≤ (4 / 3 : ℝ) * W := by linarith
        _ ≤ (4 / 3 : ℝ) * ((Fintype.card I : ℝ) * (4 / 3 : ℝ) ^ t) := mul_le_mul_of_nonneg_left hvotes (by norm_num)
        _ = _ := by rw [pow_succ]; ring

/-- An even number of weak hypotheses yields a majority with exponentially small error.
The proof uses weights `2^mistakes`, rather than introducing a new minimax assumption. -/
theorem exists_majority_exponential_error (predict : E → I → Bool) (target : I → Bool)
    (hweak : ∀ p : Law I, ∃ a : E, p.expect (fun i => error (predict a i) (target i)) ≤ 1 / 3)
    (t : ℕ) : ∃ votes : Fin (2 * t) → E,
      (∑ i, error (majorityPrediction predict votes i) (target i)) ≤ (Fintype.card I : ℝ) * (8 / 9 : ℝ) ^ t := by
  obtain ⟨votes, hv⟩ := exists_boostWeight_le predict target hweak (2 * t)
  refine ⟨votes, ?_⟩
  have hpoint (i : I) : (2 : ℝ) ^ t * error (majorityPrediction predict votes i) (target i) ≤
      boostWeight predict target votes i := by
    by_cases h : majorityPrediction predict votes i = target i
    · simpa [error, h] using (boostWeight_pos predict target votes i).le
    · simpa only [error, if_neg h, mul_one, boostWeight] using
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (majority_error_implies_many predict target votes i h)
  have hsum := (Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => hpoint i)).trans hv
  rw [← Finset.mul_sum] at hsum
  apply le_of_mul_le_mul_left (a := (2 : ℝ) ^ t) _ (by positivity)
  apply hsum.trans_eq
  have hpow : (4 / 3 : ℝ) ^ (2 * t) = (2 : ℝ) ^ t * (8 / 9 : ℝ) ^ t := by
    rw [pow_mul, ← mul_pow]
    norm_num
  rw [hpow]
  ring

end Boost

/-- The partial one-inclusion learner serves as a deterministic weak oracle on *every*
reweighting of a defined sample. A weak hypothesis is encoded by `k` sample indices. -/
theorem exists_partialVC_sample_weakLearner_invariant {X : Type*} [Fintype X] {F : Set (X → Option Bool)}
    {d k : ℕ} (hF : partialVCAtMost F d) (hk : (d : ℝ) / ((k : ℝ) + 1) ≤ 1 / 3) :
    ∃ A : Learner X Bool k, sampleSupportInvariant A ∧ ∀ {I : Type*} [Fintype I] [Nonempty I]
      (x : I → X) (f : X → Option Bool), f ∈ F → (∀ i, (f (x i)).isSome) →
      ∀ q : Law I, ∃ code : Fin k → I,
        q.expect (fun i => error (A (fun j => (x (code j), (f (x (code j))).getD false)) (x i)) ((f (x i)).getD false)) ≤ 1 / 3 := by
  obtain ⟨A, hi, hA⟩ := exists_partialVC_realizableLearner_invariant hF k
  refine ⟨A, hi, fun {I} _ _ x f hf hdef q => ?_⟩
  let g (z : X) := (f z).getD false
  let p := q.map x
  let score (code : Fin k → I) := q.expect (fun i => error (A (fun j => (x (code j), g (x (code j)))) (x i)) (g (x i)))
  have hd (z : X) (hz : 0 < p.mass z) : (f z).isSome := by
    by_contra hn
    have h0 : p.mass z = 0 := by
      unfold p Law.map
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : x i = z
      · exact (hn (hi ▸ hdef i)).elim
      · rw [if_neg hi]
    exact hz.ne' h0
  have he := (hA p f hf hd).trans hk
  rw [realizableLoss_eq] at he
  unfold p at he
  rw [← Law.map_pi (fun _ : Fin k => q) (fun _ => x)] at he
  simp only [Law.expect_map] at he
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin k → I)) score Finset.univ_nonempty
  refine ⟨a, ?_⟩
  have h := (Law.pi (fun _ : Fin k => q)).expect_mono (fun b => ha b (Finset.mem_univ b))
  rw [Law.expect_const] at h
  exact h.trans he

set_option maxHeartbeats 800000 in
/-- An explicit `2t × k` record of sample indices suffices for approximate compression of
every fully defined partial-class sample. Each block is decoded by the same learner. -/
theorem exists_partialVC_approximateCompression_invariant {X : Type*} [Fintype X] {F : Set (X → Option Bool)}
    {d k : ℕ} (hF : partialVCAtMost F d) (hk : (d : ℝ) / ((k : ℝ) + 1) ≤ 1 / 3) (t : ℕ) :
    ∃ A : Learner X Bool k, sampleSupportInvariant A ∧ ∀ {I : Type*} [Fintype I] [Nonempty I]
      (x : I → X) (f : X → Option Bool), f ∈ F → (∀ i, (f (x i)).isSome) →
      ∃ code : Fin (2 * t) → Fin k → I,
        (∑ i, error (majorityPrediction (fun a i => A (fun j => (x (a j), (f (x (a j))).getD false)) (x i)) code i)
          ((f (x i)).getD false)) ≤ (Fintype.card I : ℝ) * (8 / 9 : ℝ) ^ t := by
  obtain ⟨A, hi, hA⟩ := exists_partialVC_sample_weakLearner_invariant hF hk
  refine ⟨A, hi, fun {I} _ _ x f hf hdef => ?_⟩
  exact exists_majority_exponential_error (I := I) (E := Fin k → I)
    (fun a i => A (fun j => (x (a j), (f (x (a j))).getD false)) (x i))
    (fun i => (f (x i)).getD false) (hA x f hf hdef) t

theorem exists_partialVC_approximateCompression {X : Type*} [Fintype X] {F : Set (X → Option Bool)}
    {d k : ℕ} (hF : partialVCAtMost F d) (hk : (d : ℝ) / ((k : ℝ) + 1) ≤ 1 / 3) (t : ℕ) :
    ∃ A : Learner X Bool k, ∀ {I : Type*} [Fintype I] [Nonempty I]
      (x : I → X) (f : X → Option Bool), f ∈ F → (∀ i, (f (x i)).isSome) →
      ∃ code : Fin (2 * t) → Fin k → I,
        (∑ i, error (majorityPrediction (fun a i => A (fun j => (x (a j), (f (x (a j))).getD false)) (x i)) code i)
          ((f (x i)).getD false)) ≤ (Fintype.card I : ℝ) * (8 / 9 : ℝ) ^ t := by
  obtain ⟨A, _, hA⟩ := exists_partialVC_approximateCompression_invariant hF hk t
  exact ⟨A, hA⟩

end LeanPapers.DirectSums.Risk
