import LeanPapers.DirectSums.Risk.CandidatePool
import LeanPapers.DirectSums.Risk.MenuStageIID
import LeanPapers.DirectSums.Risk.OneInclusion

/-! A finite-iid menu stage whose candidates are trained by one-inclusion. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

namespace Law

variable {A : Type*} [Fintype A]

theorem eventMass_mul_expect_condition (p : Law A) (R : A → Prop) (f : A → ℝ) :
    p.eventMass R * (p.condition R).expect f = p.expect (fun a => if R a then f a else 0) := by
  unfold expect
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← mul_assoc, condition_mass_mul]
  by_cases ha : R a <;> simp [ha]

private theorem mass_eq_expect_eq (p : Law A) (a : A) :
    p.mass a = p.expect (fun z => if z = a then 1 else 0) := by
  simp [expect, mul_ite]

end Law

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The residual observation is labeled correctly by the comparator and lies outside
the lists learned by the preceding stages. -/
def residualEvent (h : X → Y) (old : X → Finset Y) (z : X × Y) : Prop :=
  h z.1 = z.2 ∧ z.2 ∉ old z.1

theorem eventMass_residual_eq (p : Law (X × Y)) (h : X → Y) (old : X → Finset Y) :
    p.eventMass (residualEvent h old) = p.expect (residualHit h old) := by
  unfold Law.eventMass
  apply congrArg p.expect
  funext z
  by_cases hr : residualEvent h old z
  · rw [if_pos hr]
    exact (if_pos hr).symm
  · rw [if_neg hr]
    exact (if_neg hr).symm

/-- The normalized residual law is realizable, with input marginal given by its projection. -/
theorem residual_condition_eq_graphLaw (p : Law (X × Y)) (h : X → Y) (old : X → Finset Y)
    (hp : 0 < p.eventMass (residualEvent h old)) :
    p.condition (residualEvent h old) = graphLaw ((p.condition (residualEvent h old)).map Prod.fst) h := by
  let q := p.condition (residualEvent h old)
  have hzero (z : X × Y) (hz : h z.1 ≠ z.2) : q.mass z = 0 := by
    have he := p.condition_mass_mul (residualEvent h old) z
    rw [if_neg (fun hr : residualEvent h old z => hz hr.1)] at he
    exact (mul_eq_zero.mp he).resolve_left hp.ne'
  change q = graphLaw (q.map Prod.fst) h
  ext a
  calc
    _ = q.expect (fun z => if z = a then (1 : ℝ) else 0) := by simp [Law.expect, mul_ite]
    _ = q.expect (fun z => if (z.1, h z.1) = a then (1 : ℝ) else 0) := by
      unfold Law.expect
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : h z.1 = z.2
      · simp only [hz, Prod.mk.eta]
      · simp only [hzero z hz, zero_mul]
    _ = _ := by
      rw [Law.mass_eq_expect_eq, graphLaw, Law.expect_map, Law.expect_map]
      apply congrArg q.expect
      funext z
      by_cases hz : (z.1, h z.1) = a <;> simp [Function.comp_apply, hz]

theorem residualError_eq_condition (p : Law (X × Y)) (h f : X → Y) (old : X → Finset Y) :
    p.expect (residualError h f old) =
      p.eventMass (residualEvent h old) * populationLoss (p.condition (residualEvent h old)) f := by
  unfold populationLoss
  rw [Law.eventMass_mul_expect_condition]
  apply congrArg p.expect
  funext z
  by_cases hh : h z.1 = z.2 <;> by_cases ho : z.2 ∈ old z.1 <;>
    by_cases hf : f z.1 = z.2 <;> simp [residualError, residualEvent, error, hh, ho, hf]

/-- Predictor indexed by a candidate-training block and one of its fixed-length subsequences. -/
def subsequencePredict {n k : ℕ} (A : Learner X Y k) (s : LabeledSample X Y n)
    (j : SubsequenceIndex n k) : X → Y := A (subsequenceSample s j)

theorem realizable_subsequence_good_probability {n k : ℕ} (p : Law (X × Y))
    (h : X → Y) (old : X → Finset Y) (A : Learner X Y k)
    (hfit : ∀ q : Law X, realizableLoss q h A ≤ 1 / 128)
    (hcount : 64 ≤ (n : ℝ) * p.expect (residualHit h old))
    (hblock : 2 * (k : ℝ) ≤ (n : ℝ) * p.expect (residualHit h old)) :
    (7 / 8 : ℝ) ≤ (Law.pi (fun _ : Fin n => p)).expect
      (fun s => if ∃ e : SubsequenceIndex n k, p.expect (residualError h (subsequencePredict A s e) old) ≤
        p.expect (residualHit h old) / 8 then 1 else 0) := by
  let R := residualEvent h old
  let a := p.expect (residualHit h old)
  have ha : p.eventMass R = a := eventMass_residual_eq p h old
  have hap : 0 < a := by
    change 64 ≤ (n : ℝ) * a at hcount
    by_contra! hn
    have hle : (n : ℝ) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hn
    linarith
  let q := p.condition R
  let F (s : LabeledSample X Y k) := populationLoss q (A s)
  have hfit' : (Law.pi (fun _ : Fin k => q)).expect F ≤ 1 / 128 := by
    change expectedLoss q A ≤ 1 / 128
    have hq : q = graphLaw (q.map Prod.fst) h := residual_condition_eq_graphLaw p h old (ha ▸ hap)
    have he : expectedLoss q A = realizableLoss (q.map Prod.fst) h A := by
      unfold realizableLoss
      exact congrArg (fun r => expectedLoss r A) hq
    rw [he]
    exact hfit _
  have hnonneg (s : LabeledSample X Y k) : 0 ≤ F s := q.expect_nonneg _ (fun _ => error_nonneg _ _)
  have he := iid_subsequence_good_probability p R n k F hnonneg hfit' (by rw [ha]; exact hcount) (by rw [ha]; exact hblock)
  unfold Law.eventMass at he
  refine he.trans (Law.expect_mono _ ?_)
  intro s
  by_cases hgood : ∃ e : SubsequenceIndex n k, F (subsequenceSample s e) ≤ 1 / 8
  · have htest := hgood
    obtain ⟨e, he⟩ := htest
    have hh : ∃ e : SubsequenceIndex n k, p.expect (residualError h (subsequencePredict A s e) old) ≤
        p.expect (residualHit h old) / 8 := by
      refine ⟨e, ?_⟩
      rw [residualError_eq_condition, show p.eventMass (residualEvent h old) = a from ha]
      calc
        _ ≤ a * (1 / 8) := mul_le_mul_of_nonneg_left he hap.le
        _ = _ := by ring
    rw [if_pos hgood, if_pos hh]
  · rw [if_neg hgood]
    split <;> norm_num

set_option maxHeartbeats 1000000 in
/-- An actual menu stage, including one-inclusion on all candidate subsequences, satisfies
the residual contraction using independent candidate and multiplicative-weights blocks. -/
theorem exists_oneInclusion_menuStage {H : Set (X → Y)} [Nonempty Y] {d k n T : ℕ}
    [Nonempty (SubsequenceIndex n k)] (hD : DS.AtMost H 1 d)
    (hk : (d : ℝ) / ((k : ℝ) + 1) ≤ 1 / 128)
    {ε η α : ℝ} (hε : 0 ≤ ε) (hη : 0 < η) (hα : 0 ≤ α)
    (hcount : 64 ≤ (n : ℝ) * ε) (hblock : 2 * (k : ℝ) ≤ (n : ℝ) * ε) :
    ∃ A : Learner X Y k, ∀ (p : Law (X × Y)) (h : X → Y), h ∈ H → ∀ old : X → Finset Y,
      (Law.pi (fun _ : Fin n => p)).expect
        (fun b => iidStageResidualRisk T p (subsequencePredict A b) old η α h) ≤
      p.expect (residualHit h old) / 4 + ε +
        (Real.log (Fintype.card (SubsequenceIndex n k) : ℝ) + ((T : ℝ) + 1) * ((Real.exp η - 1) * α)) /
          (η * ((T : ℝ) + 1)) := by
  obtain ⟨A, hA⟩ := exists_realizableLearner_le_ds_div_succ hD k
  refine ⟨A, fun p h hh old => ?_⟩
  let a := p.expect (residualHit h old)
  let good (s : LabeledSample X Y n) := ∃ e : SubsequenceIndex n k,
    p.expect (residualError h (subsequencePredict A s e) old) ≤ a / 8
  let Q := Law.pi (fun _ : Fin n => p)
  apply expect_iidStageResidualRisk_le T p Q (subsequencePredict A) old hη hα h hε good _ (fun _ => id)
  intro hlarge
  have hle := mul_le_mul_of_nonneg_left hlarge (show 0 ≤ (n : ℝ) by positivity)
  have he := realizable_subsequence_good_probability p h old A (fun q => (hA q h hh).trans hk)
    (hcount.trans hle) (hblock.trans hle)
  apply he.trans (Q.expect_mono ?_)
  intro s
  by_cases hg : good s
  · have hg' : ∃ e : SubsequenceIndex n k, p.expect (residualError h (subsequencePredict A s e) old) ≤
        p.expect (residualHit h old) / 8 := hg
    rw [if_pos hg, if_pos hg']
  · have hg' : ¬ ∃ e : SubsequenceIndex n k, p.expect (residualError h (subsequencePredict A s e) old) ≤
        p.expect (residualHit h old) / 8 := hg
    rw [if_neg hg, if_neg hg']

end LeanPapers.DirectSums.Risk
