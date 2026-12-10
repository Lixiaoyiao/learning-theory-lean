import LeanPapers.LowRankCuts.DNFNormalizationReduction
import LeanPapers.LowRankCuts.WeakTrialValidation
import LeanPapers.DirectSums.Risk.Insertion

/-! Executable selection of a frozen auxiliary assignment using fresh labels. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators
open LeanPapers.DirectSums.Risk (Law)

def sliceLoss {Ω : Type*} (f h : Ω → Bool) (x : Ω) : ℚ :=
  if f x = h x then 0 else 1

private theorem sliceSamples_ne_nil {S : Type*} {a : ℕ} (seeds : Samples S (a+1)) :
    sampleValues id (a+1) seeds ≠ [] := fun h => by
  have hLen := sampleValues_length id (a+1) seeds
  rw [h,List.length_nil] at hLen
  omega

def validatedSlice {S Ω : Type*} (f : Ω → Bool) (h : S → Ω → Bool) {a m : ℕ}
    (seeds : Samples S (a+1)) (validation : Samples Ω m) : S :=
  (sampleValues id (a+1) seeds).minOn (fun s => rationalSampleMean (sliceLoss f (h s)) m validation)
    (sliceSamples_ne_nil seeds)

noncomputable section

private theorem realCast_sliceLoss {Ω : Type*} (f h : Ω → Bool) :
    realCast (sliceLoss f h) = fun x => if bitValue (f x) = bitValue (h x) then 0 else 1 := by
  funext x
  unfold realCast sliceLoss bitValue
  cases f x <;> cases h x <;> norm_num

private theorem validation_uniform_expect {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) :
    (trialUniformLaw Ω).expect f = average f := by
  simp only [trialUniformLaw,Law.expect,average,Finset.mul_sum]

variable {S Ω : Type*} [Fintype S] [Nonempty S] [Fintype Ω] [Nonempty Ω]

omit [Fintype S] [Nonempty S] [Nonempty Ω] in
private theorem validatedSlice_accuracy (f : Ω → Bool) (h : S → Ω → Bool)
    {a m : ℕ} (seeds : Samples S (a+1)) (data : Samples Ω m) {e η : ℝ}
    (hGood : ∃ s ∈ sampleValues id (a+1) seeds,
      disagreement (bitValue ∘ f) (bitValue ∘ h s) ≤ e)
    (hValid : ∀ s ∈ sampleValues id (a+1) seeds,
      |(rationalSampleMean (sliceLoss f (h s)) m data : ℝ) - disagreement (bitValue ∘ f) (bitValue ∘ h s)| ≤ η) :
    disagreement (bitValue ∘ f) (bitValue ∘ h (validatedSlice f h seeds data)) ≤ e+2*η := by
  let pick := validatedSlice f h seeds data
  obtain ⟨s,hs,hErr⟩ := hGood
  have hPick : pick ∈ sampleValues id (a+1) seeds := List.minOn_mem
  have hEmp : (rationalSampleMean (sliceLoss f (h pick)) m data : ℝ) ≤
      (rationalSampleMean (sliceLoss f (h s)) m data : ℝ) := by
    exact_mod_cast List.apply_minOn_le_of_mem (f := fun b => rationalSampleMean (sliceLoss f (h b)) m data) hs
  have hp := (abs_le.mp (hValid pick hPick)).1
  have hs' := (abs_le.mp (hValid s hs)).2
  linarith

set_option maxHeartbeats 1100000 in
/-- Independent slice trials and a fresh shared validation batch. The loss
event accounts for both failing to draw a good slice and estimation errors. -/
theorem validatedSlice_failure (f : Ω → Bool) (h : S → Ω → Bool) {e η α : ℝ}
    (hα : α ≤ eventMass (fun s => disagreement (bitValue ∘ f) (bitValue ∘ h s) ≤ e))
    (hη : 0 < η) (a : ℕ) {m : ℕ} (hm : 0 < m) :
    let p := sampleLaw (trialUniformLaw S) (a+1)
    let q := sampleLaw (trialUniformLaw Ω) m
    (p.prod q).expect (indicator (fun tape => e+2*η <
      disagreement (bitValue ∘ f) (bitValue ∘ h (validatedSlice f h tape.1 tape.2)))) ≤
      (1-α)^(a+1) + (a+1:ℝ)/((m:ℝ)*η^2) := by
  classical
  let loss (s : S) := disagreement (bitValue ∘ f) (bitValue ∘ h s)
  let p := sampleLaw (trialUniformLaw S) (a+1)
  let q := sampleLaw (trialUniformLaw Ω) m
  let bad (seeds : Samples S (a+1)) := ¬ ∃ s ∈ sampleValues id (a+1) seeds, loss s ≤ e
  let badV (seeds : Samples S (a+1)) (data : Samples Ω m) :=
    ∃ s ∈ sampleValues id (a+1) seeds,
      η < |(rationalSampleMean (sliceLoss f (h s)) m data : ℝ) - loss s|
  let δ := (a+1:ℝ)/((m:ℝ)*η^2)
  have hBad : p.expect (indicator bad) ≤ (1-α)^(a+1) := by
    rw [show p.expect (indicator bad) =
      ((trialUniformLaw S).expect (indicator (fun s => ¬ loss s ≤ e)))^(a+1) from
        independentTrialFailure_exact (trialUniformLaw S) id (fun s => loss s ≤ e) (a+1),
      validation_uniform_expect]
    change (eventMass (fun s => ¬ loss s ≤ e))^(a+1) ≤ _
    apply pow_le_pow_left₀ (average_nonneg (fun _ => by unfold indicator; split <;> norm_num))
    change eventMass (fun s : S => ¬ loss s ≤ e) ≤ 1-α
    rw [eventMass_not (fun s : S => loss s ≤ e)]
    exact sub_le_sub_left hα 1
  have hBadV (seeds : Samples S (a+1)) : q.expect (indicator (badV seeds)) ≤ δ := by
    let C := sampleValues id (a+1) seeds
    let c (i : Fin (a+1)) := C.get (i.cast (sampleValues_length id (a+1) seeds).symm)
    let ℓ (i : Fin (a+1)) := realCast (sliceLoss f (h (c i)))
    have hBound (i : Fin (a+1)) : IsBounded (ℓ i) := by
      rw [show ℓ i = realCast (sliceLoss f (h (c i))) from rfl,realCast_sliceLoss]
      intro x
      change |(if bitValue (f x) = bitValue (h (c i) x) then (0:ℝ) else 1)| ≤ 1
      split_ifs <;> norm_num
    have hCoeff (i : Fin (a+1)) : (trialUniformLaw Ω).expect (ℓ i) = loss (c i) := by
      rw [validation_uniform_expect,show ℓ i = realCast (sliceLoss f (h (c i))) from rfl,realCast_sliceLoss]
      rfl
    have hMean (i : Fin (a+1)) (data : Samples Ω m) :
        (rationalSampleMean (sliceLoss f (h (c i))) m data : ℝ) = sampleMean (ℓ i) m data :=
      rationalSampleMean_cast _ _ _
    refine (q.expect_mono (g := indicator (fun data => ∃ i,
      η < |sampleMean (ℓ i) m data - (trialUniformLaw Ω).expect (ℓ i)|)) (fun data => ?_)).trans ?_
    · by_cases hb : badV seeds data
      · obtain ⟨s,hs,he⟩ := hb
        obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hs
        let i : Fin (a+1) := j.cast (sampleValues_length id (a+1) seeds)
        have hi : c i = C.get j := by simp [c,i]
        have hEx : ∃ i, η < |sampleMean (ℓ i) m data - (trialUniformLaw Ω).expect (ℓ i)| :=
          ⟨i,by rw [← hMean,hCoeff,hi]; exact he⟩
        simp only [indicator,if_pos hEx]
        split_ifs <;> norm_num
      · rw [indicator,if_neg hb]
        unfold indicator
        split_ifs <;> norm_num
    · simpa [q,δ] using sampleLaw_joint_bad_le (trialUniformLaw Ω) ℓ hBound hm hη
  let failure (tape : Samples S (a+1) × Samples Ω m) := e+2*η <
    loss (validatedSlice f h tape.1 tape.2)
  have hPoint (seeds : Samples S (a+1)) (data : Samples Ω m) :
      indicator failure (seeds,data) ≤ indicator bad seeds + indicator (badV seeds) data := by
    by_cases hA : bad seeds <;> by_cases hV : badV seeds data
    · simp only [indicator,if_pos hA,if_pos hV]; split_ifs <;> norm_num
    · simp only [indicator,if_pos hA,if_neg hV]; split_ifs <;> norm_num
    · simp only [indicator,if_neg hA,if_pos hV]; split_ifs <;> norm_num
    · have hOk := validatedSlice_accuracy f h seeds data (not_not.mp hA)
        (fun s hs => le_of_not_gt (fun he => hV ⟨s,hs,he⟩))
      have hf : ¬ failure (seeds,data) := not_lt_of_ge hOk
      simp [indicator,hf,hA,hV]
  have hProd : (p.prod q).expect (indicator failure) =
      p.expect (fun seeds => q.expect (fun data => indicator failure (seeds,data))) := by
    simp only [Law.expect,Law.prod,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]
  change (p.prod q).expect (indicator failure) ≤ _
  rw [hProd]
  refine (p.expect_mono (g := fun seeds => indicator bad seeds + δ) (fun seeds => ?_)).trans ?_
  · have h := q.expect_mono (hPoint seeds)
    rw [Law.expect_add,Law.expect_const] at h
    exact h.trans (add_le_add_right (hBadV seeds) _)
  · rw [Law.expect_add,Law.expect_const]
    exact add_le_add_left hBad _

end

end LeanPapers.LowRankCuts
