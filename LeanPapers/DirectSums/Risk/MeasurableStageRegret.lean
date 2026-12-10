import LeanPapers.DirectSums.Risk.MeasurableThresholdMenus
import LeanPapers.DirectSums.Risk.CalibratedMenuStage

/-! The actual online threshold stage has the same regret bound for arbitrary labels. -/

namespace LeanPapers.DirectSums.Risk

open scoped BigOperators Classical
noncomputable section

variable {E X Y Q : Type*} [Fintype E] [Nonempty E]

private theorem finiteExpertReward_mean_le (predict : E → X → Y) (old : X → Finset Y)
    (η : ℝ) {α : ℝ} (hα : 0 < α) (c : E → ℕ) (z : X × Y) :
    (expertLaw η c).expect (fun i =>
      (menuReward predict old (fun x => finiteExpertThresholdMenu (fun j => predict j x) (expertLaw η c) α) z i : ℝ)) ≤ α := by
  let L x := finiteExpertThresholdMenu (fun i => predict i x) (expertLaw η c) α
  change (expertLaw η c).expect (fun i => (menuReward predict old L z i:ℝ)) ≤ α
  by_cases hn : z.2 ∈ L z.1
  · simpa [Law.expect, menuReward, hn] using hα.le
  · have hlt : menuLabelMass (fun i => predict i z.1) (expertLaw η c) z.2 < α :=
      lt_of_not_ge (fun h => hn ((mem_finiteExpertThresholdMenu_iff hα).mpr h))
    refine le_trans ?_ hlt.le
    unfold Law.expect menuLabelMass
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : predict i z.1 = z.2
    · by_cases ho : z.2 ∈ old z.1
      · simpa [menuReward,hi,ho] using (expertLaw η c).mass_nonneg i
      · simp [menuReward,hi,ho,hn]
    · simp [menuReward,hi]

private def rewardPotential (η : ℝ) (c : E → ℕ) : ℝ :=
  ∑ i, Real.exp (η * (c i : ℝ))

private theorem rewardPotential_pos (η : ℝ) (c : E → ℕ) : 0 < rewardPotential η c :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

private theorem rewardPotential_step {η α : ℝ} (hη : 0 ≤ η) (c u : E → ℕ)
    (hu : ∀ i, u i = 0 ∨ u i = 1)
    (hme : (expertLaw η c).expect (fun i => (u i : ℝ)) ≤ α) :
    rewardPotential η (fun i => c i + u i) ≤ rewardPotential η c * Real.exp ((Real.exp η-1)*α) := by
  let W := rewardPotential η c
  let β := Real.exp η-1
  have hW : 0 < W := rewardPotential_pos η c
  have hβ : 0 ≤ β := sub_nonneg.mpr (by simpa using Real.exp_le_exp.mpr hη)
  have hWeight (i : E) : Real.exp (η * ((c i + u i : ℕ) : ℝ)) =
      Real.exp (η * (c i : ℝ)) * (1 + β * (u i : ℝ)) := by
    rcases hu i with h|h
    · simp [h]
    · simp [h,Nat.cast_add,mul_add,Real.exp_add,β]
  change (∑ i, ((Real.exp (η * (c i : ℝ)) / W) * (u i : ℝ))) ≤ α at hme
  have hm : (∑ i, Real.exp (η * (c i : ℝ)) * (u i : ℝ)) ≤ W * α := by
    rw [mul_comm W α, ← div_le_iff₀ hW]
    convert hme using 1
    simp only [div_eq_mul_inv,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  calc
    _ = W + β * ∑ i, Real.exp (η * (c i : ℝ)) * (u i : ℝ) := by
      unfold rewardPotential
      simp_rw [hWeight,mul_add,mul_one,Finset.sum_add_distrib,Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => by ring)
    _ ≤ W * (1 + β * α) := by linarith only [mul_le_mul_of_nonneg_left hm hβ]
    _ ≤ W * Real.exp (β * α) :=
      mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (β*α)]) hW.le

/-- Cumulative reward of each candidate against the actual sequence of finite-image menus. -/
theorem finiteExpertStage_reward_le (predict : Q → E → X → Y) (old : Q → X → Finset Y)
    {η α : ℝ} (hη : 0 < η) (hα : 0 < α) (sample : ℕ → Q → X × Y) (q : Q) (T : ℕ) (f : E) :
    (finiteExpertStageCounts predict old η α sample T q f : ℝ) ≤
      (Real.log (Fintype.card E : ℝ) + (T : ℝ) * ((Real.exp η - 1) * α)) / η := by
  let c (t : ℕ) := finiteExpertStageCounts predict old η α sample t q
  let β := (Real.exp η - 1) * α
  have hpos : 0 < (Fintype.card E : ℝ) := by exact_mod_cast Fintype.card_pos
  have hgrowth : ∀ t : ℕ, rewardPotential η (c t) ≤ (Fintype.card E : ℝ) * Real.exp ((t : ℝ) * β) := by
    intro t
    induction t with
    | zero => simp [rewardPotential,c,finiteExpertStageCounts,nsmul_eq_mul]
    | succ t ih =>
      let L := finiteExpertStageMenu predict old η α sample t q
      let u := menuReward (predict q) (old q) L (sample t q)
      calc
        _ ≤ rewardPotential η (c t) * Real.exp β :=
          rewardPotential_step hη.le (c t) u (menuReward_eq_zero_or_one _ _ _ _)
            (finiteExpertReward_mean_le (predict q) (old q) η hα (c t) (sample t q))
        _ ≤ _ := by
          rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
  have hf : Real.exp (η * (c T f : ℝ)) ≤ rewardPotential η (c T) :=
    Finset.single_le_sum (f := fun i => Real.exp (η * (c T i : ℝ))) (fun _ _ => (Real.exp_pos _).le)
      (Finset.mem_univ f)
  have hlog := Real.log_le_log (Real.exp_pos _) (hf.trans (hgrowth T))
  rw [Real.log_exp, Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  exact (le_div_iff₀ hη).mpr (by simpa [c, β, mul_comm] using hlog)

end
end LeanPapers.DirectSums.Risk
