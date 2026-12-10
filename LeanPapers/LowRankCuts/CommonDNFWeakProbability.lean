import LeanPapers.LowRankCuts.CommonDNFWeak

/-! Full graph-and-trial probability for a single common weak stage. -/

namespace LeanPapers.LowRankCuts
open scoped BigOperators Classical
open LeanPapers.DirectSums.Risk (Law)
noncomputable section

def commonDNFGraphSamples (n s r k : ℕ) (γ : ℝ) : ℕ :=
  ⌈4*((n:ℝ)+(n:ℝ)^2)/(commonDNFPrecision n s r k γ)^2⌉₊+1

def commonDNFGraphLaw (n s r k : ℕ) (γ : ℝ) :
    Law (EnergyTape (Fin n) (commonDNFGraphSamples n s r k γ) ×
      EnergyTape (Fin n) (commonDNFGraphSamples n s r k γ)) :=
  let α := commonDNFNoise s r k γ
  let h := dnfGraphNoise_budget (commonDNFDegree s r k γ)
  let m := commonDNFGraphSamples n s r k γ
  have hpos : 0 < α := h.1
  have hlt : α < 1 := h.2.1
  (sampleLaw (cubeNoiseLaw α (by linarith) hlt.le) m).prod
    (sampleLaw (cubeNoiseLaw (α^2) (by nlinarith [sq_nonneg α])
      (by nlinarith [hpos,hlt,mul_nonneg hpos.le (sub_nonneg.mpr hlt.le)])) m)

private theorem productLaw_expect {X Y : Type*} [Fintype X] [Fintype Y] (p : Law X) (q : Law Y)
    (f : X × Y → ℝ) : (p.prod q).expect f = p.expect (fun x => q.expect (fun y => f (x,y))) := by
  simp only [Law.expect,Law.prod,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]

set_option maxHeartbeats 1000000 in
/-- One run of the common graph-and-trial stage succeeds with probability
at least one half against any bounded-read comparator of edge γ. -/
theorem commonDNFWeakScore_failure_half {n s r k : ℕ} (hr : 0 < r) (γ : ℚ)
    (hγ : 0 < (γ:ℝ)) (hγ₁ : (γ:ℝ) ≤ 1/16)
    (f : Cube (Fin (n+1)) → ℚ) (hf : IsBounded (realCast f))
    (c : Cube (Fin (n+1)) → ℝ) (hc : c ∈ boundedReadClass (n+1) s r k)
    (hedge : (γ:ℝ) ≤ correlation (realCast f) c) :
    let τ := commonDNFThreshold s r k γ
    let η := commonDNFPrecision (n+1) s r k γ
    let zLaw := commonDNFGraphLaw (n+1) s r k γ
    let tLaw := (commonDNFTrialLaw n s r k γ).prod (trialUniformLaw (CommonDNFValidationTape n s r k γ))
    (zLaw.prod tLaw).expect (indicator (fun p => correlation (realCast f)
        (realCast (commonDNFWeakScore n s r k γ f (observedClosedBag (realCast f) p.1.1 p.1.2 η τ) p.2.1 p.2.2)) <
      (commonDNFTrialScore s r k γ:ℝ)/2)) ≤ 1/2 := by
  let n' := n+1
  let D := commonDNFDegree s r k γ
  let α := commonDNFNoise s r k γ
  let τ := commonDNFThreshold s r k γ
  let η := commonDNFPrecision n' s r k γ
  let m := commonDNFGraphSamples n' s r k γ
  let g := realCast f
  let zLaw := commonDNFGraphLaw n' s r k γ
  let tLaw := (commonDNFTrialLaw n s r k γ).prod (trialUniformLaw (CommonDNFValidationTape n s r k γ))
  let bad (z : EnergyTape (Fin n') m × EnergyTape (Fin n') m) :=
    (∃ i, η < |vertexEstimate g z.1 i - vertexEnergy α g i|) ∨
      (∃ p : Fin n' × Fin n', η < |pairEstimate g z.2 p.1 p.2 - pairEnergy (α^2) g p.1 p.2|)
  let failure (z : EnergyTape (Fin n') m × EnergyTape (Fin n') m)
      (t : CommonDNFTrialTape n s r k γ × CommonDNFValidationTape n s r k γ) :=
    correlation g (realCast (commonDNFWeakScore n s r k γ f (observedClosedBag g z.1 z.2 η τ) t.1 t.2)) <
      (commonDNFTrialScore s r k γ:ℝ)/2
  have ha := dnfGraphNoise_budget D
  have hη : 0 < η := (dnfGraph_estimation_budgets D (r*commonDNFWidth s r γ) n' hγ
    (show 0 < dnfIndependentL4 r γ from Real.exp_pos _) ha.1 ha.2.1).2.2
  have hm : 0 < m := by unfold m commonDNFGraphSamples; omega
  have hgraph := joint_energy_confidence ha.1.le ha.2.1.le hf hm hη
  have hbudget : ((n':ℝ)+(n':ℝ)^2)/((m:ℝ)*η^2) ≤ 1/4 := by
    have hp : ⌈4*((n':ℝ)+(n':ℝ)^2)/η^2⌉₊ ≤ m := Nat.le_succ _
    have hceil : 4*((n':ℝ)+(n':ℝ)^2)/η^2 ≤ (m:ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hp)
    apply (div_le_iff₀ (by positivity)).mpr
    have h := (div_le_iff₀ (pow_pos hη 2)).mp hceil
    linarith
  have hBad : zLaw.expect (indicator bad) ≤ 1/4 := by
    dsimp only at hgraph
    simp only [Fintype.card_fin] at hgraph
    exact hgraph.trans hbudget
  change (zLaw.prod tLaw).expect (indicator (fun p => failure p.1 p.2)) ≤ _
  rw [productLaw_expect]
  have hBound := zLaw.expect_mono (g := fun z => indicator bad z+1/4)
    (f := fun z => tLaw.expect (indicator (failure z))) (fun z => by
      by_cases hz : bad z
      · change tLaw.expect (indicator (failure z)) ≤ indicator bad z + 1/4
        rw [show indicator bad z = 1 from if_pos hz]
        exact (tLaw.expect_le_one _ (fun t => by unfold indicator; split <;> norm_num)).trans (by norm_num)
      · have hh := not_or.mp hz
        have hv (i : Fin n') : |vertexEstimate g z.1 i - vertexEnergy α g i| ≤ η :=
          le_of_not_gt (fun h => hh.1 ⟨i,h⟩)
        have hp (i j : Fin n') : |pairEstimate g z.2 i j - pairEnergy (α^2) g i j| ≤ η :=
          le_of_not_gt (fun h => hh.2 ⟨(i,j),h⟩)
        have h := commonDNFWeakScore_failure_quarter hr γ hγ hγ₁ f hf c hc hedge z.1 z.2 hv hp
        change tLaw.expect (indicator (failure z)) ≤ indicator bad z + 1/4
        rw [show indicator bad z = 0 from if_neg hz, zero_add]
        exact h)
  rw [LeanPapers.DirectSums.Risk.Law.expect_add, Law.expect_const] at hBound
  exact hBound.trans (by linarith)

end
end LeanPapers.LowRankCuts
