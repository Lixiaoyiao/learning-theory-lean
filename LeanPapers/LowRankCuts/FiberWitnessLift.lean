import LeanPapers.LowRankCuts.NativeMarkedWitness
import LeanPapers.LowRankCuts.ExecutableBagOrder
import LeanPapers.LowRankCuts.WitnessSweep
import LeanPapers.LowRankCuts.WeakTrialValidation
import LeanPapers.DirectSums.Risk.Insertion

/-! Preserving the head-fiber correlation under lifting, and using independent
center and rational sweep tapes for a single weak-learning trial. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical
open LeanPapers.DirectSums.Risk (Law)

noncomputable section

variable {H I : Type*} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

/-- A zero extension from a specified head assignment to the full cube. -/
def fibredWitness (h : Cube H) (v : Cube I → ℝ) (x : Cube (H ⊕ I)) : ℝ :=
  indicator (fun y => (fun i => y (Sum.inl i)) = h) x * v (fun i => x (Sum.inr i))

theorem correlation_fibredWitness (h : Cube H) (f : Cube (H ⊕ I) → ℝ) (v : Cube I → ℝ) :
    correlation f (fibredWitness h v) =
      ((2 : ℝ) ^ Fintype.card H)⁻¹ * correlation (fun x => f (sumCube h x)) v := by
  let e := joinCubeEquiv (Equiv.refl (H ⊕ I))
  unfold correlation
  rw [← average_equiv e, average_prod]
  have he (p : Cube H × Cube I) : e p = sumCube p.1 p.2 := rfl
  have hf (p : Cube H × Cube I) :
      f (e p) * fibredWitness h v (e p) =
        indicator (fun a : Cube H => a = h) p.1 * (f (sumCube p.1 p.2) * v p.2) := by
    rw [he]
    change f (sumCube p.1 p.2) * (indicator (fun a : Cube H => a = h) p.1 * v p.2) = _
    ring
  simp_rw [hf, average_const_mul]
  unfold average indicator
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]

/-- A good order occurs with positive mass in the center law. Independent
uniform spectral tapes give a successful trial on at least three quarters
of that mass. A single rank bound is used by the actual trial procedure. -/
theorem rationalSpectralWeak_sampledOrder_success {n R : ℕ} {Z : Type*} [Fintype Z]
    (p : Law Z) (order : Z → Equiv.Perm (Fin (n+1))) (g : Cube (Fin (n+1)) → ℚ)
    (hg : IsBounded (realCast g)) (γ B : ℚ) (hγ : 0 < (γ:ℝ)) (hγB : (γ:ℝ) ≤ (B:ℝ))
    (good : Z → Prop) {β : ℝ} (hgood : β ≤ p.expect (indicator good))
    (hv : ∀ z, good z → ∃ v : Cube (Fin (n+1)) → ℝ,
      l2Norm v ≤ (B:ℝ) ∧ (γ:ℝ) ≤ correlation (realCast g) v ∧
      HasLowRankCuts (order z) v R ((γ:ℝ) / (16*((n+1:ℕ):ℝ)))) :
    3*β/4 ≤ p.expect (fun z => eventMass (fun t =>
      ((γ:ℝ)/(B:ℝ))^2/64 ≤ correlation (realCast g)
        (realCast (rationalSpectralWeak n R (8*(γ/B)) (order z) g t)))) := by
  let hit (z : Z) (t : RationalSweepSeed n R (8*(γ/B))) :=
    ((γ:ℝ)/(B:ℝ))^2/64 ≤ correlation (realCast g)
      (realCast (rationalSpectralWeak n R (8*(γ/B)) (order z) g t))
  have hpoint (z : Z) : (3:ℝ)/4 * indicator good z ≤ eventMass (hit z) := by
    by_cases hz : good z
    · obtain ⟨v, hnorm, hedge, hcut⟩ := hv z hz
      have h := rationalSpectralWeak_of_realWitness γ B hγ hγB (order z) g v hg hnorm hedge hcut
      have hsum : eventMass (hit z) + eventMass (fun t => ¬hit z t) = 1 := by
        unfold eventMass
        rw [← average_add]
        have he (t : RationalSweepSeed n R (8*(γ/B))) :
            indicator (hit z) t + indicator (fun t => ¬hit z t) t = 1 := by
          by_cases ht : hit z t <;> simp [indicator, ht]
        simp only [he, average_const]
      have hfail : eventMass (fun t => ¬hit z t) ≤ 1/4 := by simpa [hit, not_le] using h
      rw [indicator, if_pos hz, mul_one]
      linarith
    · rw [indicator, if_neg hz, mul_zero]
      unfold eventMass
      exact average_nonneg (fun t => by unfold indicator; split <;> norm_num)
  have hm := p.expect_mono hpoint
  rw [LeanPapers.DirectSums.Risk.Law.expect_mul_left] at hm
  calc
    3*β/4 = (3:ℝ)/4*β := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hgood (by norm_num)).trans hm

/-- Once the order law supplies good witnesses, the executable spectral
trials and fresh validation yield the B.6 correlation guarantee. -/
theorem rationalValidatedSpectralOrders_failure {n R : ℕ} {Z : Type*} [Fintype Z]
    (p : Law Z) (order : Z → Equiv.Perm (Fin (n+1))) (g : Cube (Fin (n+1)) → ℚ)
    (hg : IsBounded (realCast g)) (γ B : ℚ) (hγ : 0 < (γ:ℝ)) (hγB : (γ:ℝ) ≤ (B:ℝ))
    (good : Z → Prop) {β : ℝ} (hgood : β ≤ p.expect (indicator good))
    (hv : ∀ z, good z → ∃ v : Cube (Fin (n+1)) → ℝ,
      l2Norm v ≤ (B:ℝ) ∧ (γ:ℝ) ≤ correlation (realCast g) v ∧
      HasLowRankCuts (order z) v R ((γ:ℝ) / (16*((n+1:ℕ):ℝ))))
    (a : ℕ) {m b : ℕ} (hm : 0 < m) (hb : 0 < b)
    (hsize : 64 / (((γ:ℝ)/(B:ℝ))^2/64/2)^2 ≤ (m:ℝ)) :
    let Seed := RationalSweepSeed n R (8*(γ/B))
    let μ := p.prod (trialUniformLaw Seed)
    let δ : ℚ := (γ/B)^2/64
    let weak (z : Z × Seed) := rationalSpectralWeak n R (8*(γ/B)) (order z.1) g z.2
    let validation := trialUniformLaw (Samples (Samples (Cube (Fin (n+1))) m) b)
    ((sampleLaw μ a).prod validation).expect (indicator (fun z =>
      correlation (realCast g) (realCast (rationalValidatedTrials weak g δ a m b z.1 z.2)) <
        (δ:ℝ)/2)) ≤ (1-3*β/4)^a + (a:ℝ)*(19/32:ℝ)^b := by
  dsimp only
  let Seed := RationalSweepSeed n R (8*(γ/B))
  let μ := p.prod (trialUniformLaw Seed)
  let δ : ℚ := (γ/B)^2/64
  let weak (z : Z × Seed) := rationalSpectralWeak n R (8*(γ/B)) (order z.1) g z.2
  have hδ : (δ:ℝ) = ((γ:ℝ)/(B:ℝ))^2/64 := by simp [δ]
  have hδp : 0 < (δ:ℝ) := by
    have hB := hγ.trans_le hγB
    rw [hδ]
    positivity
  have hweak (s : Z × Seed) : IsBounded (realCast (weak s)) := by
    intro x
    simp only [weak, rationalSpectralWeak, rationalTerminalFinalize, realCast_apply, rationalClip_cast]
    exact abs_clip_le_one _
  let Q (s : Z × Seed) := trialHasEdge g δ (weak s)
  have hE : μ.expect (indicator Q) =
      p.expect (fun z => eventMass (fun t : Seed => Q (z,t))) := by
    unfold μ Law.expect eventMass average
    simp only [Law.prod, Fintype.sum_prod_type, trialUniformLaw, Finset.mul_sum, mul_assoc]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro t _
    have he : indicator Q (z,t) = indicator (fun t => Q (z,t)) t := by
      unfold indicator
      by_cases h : Q (z,t) <;> simp only [h, if_true, if_false]
    rw [he]
  have hP : 3*β/4 ≤ μ.expect (indicator Q) := by
    rw [hE]
    unfold Q trialHasEdge
    simp only [hδ, weak]
    exact rationalSpectralWeak_sampledOrder_success p order g hg γ B hγ hγB good hgood hv
  have hsum : μ.expect (indicator Q) + μ.expect (indicator (fun s => ¬ Q s)) = 1 := by
    rw [← LeanPapers.DirectSums.Risk.Law.expect_add]
    have hpoint (s : Z × Seed) : indicator Q s + indicator (fun s => ¬ Q s) s = 1 := by
      by_cases h : Q s <;> simp [indicator, h]
    rw [funext hpoint, Law.expect_const]
  have hf : μ.expect (indicator fun s => ¬ Q s) ≤ 1 - 3*β/4 := by linarith
  exact rationalValidatedTrials_failure_le μ weak g δ hδp hg hweak hf a hm hb (by rwa [hδ])

end
end LeanPapers.LowRankCuts
