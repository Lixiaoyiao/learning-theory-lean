import LeanPapers.LowRankCuts.CommonDNFGraph
import LeanPapers.LowRankCuts.RationalDNFGraphCaps
import LeanPapers.LowRankCuts.RationalEnergyGraph

/-! The energy graph computes its entire schedule from the rational target
and the declared term, read and head bounds. -/

namespace LeanPapers.LowRankCuts
open LeanPapers.DirectSums.Risk (Law)

def rationalCommonDNFNoise (s r k : ℕ) (γ : ℚ) : ℚ :=
  rationalDNFGraphNoise (rationalDNFDegree s r k γ)

def rationalCommonDNFThreshold (s r k : ℕ) (γ : ℚ) : ℚ :=
  rationalDNFGraphThreshold γ (rationalDNFGraphMomentBound r γ) (rationalCommonDNFNoise s r k γ)
    (rationalDNFDegree s r k γ) (r*rationalDNFWidth s r γ)

def rationalCommonDNFPrecision (n s r k : ℕ) (γ : ℚ) : ℚ :=
  rationalDNFGraphPrecision γ (rationalDNFGraphMomentBound r γ) (rationalCommonDNFNoise s r k γ)
    (rationalDNFDegree s r k γ) n

@[irreducible] def rationalCommonDNFGraphSamples (n s r k : ℕ) (γ : ℚ) : ℕ :=
  ⌈4*((n:ℚ)+(n:ℚ)^2)/(rationalCommonDNFPrecision n s r k γ)^2⌉₊+1

abbrev RationalCommonDNFGraphTape (n s r k : ℕ) (γ : ℚ) :=
  EnergyTape (Fin n) (rationalCommonDNFGraphSamples n s r k γ) ×
    EnergyTape (Fin n) (rationalCommonDNFGraphSamples n s r k γ)

def rationalCommonDNFEdge (n s r k : ℕ) (γ : ℚ) (f : Cube (Fin n) → ℚ)
    {m : ℕ} (z : EnergyTape (Fin n) m × EnergyTape (Fin n) m) : Fin n → Fin n → Bool :=
  rationalObservedEdge (m := m) f z.1 z.2 (rationalCommonDNFPrecision n s r k γ)
    (rationalCommonDNFThreshold s r k γ)

def rationalCommonDNFBags (n s r k : ℕ) (γ : ℚ) (f : Cube (Fin n) → ℚ)
    {m : ℕ} (z : EnergyTape (Fin n) m × EnergyTape (Fin n) m) : Fin n → Finset (Fin n) :=
  rationalClosedBag (m := m) f z.1 z.2 (rationalCommonDNFPrecision n s r k γ)
    (rationalCommonDNFThreshold s r k γ)

noncomputable def rationalCommonDNFGraphLaw (n s r k : ℕ) (γ : ℚ) :
    Law (RationalCommonDNFGraphTape n s r k γ) :=
  let α : ℝ := rationalCommonDNFNoise s r k γ
  have hα : 0 < α ∧ α < 1 := by
    simpa only [α,rationalCommonDNFNoise,rationalDNFGraphNoise_cast] using
      ⟨(dnfGraphNoise_budget (rationalDNFDegree s r k γ)).1,
        (dnfGraphNoise_budget (rationalDNFDegree s r k γ)).2.1⟩
  (sampleLaw (cubeNoiseLaw α (by linarith) hα.2.le) _).prod
    (sampleLaw (cubeNoiseLaw (α^2) (by nlinarith [sq_nonneg α])
      (by nlinarith [mul_nonneg hα.1.le (sub_nonneg.mpr hα.2.le)])) _)

def RationalCommonDNFGraphAccurate (n s r k : ℕ) (γ : ℚ) (f : Cube (Fin n) → ℚ)
    (z : RationalCommonDNFGraphTape n s r k γ) : Prop :=
  let α : ℝ := rationalCommonDNFNoise s r k γ
  let η : ℝ := rationalCommonDNFPrecision n s r k γ
  (∀ i, |vertexEstimate (realCast f) z.1 i - vertexEnergy α (realCast f) i| ≤ η) ∧
    (∀ i j, |pairEstimate (realCast f) z.2 i j - pairEnergy (α^2) (realCast f) i j| ≤ η)

theorem rationalCommonDNFGraphAccurate_failure (n s r k : ℕ) {γ : ℚ}
    (hγ : 0 < (γ:ℝ)) (hγ₁ : (γ:ℝ) ≤ 1) (f : Cube (Fin n) → ℚ) (hf : IsBounded (realCast f)) :
    (rationalCommonDNFGraphLaw n s r k γ).expect
      (indicator (fun z => ¬RationalCommonDNFGraphAccurate n s r k γ f z)) ≤ 1/4 := by
  let D := rationalDNFDegree s r k γ
  let α : ℝ := rationalCommonDNFNoise s r k γ
  let ηQ := rationalCommonDNFPrecision n s r k γ
  let η : ℝ := ηQ
  let m := rationalCommonDNFGraphSamples n s r k γ
  have hα : 0 < α ∧ α < 1 := by
    simpa only [α,rationalCommonDNFNoise,rationalDNFGraphNoise_cast] using
      ⟨(dnfGraphNoise_budget D).1,(dnfGraphNoise_budget D).2.1⟩
  have hB := (Real.exp_pos _).trans_le (dnfIndependentL4_le_rationalBound r hγ hγ₁)
  have hη : 0 < η := by
    unfold η ηQ rationalCommonDNFPrecision
    rw [rationalDNFGraphPrecision_cast]
    exact (dnfGraph_estimation_budgets D (r*rationalDNFWidth s r γ) n hγ hB hα.1 hα.2).2.2
  have hm : 0 < m := by unfold m rationalCommonDNFGraphSamples; omega
  have h := joint_energy_confidence hα.1.le hα.2.le hf hm hη
  have hr : ((n:ℝ)+(n:ℝ)^2)/((m:ℝ)*η^2) ≤ 1/4 := by
    let b : ℚ := 4*((n:ℚ)+(n:ℚ)^2)/ηQ^2
    have hb : b ≤ (m:ℚ) := by
      unfold m rationalCommonDNFGraphSamples
      exact (Nat.le_ceil b).trans (Nat.cast_le.mpr (Nat.le_succ _))
    have hb' : (b:ℝ) ≤ (m:ℝ) := by exact_mod_cast hb
    unfold b at hb'
    push_cast at hb'
    have ht := (div_le_iff₀ (pow_pos hη 2)).mp hb'
    exact (div_le_iff₀ (by positivity : 0 < (m:ℝ)*η^2)).mpr (by linarith)
  have h' := h.trans (by simpa only [Fintype.card_fin] using hr)
  simpa only [RationalCommonDNFGraphAccurate,not_and_or,not_forall,not_le,Prod.exists] using h'

open scoped Classical in
theorem rationalCommonDNFGraph_goodFiber {H N : Type*} [Fintype H] [DecidableEq H]
    [Fintype N] [DecidableEq N] {n m s r k : ℕ} (hr : 0 < r)
    (e : H ⊕ Fin n ≃ Fin m) (hs : Fintype.card N ≤ s) (hk : Fintype.card H ≤ k)
    {γ : ℚ} (hγ : 0 < (γ:ℝ)) (hγ₁ : (γ:ℝ) ≤ 1/16)
    (C : N → Conjunction (Fin n)) (U : Cube H → Finset N)
    (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ (C i).support)).card ≤ r)
    (f : Cube (Fin m) → ℚ) (hf : IsBounded (realCast f))
    (hedge : (γ:ℝ) ≤ average (fun h => correlation
      (fun x => realCast f (joinCube e h x)) (dnfSign (U h) (fun i => (C i).holds))))
    (z : RationalCommonDNFGraphTape m s r k γ) (hz : RationalCommonDNFGraphAccurate m s r k γ f z) :
    ∃ h : Cube H, (γ:ℝ)/2 ≤ correlation (fun x => realCast f (joinCube e h x))
      (preparedDNFMasked C (U h) r γ (tailGraph e (fun i j => rationalCommonDNFEdge m s r k γ f z i j = true))) := by
  let W := rationalDNFWidth s r γ
  let D := rationalDNFDegree s r k γ
  have hγ₂ : (γ:ℝ) ≤ 1 := hγ₁.trans (by norm_num)
  have hw : r * dnfWidthCutoff (Fintype.card N) γ ≤ W :=
    Nat.mul_le_mul_left _ ((dnfWidthCutoff_mono hs hγ).trans (dnfWidthCutoff_le_rational s hγ))
  have hD : dnfShortDegree r γ * dnfShortWidth r γ + dnfLongDegree r γ*W + Fintype.card H ≤ D :=
    Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul (dnfShortDegree_le_rational r hγ)
      (dnfShortWidth_le_rational r hr hγ hγ₂)) (Nat.mul_le_mul_right _ (dnfLongDegree_le_rational r hγ))) hk
  have hB := dnfIndependentL4_le_rationalBound r hγ hγ₂
  have he : (fun i j => rationalCommonDNFEdge m s r k γ f z i j = true) =
      observePair (graphUpper (realCast f) z.1 (rationalCommonDNFPrecision m s r k γ))
        (graphLower (realCast f) z.2 (rationalCommonDNFPrecision m s r k γ))
        (rationalCommonDNFThreshold s r k γ) := by
    funext i j
    exact propext (rationalObservedEdge_eq f _ _ _ _ i j)
  rw [he]
  simp only [RationalCommonDNFGraphAccurate,rationalCommonDNFThreshold,rationalCommonDNFPrecision,rationalDNFGraphThreshold_cast,
    rationalDNFGraphPrecision_cast,rationalCommonDNFNoise,rationalDNFGraphNoise_cast] at hz ⊢
  exact dnfGraph_goodFiber_of_momentBound hr e hγ hγ₁ hw hD hB C U hread (realCast f) hf hedge
    z.1 z.2 hz.1 hz.2

end LeanPapers.LowRankCuts
