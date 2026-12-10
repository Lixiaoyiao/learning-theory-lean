import LeanPapers.LowRankCuts.CommonDNFGraph
import LeanPapers.LowRankCuts.PreparedDNFTrials

/-! A complete common schedule for the center draws and the weak validation. -/

namespace LeanPapers.LowRankCuts
open scoped BigOperators Classical
open LeanPapers.DirectSums.Risk (Law)
noncomputable section

def commonDNFGraphDegree (s r k : ℕ) (γ : ℝ) : ℕ :=
  ⌈(1-commonDNFNoise s r k γ)⁻¹ / commonDNFThreshold s r k γ⌉₊

def commonDNFBagDegree (s r k : ℕ) (γ : ℝ) : ℕ :=
  (commonDNFGraphDegree s r k γ+1)^2

def commonDNFCenterRate (s r k : ℕ) (γ : ℝ) : ℝ :=
  1/(8*((commonDNFBagDegree s r k γ:ℝ)+1))

def commonDNFMarkRadius (s r k : ℕ) (γ : ℝ) : ℝ :=
  4 / commonDNFCenterRate s r k γ

def commonDNFNormBudget (s r k : ℕ) (γ : ℝ) : ℝ :=
  preparedWitnessNormBudget r γ (commonDNFMarkRadius s r k γ)

def commonDNFComponentCap (n s r k : ℕ) (γ : ℝ) : ℕ :=
  ⌈Real.log ((n:ℝ)*commonDNFCenterRate s r k γ*16*commonDNFNormBudget s r k γ/(dyadicMass k*γ)) /
    Real.log 2⌉₊+1

def commonDNFHit (k : ℕ) (γ : ℚ) : ℚ := γ / (8*2^k)

def commonDNFNorm (s r k : ℕ) (γ : ℝ) : ℚ := (⌈commonDNFNormBudget s r k γ⌉₊ : ℕ) + 1

def commonDNFCutoff (n s r k : ℕ) (γ : ℚ) : ℝ :=
  preparedSweepCutoff n r (commonDNFComponentCap n s r k γ) γ
    (commonDNFMarkRadius s r k γ) (commonDNFHit k γ)

def commonDNFRank (n s r k : ℕ) (γ : ℚ) : ℕ :=
  preparedWitnessRank s r γ (commonDNFCutoff n s r k γ)

def commonDNFTrialScore (s r k : ℕ) (γ : ℚ) : ℚ :=
  (commonDNFHit k γ / commonDNFNorm s r k γ)^2/64

def commonDNFTrialProbability (s r k : ℕ) (γ : ℝ) : ℝ :=
  3*(5*(dyadicMass k*γ)/(16*commonDNFNormBudget s r k γ))/4

def commonDNFTrialCount (s r k : ℕ) (γ : ℝ) : ℕ :=
  ⌈7 / commonDNFTrialProbability s r k γ⌉₊+1

def commonDNFValidationSamples (s r k : ℕ) (γ : ℚ) : ℕ :=
  rationalBlockSamples (commonDNFTrialScore s r k γ / 2)

def commonDNFValidationBlocks (s r k : ℕ) (γ : ℝ) : ℕ :=
  validationBlockCount (commonDNFTrialCount s r k γ)

theorem commonDNFCenterRate_budgets (s r k : ℕ) (γ : ℝ) :
    0 < commonDNFCenterRate s r k γ ∧ commonDNFCenterRate s r k γ ≤ 1 ∧
      4*commonDNFCenterRate s r k γ*commonDNFBagDegree s r k γ ≤ 1/2 := by
  let d : ℝ := commonDNFBagDegree s r k γ
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have h : 0 < 8*(d+1) := by positivity
  change 0 < 1/(8*(d+1)) ∧ 1/(8*(d+1)) ≤ 1 ∧ 4*(1/(8*(d+1)))*d ≤ 1/2
  refine ⟨by positivity, (div_le_one₀ h).mpr (by linarith),?_⟩
  rw [show 4*(1/(8*(d+1)))*d = (4*d)/(8*(d+1)) by ring]
  apply (div_le_iff₀ h).mpr
  linarith

theorem commonDNFMarkRadius_ge_one (s r k : ℕ) (γ : ℝ) : 1 ≤ commonDNFMarkRadius s r k γ :=
  (le_div_iff₀ (commonDNFCenterRate_budgets s r k γ).1).mpr (by
    simpa using (commonDNFCenterRate_budgets s r k γ).2.1.trans (by norm_num : (1:ℝ) ≤ 4))

theorem commonDNFComponentCap_budget {n : ℕ} (hn : 0 < n) (s r k : ℕ) {γ : ℝ}
    (hγ : 0 < γ) :
    0 < commonDNFComponentCap n s r k γ ∧
      (n:ℝ)*commonDNFCenterRate s r k γ * dyadicMass (commonDNFComponentCap n s r k γ) ≤
        (dyadicMass k*γ)/(16*commonDNFNormBudget s r k γ) := by
  let B := commonDNFNormBudget s r k γ
  let q := commonDNFCenterRate s r k γ
  let α := dyadicMass k*γ
  let K := commonDNFComponentCap n s r k γ
  let x := (n:ℝ)*q*16*B/α
  have hB : 0 < B := preparedWitnessNorm_positive _ _ _ (commonDNFMarkRadius_ge_one s r k γ)
  have hq : 0 < q := (commonDNFCenterRate_budgets s r k γ).1
  have hα : 0 < α := mul_pos (dyadicMass_pos _) hγ
  have hx : 0 < x := by unfold x; positivity
  refine ⟨by unfold commonDNFComponentCap; omega,?_⟩
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hceil : (Real.log x / Real.log 2) ≤ (K:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ ⌈Real.log x / Real.log 2⌉₊)
  have hPow := Real.exp_le_exp.mpr ((div_le_iff₀ hl).mp hceil)
  rw [Real.exp_log hx, exp_log_two_width] at hPow
  change (n:ℝ)*q*((2:ℝ)^K)⁻¹ ≤ α/(16*B)
  have hh := (div_le_iff₀ hα).mp hPow
  rw [← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity : 0 < (2:ℝ)^K) (by positivity : 0 < 16*B)).mpr
  simpa only [mul_assoc, mul_comm α] using hh

theorem commonDNFHit_cast (k : ℕ) (γ : ℚ) :
    (commonDNFHit k γ:ℝ) = dyadicMass k*(γ:ℝ)/8 := by
  unfold commonDNFHit dyadicMass
  push_cast
  simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

theorem commonDNFNorm_bound (s r k : ℕ) (γ : ℝ) :
    commonDNFNormBudget s r k γ ≤ (commonDNFNorm s r k γ:ℝ) := by
  unfold commonDNFNorm
  push_cast
  exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)

theorem commonDNFTrialCount_budget (s r k : ℕ) {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) :
    0 < commonDNFTrialProbability s r k γ ∧ commonDNFTrialProbability s r k γ ≤ 1 ∧
      7 ≤ (commonDNFTrialCount s r k γ:ℝ)*commonDNFTrialProbability s r k γ := by
  let B := commonDNFNormBudget s r k γ
  let σ := commonDNFTrialProbability s r k γ
  have hB : 1 ≤ B := preparedWitnessNorm_ge_one _ _ _ (commonDNFMarkRadius_ge_one s r k γ)
  have hp : 0 < B := by linarith
  have he : σ = 15*(dyadicMass k*γ)/(64*B) := by unfold σ commonDNFTrialProbability B; ring
  have hσ : 0 < σ := by rw [he]; exact div_pos (mul_pos (by norm_num) (mul_pos (dyadicMass_pos k) hγ)) (by positivity)
  refine ⟨hσ,?_ ,?_⟩
  · change σ ≤ 1
    rw [he]
    apply (div_le_one₀ (by positivity)).mpr
    have h := mul_le_mul (dyadicMass_le_one k) hγ₁ hγ.le zero_le_one
    linarith
  · have h : 7/σ ≤ (commonDNFTrialCount s r k γ:ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ ⌈7/σ⌉₊)
    exact (div_le_iff₀ hσ).mp h

theorem dnfObservedDegree_le {n m : ℕ} {α τ η : ℝ} (hα : 0 ≤ α) (hα₁ : α < 1) (hτ : 0 < τ)
    (f : Cube (Fin n) → ℝ) (z w : EnergyTape (Fin n) m) :
    (∀ i, |vertexEstimate f z i - vertexEnergy α f i| ≤ η) →
    (∀ i j, |pairEstimate f w i j - pairEnergy (α^2) f i j| ≤ η) →
    ∀ i, ((observedNeighbors (graphUpper f z η) (graphLower f w η) τ i).card:ℝ) ≤ (1-α)⁻¹/τ := by
  let E := vertexEnergy α f
  let P := pairEnergy (α^2) f
  intro hv hp i
  have hE (v : Fin n) : E v ≤ graphUpper f z η v := by
    have hab := (abs_le.mp (hv v)).1
    unfold E graphUpper
    linarith
  have hP₀ (v u : Fin n) : 0 ≤ P v u := by
    unfold P pairEnergy
    exact Finset.sum_nonneg (fun _ _ => by split <;> positivity)
  have hP (v u : Fin n) : graphLower f w η v u ≤ P v u := by
    have hab := (abs_le.mp (hp v u)).2
    change max 0 (pairEstimate f w v u - η) ≤ P v u
    exact max_le (hP₀ v u) (by unfold P; linarith)
  have hE₀ (v : Fin n) : 0 ≤ E v := by
    unfold E vertexEnergy
    exact Finset.sum_nonneg (fun _ _ => by split <;> positivity [hα])
  have hrow (v : Fin n) : (∑ u ∈ Finset.univ.erase v,P v u) ≤ (1-α)⁻¹*E v := by
    have he (u : Fin n) : P v u = P u v := by simp [P,pairEnergy,and_comm]
    simp_rw [he]
    exact pairEnergy_sum_le hα hα₁ f v
  exact observedNeighbors_degree_le (τ := τ) hτ (inv_nonneg.mpr (sub_nonneg.mpr hα₁.le))
    hE₀ hP₀ hE hP hrow i

theorem commonDNFObservedDegree {n s r k m : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (f : Cube (Fin n) → ℝ) (z w : EnergyTape (Fin n) m) :
    let α := commonDNFNoise s r k γ
    let τ := commonDNFThreshold s r k γ
    let η := commonDNFPrecision n s r k γ
    (∀ i, |vertexEstimate f z i - vertexEnergy α f i| ≤ η) →
    (∀ i j, |pairEstimate f w i j - pairEnergy (α^2) f i j| ≤ η) →
    ∀ i, (observedNeighbors (graphUpper f z η) (graphLower f w η) τ i).card ≤ commonDNFGraphDegree s r k γ := by
  let D := commonDNFDegree s r k γ
  have hα := dnfGraphNoise_budget D
  have ht := dnfGraph_estimation_budgets D (r*commonDNFWidth s r γ) n
    hγ (show 0 < dnfIndependentL4 r γ from Real.exp_pos _) hα.1 hα.2.1
  dsimp only
  intro hv hp i
  have h := dnfObservedDegree_le hα.1.le hα.2.1 ht.1 f z w hv hp i
  exact_mod_cast h.trans (Nat.le_ceil _)

end
end LeanPapers.LowRankCuts
