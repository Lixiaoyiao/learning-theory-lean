import A4CHAtomicGridTrace
import A4CHAtomicPrior

/-! A finite prior whose Bayes value is below the requested accuracy
produces a literal test-first risk-grid witness in the atomic model. -/

open LeanPapers.DirectSums.Risk A4SectionRisk Lattice
open scoped bSet Flypitch Classical BigOperators

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- The checked scalar graph evaluations consumed by the probability grid. -/
structure AtomicGridArithmetic (d : ModelRiskCutNames B) : Prop where
  natZero : d.natZero = bSet.of_nat 0
  realZero : d.realZero = groundRealCut B 0
  realMem : ∀ a : ℚ, (⊤ : B) ≤ groundRealCut B (a:ℝ) ∈ᴮ d.reals
  natOrder : ∀ j m : ℕ, (bSet.pair (bSet.of_nat j) (bSet.of_nat m) ∈ᴮ d.natOrder) =
    if j ≤ m then ⊤ else ⊥
  successor : ∀ j : ℕ, (⊤ : B) ≤ bSet.pair (bSet.of_nat j) (bSet.of_nat (j+1)) ∈ᴮ d.succ
  floor : ∀ (m j : ℕ) (a : ℚ),
    (bSet.pair (bSet.pair (bSet.of_nat m) (groundRealCut B (a:ℝ))) (bSet.of_nat j) ∈ᴮ d.floor) =
      if ⌊(m:ℝ)*(a:ℝ)⌋₊ = j then ⊤ else ⊥
  addWeight : ∀ (m j : ℕ) (p u : ℚ), (⊤ : B) ≤
    bSet.pair (bSet.pair (bSet.of_nat m) (bSet.pair (bSet.of_nat j)
      (bSet.pair (groundRealCut B (p:ℝ)) (groundRealCut B (u:ℝ)))))
      (groundRealCut B ((u+((j:ℚ)/(m:ℚ))*p : ℚ):ℝ)) ∈ᴮ d.addWeight
  compare : ∀ (m : ℕ) (q a : ℚ), a + 1/(m:ℚ) < 1-q → (⊤ : B) ≤
    bSet.pair (bSet.pair (bSet.of_nat m) (groundRealCut B (a:ℝ))) (groundRatTag B q) ∈ᴮ d.gridLess

variable {Tr Te : Type} [Fintype Tr] [Fintype Te]

def rationalAtomLaw {F : Type} [Fintype F] (w : F → ℚ) (hW : ∀ i, 0 ≤ w i) (hTot : ∑ i, w i = 1) : Law F where
  mass i := (w i:ℝ)
  mass_nonneg i := by exact_mod_cast hW i
  sum_mass := by exact_mod_cast hTot

private theorem atomicRationalMass_unit {F : Type} [Fintype F] (w : F → ℚ) (hW : ∀ i, 0 ≤ w i)
    (hTot : ∑ i, w i = 1) (mask : F → Bool) :
    0 ≤ atomicRationalMass w mask ∧ atomicRationalMass w mask ≤ 1 := by
  unfold atomicRationalMass
  refine ⟨Finset.sum_nonneg (fun i _ => ?_),?_⟩
  · split_ifs <;> first | exact hW i | rfl
  · rw [← hTot]
    apply Finset.sum_le_sum
    intro i _
    split_ifs <;> first | exact le_rfl | exact hW i

theorem atomicGridPartial_le_average (u score : Tr → ℚ) (hu : ∀ i, 0 ≤ u i)
    (hs : ∀ i, 0 ≤ score i ∧ score i ≤ 1) {m : ℕ} (hm : 0 < m) :
    atomicGridPartial m (fun j => atomicRationalMass u (atomicGridCellMask score m j)) (m+1) ≤
      ∑ i, u i * score i := by
  let j (i : Tr) := ⌊(m:ℝ)*(score i:ℝ)⌋₊
  have hFloor (i : Tr) : ((j i:ℕ):ℝ) ≤ (m:ℝ)*(score i:ℝ) :=
    Nat.floor_le (mul_nonneg (by positivity) (by exact_mod_cast (hs i).1))
  have hBound (i : Tr) : j i ≤ m := by
    have h : (m:ℝ)*(score i:ℝ) ≤ (m:ℝ) := mul_le_of_le_one_right (by positivity)
      (by exact_mod_cast (hs i).2)
    exact_mod_cast (hFloor i).trans h
  have hm' : (0:ℚ) < m := by exact_mod_cast hm
  have hFrac (i : Tr) : ((j i:ℚ)/(m:ℚ)) ≤ score i := by
    apply (div_le_iff₀ hm').mpr
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact (hFloor i).trans_eq (mul_comm _ _)
  calc
    _ = ∑ i, ((j i:ℚ)/(m:ℚ))*u i := by
      unfold atomicGridPartial atomicRationalMass
      simp only [Finset.mul_sum,atomicGridCellMask,decide_eq_true_eq]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      change (∑ k ∈ Finset.range (m+1), ((k:ℚ)/(m:ℚ)) * (if j i = k then u i else 0)) = _
      rw [Finset.sum_eq_single (j i)]
      · simp only [if_true]
      · intro k _ hk
        rw [if_neg (Ne.symm hk),mul_zero]
      · exact fun h => False.elim (h (Finset.mem_range.mpr (Nat.lt_succ_of_le (hBound i))))
    _ ≤ ∑ i, u i * score i := by
      apply Finset.sum_le_sum
      intro i _
      rw [mul_comm _ (u i)]
      exact mul_le_mul_of_nonneg_left (hFrac i) (hu i)

set_option maxHeartbeats 1500000 in
/-- A strict deficit in the actual atomic test-first success sum provides
a positive mesh witnessing the literal first-order grid test. -/
theorem atomicModel_gridBelow_of_average {Γ : B} (d : ModelRiskCutNames B) (arith : AtomicGridArithmetic d)
    (rule t : bSet B) (train : Tr → bSet B) (test : Te → bSet B) (u : Tr → ℚ) (v : Te → ℚ)
    (hTrain : d.training = atomicCarrier train) (hTest : d.testing = atomicCarrier test)
    (hTrainLaw : d.trainMeasure = atomicProbabilityGraph train (fun i => (u i:ℝ)))
    (hTestLaw : d.testMeasure = atomicProbabilityGraph test (fun i => (v i:ℝ)))
    (hTrainSep : ∀ i j, i ≠ j → (train i =ᴮ train j) = ⊥)
    (hTestSep : ∀ i j, i ≠ j → (test i =ᴮ test j) = ⊥)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hvTotal : ∑ i, v i = 1)
    (q : ℚ) (mask : Tr → Te → Bool)
    (hMask : ∀ i k, Γ ≤ if mask i k then successAtValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t (train i) (test k)
      else (successAtValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t (train i) (test k))ᶜ)
    (hGap : (∑ i, u i * atomicRationalMass v (mask i)) < 1-q) :
    ∃ m : ℕ, 0 < m ∧ Γ ≤ d.below rule t (bSet.of_nat m) (groundRatTag B q) := by
  let score (i : Tr) := atomicRationalMass v (mask i)
  let avg := ∑ i, u i * score i
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hGap : 0 < 1-q-avg)
  let m := k+1
  have hm : 0 < m := Nat.succ_pos k
  have hmGap : (1 : ℚ)/(m:ℚ) < 1-q-avg := by simpa only [m,Nat.cast_add,Nat.cast_one] using hk
  let μ (j : ℕ) := atomicRationalMass u (atomicGridCellMask score m j)
  have hGrid : atomicGridPartial m μ (m+1) ≤ avg :=
    atomicGridPartial_le_average u score hu (fun i => atomicRationalMass_unit v hv hvTotal (mask i)) hm
  have hCell (j : ℕ) : Γ ≤ atomicModelCellMass d rule t m j (groundRealCut B (μ j:ℝ)) :=
    atomicModel_gridCellMass_of_success d rule t train test u v hTrain hTest hTrainLaw hTestLaw
      hTrainSep hTestSep arith.realMem m j (arith.floor m j) mask hMask
  exact ⟨m,hm,atomicModel_gridBelow_of_cellMasses d rule t m μ q arith.natZero arith.realZero arith.realMem
    (fun j => arith.natOrder j m) arith.successor (arith.addWeight m) (arith.compare m q)
    (fun j _ => hCell j) (by linarith)⟩

private theorem atomicSuccess_rational_eq {Θ : Type} (u : Tr → ℚ) (v : Te → ℚ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (huTotal : ∑ i, u i = 1) (hvTotal : ∑ i, v i = 1)
    (mask : Tr → Te → Θ → Bool) (i : Θ) :
    ((∑ j, u j * atomicRationalMass v (fun k => mask j k i) : ℚ) : ℝ) =
      atomicTestFirstSuccess (rationalAtomLaw u hu huTotal) (rationalAtomLaw v hv hvTotal) mask i := by
  unfold atomicTestFirstSuccess Law.expect
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  rw [atomicRationalMass_cast]
  congr 1
  unfold atomicMass
  apply Finset.sum_congr rfl
  intro k _
  cases he : mask j k i <;> simp [he,rationalAtomLaw]

set_option maxHeartbeats 1400000 in
/-- A finite prior with Bayes expectation below the accuracy threshold
refutes the literal upper-grid requirement of the actual named rule. -/
theorem atomicNamedPrior_grid_witness {Θ O Y : Type} [Fintype Θ] [Fintype O] [Fintype Y] [Nonempty Y]
    {Γ : B} (hNonzero : Γ ≠ ⊥) (d : ModelRiskCutNames B) (arith : AtomicGridArithmetic d)
    (π : Law Θ) (rule : bSet B) (t : Θ → bSet B) (train : Tr → bSet B) (test : Te → bSet B)
    (u : Tr → ℚ) (v : Te → ℚ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (huTotal : ∑ i, u i = 1) (hvTotal : ∑ i, v i = 1)
    (hTrain : d.training = atomicCarrier train) (hTest : d.testing = atomicCarrier test)
    (hTrainLaw : d.trainMeasure = atomicProbabilityGraph train (fun i => (u i:ℝ)))
    (hTestLaw : d.testMeasure = atomicProbabilityGraph test (fun i => (v i:ℝ)))
    (hTrainSep : ∀ i j, i ≠ j → (train i =ᴮ train j) = ⊥) (hTestSep : ∀ i j, i ≠ j → (test i =ᴮ test j) = ⊥)
    (obs : Tr → Te → Θ → O) (label : Tr → Te → Θ → Y) (a : O → bSet B) (y : Y → bSet B)
    (hSep : ∀ u v, u ≠ v → (y u =ᴮ y v) = ⊥)
    (hObs : Γ ≤ bSet.is_func d.obsGraph) (hLab : Γ ≤ bSet.is_func d.labelGraph) (hRule : Γ ≤ bSet.is_func rule)
    (hO : ∀ j k i, Γ ≤ bSet.pair (bSet.pair (t i) (bSet.pair (train j) (test k))) (a (obs j k i)) ∈ᴮ d.obsGraph)
    (hL : ∀ j k i, Γ ≤ bSet.pair (bSet.pair (t i) (bSet.pair (train j) (test k))) (y (label j k i)) ∈ᴮ d.labelGraph)
    (mask : Tr → Te → Θ → Bool)
    (hMask : ∀ j k i, Γ ≤ if mask j k i then successAtValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier
      (t i) (train j) (test k) else (successAtValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier
        (t i) (train j) (test k))ᶜ)
    (q : ℚ)
    (hBayes : atomicTestFirstBayes (rationalAtomLaw u hu huTotal) (rationalAtomLaw v hv hvTotal) π obs label < 1-(q:ℝ)) :
    ∃ i : Θ, ∃ m : ℕ, 0 < m ∧ Γ ≤ d.below rule (t i) (bSet.of_nat m) (groundRatTag B q) := by
  let P := rationalAtomLaw u hu huTotal
  let Q := rationalAtomLaw v hv hvTotal
  have hMean := atomicNamedPrior_testFirst_bound P Q π rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t
    train test obs label a y hSep mask hNonzero hObs hLab hRule hO hL
    (fun j k i hi => by simpa only [hi,if_true] using hMask j k i)
  have hOne : ∃ i, atomicTestFirstSuccess P Q mask i < 1-(q:ℝ) := by
    by_contra! hall
    have h := π.expect_mono hall
    rw [Law.expect_const] at h
    exact (not_lt_of_ge (h.trans hMean)) hBayes
  obtain ⟨i,hi⟩ := hOne
  have hGap : (∑ j, u j * atomicRationalMass v (fun k => mask j k i)) < 1-q := by
    apply (Rat.cast_lt (K := ℝ)).mp
    rw [atomicSuccess_rational_eq u v hu hv huTotal hvTotal mask i, Rat.cast_sub, Rat.cast_one]
    exact hi
  exact ⟨i,atomicModel_gridBelow_of_average d arith rule (t i) train test u v hTrain hTest hTrainLaw hTestLaw
    hTrainSep hTestSep hu hv hvTotal q (fun j k => mask j k i) (fun j k => hMask j k i) hGap⟩

#print axioms atomicGridPartial_le_average
#print axioms atomicModel_gridBelow_of_average
#print axioms atomicNamedPrior_grid_witness

end A4CH
