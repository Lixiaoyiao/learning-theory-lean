import LeanPapers.LowRankCuts.BagOrdering

/-! Coordinate equivariance of the graph constructed from actual query tapes. -/

namespace LeanPapers.LowRankCuts
open scoped BigOperators Classical
noncomputable section

variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]

def cubePullback (e : I ≃ V) (f : Cube V → ℝ) (x : Cube I) : ℝ := f (x ∘ e.symm)

def mapEnergyTape {I V : Type*} (e : I ≃ V) : (m : ℕ) → EnergyTape V m → EnergyTape I m
  | 0, _ => PUnit.unit
  | m+1, z => (z.1 ∘ e, mapEnergyTape e m z.2)

omit [Fintype I] [Fintype V] in
theorem flipBit_pullback (e : I ≃ V) (i : I) (x : Cube I) :
    flipBit i x ∘ e.symm = flipBit (e i) (x ∘ e.symm) := by
  funext v
  by_cases h : v = e i
  · subst v
    simp
  · have h' : e.symm v ≠ i := fun he => h (by rw [← he,e.apply_symm_apply])
    simp only [Function.comp_apply,flipBit_of_ne h',flipBit_of_ne h]

omit [Fintype I] [Fintype V] in
theorem queryDerivative_pullback (e : I ≃ V) (f : Cube V → ℝ) (i : I) :
    queryDerivative i (cubePullback e f) = cubePullback e (queryDerivative (e i) f) := by
  funext x
  unfold queryDerivative cubePullback
  rw [flipBit_pullback]

omit [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V] in
private theorem sampleSum_pullback (e : I ≃ V) (f : Cube V → ℝ) (m : ℕ) (z : EnergyTape V m) :
    sampleSum (energyObservation (cubePullback e f)) m (mapEnergyTape e m z) =
      sampleSum (energyObservation f) m z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rcases z with ⟨p,z⟩
    simp only [sampleSum,mapEnergyTape,ih z]
    unfold energyObservation cubePullback
    have h1 : (fun i => (p (e i)).1) ∘ e.symm = fun i => (p i).1 := by funext i; simp
    have h2 : (fun i => (p (e i)).2) ∘ e.symm = fun i => (p i).2 := by funext i; simp
    rw [show (fun i => ((p ∘ e) i).1) ∘ e.symm = _ from h1,
      show (fun i => ((p ∘ e) i).2) ∘ e.symm = _ from h2]

omit [Fintype I] [Fintype V] in
theorem vertexEstimate_pullback (e : I ≃ V) (f : Cube V → ℝ) (m : ℕ) (z : EnergyTape V m) (i : I) :
    vertexEstimate (cubePullback e f) (mapEnergyTape e m z) i = vertexEstimate f z (e i) := by
  unfold vertexEstimate sampleMean
  rw [queryDerivative_pullback,sampleSum_pullback]

omit [Fintype I] [Fintype V] in
theorem pairEstimate_pullback (e : I ≃ V) (f : Cube V → ℝ) (m : ℕ) (z : EnergyTape V m) (i j : I) :
    pairEstimate (cubePullback e f) (mapEnergyTape e m z) i j = pairEstimate f z (e i) (e j) := by
  unfold pairEstimate sampleMean
  rw [queryDerivative_pullback,queryDerivative_pullback,sampleSum_pullback]

theorem noiseCorrelation_pullback (e : I ≃ V) (f g : Cube V → ℝ) (α : ℝ) :
    noiseCorrelation α (cubePullback e f) (cubePullback e g) = noiseCorrelation α f g := by
  let E := Equiv.arrowCongr e (Equiv.refl (Bool × Bool))
  let φ (p : V → Bool × Bool) := noisePairMass α p * f (fun i => (p i).1) * g (fun i => (p i).2)
  unfold noiseCorrelation
  change _ = ∑ p, φ p
  rw [← E.sum_comp φ]
  apply Finset.sum_congr rfl
  intro p _
  have he (v : V) : E p v = p (e.symm v) := rfl
  have hm : noisePairMass α (E p) = noisePairMass α p := by
    unfold noisePairMass
    rw [← e.prod_comp (fun v => noiseBitMass α (E p v))]
    simp [he]
  simp only [φ,hm,cubePullback,he]
  rfl

theorem vertexEnergy_pullback (e : I ≃ V) (f : Cube V → ℝ) (α : ℝ) (i : I) :
    vertexEnergy α (cubePullback e f) i = vertexEnergy α f (e i) := by
  rw [← noiseCorrelation_queryDerivative, queryDerivative_pullback, noiseCorrelation_pullback,
    noiseCorrelation_queryDerivative]

theorem pairEnergy_pullback (e : I ≃ V) (f : Cube V → ℝ) (α : ℝ) (i j : I) :
    pairEnergy α (cubePullback e f) i j = pairEnergy α f (e i) (e j) := by
  rw [← noiseCorrelation_queryDerivative_pair, queryDerivative_pullback, queryDerivative_pullback,
    noiseCorrelation_pullback, noiseCorrelation_queryDerivative_pair]

omit [Fintype I] [Fintype V] in
theorem observedPair_pullback (e : I ≃ V) (f : Cube V → ℝ) (m : ℕ) (z w : EnergyTape V m) (η τ : ℝ) (i j : I) :
    observePair (graphUpper (cubePullback e f) (mapEnergyTape e m z) η)
      (graphLower (cubePullback e f) (mapEnergyTape e m w) η) τ i j ↔
    observePair (graphUpper f z η) (graphLower f w η) τ (e i) (e j) := by
  simp only [observePair,graphUpper,graphLower,vertexEstimate_pullback,pairEstimate_pullback]

end
end LeanPapers.LowRankCuts
