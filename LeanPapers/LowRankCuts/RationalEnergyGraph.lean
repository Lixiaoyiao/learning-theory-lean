import LeanPapers.LowRankCuts.EnergyReindex
import LeanPapers.LowRankCuts.RationalSampling

/-! Execute the full observed graph over rationals, using sampled oracle calls. -/

namespace LeanPapers.LowRankCuts

variable {I : Type*} [Fintype I] [DecidableEq I]

def rationalQueryDerivative (i : I) (f : Cube I → ℚ) (x : Cube I) : ℚ :=
  (f x - f (flipBit i x))/2

def rationalEnergyObservation {J : Type*} (f : Cube J → ℚ) (p : J → Bool × Bool) : ℚ :=
  f (fun i => (p i).1) * f (fun i => (p i).2)

def rationalVertexEstimate {m : ℕ} (f : Cube I → ℚ) (z : EnergyTape I m) (i : I) : ℚ :=
  rationalSampleMean (rationalEnergyObservation (rationalQueryDerivative i f)) m z

def rationalPairEstimate {m : ℕ} (f : Cube I → ℚ) (z : EnergyTape I m) (i j : I) : ℚ :=
  rationalSampleMean (rationalEnergyObservation (rationalQueryDerivative i (rationalQueryDerivative j f))) m z

def rationalObservedEdge {m : ℕ} (f : Cube I → ℚ) (z w : EnergyTape I m) (η τ : ℚ)
    (v u : I) : Bool :=
  let lower := max 0 (rationalPairEstimate f w v u - η)
  decide (0 < lower ∧ τ*max (rationalVertexEstimate f z v+η) (rationalVertexEstimate f z u+η) ≤ lower)

def rationalClosedBag {m : ℕ} (f : Cube I → ℚ) (z w : EnergyTape I m) (η τ : ℚ) (v : I) : Finset I :=
  insert v <| (Finset.univ.erase v).filter (fun u => rationalObservedEdge f z w η τ v u = true)

omit [Fintype I] in
theorem rationalQueryDerivative_cast (i : I) (f : Cube I → ℚ) :
    realCast (rationalQueryDerivative i f) = queryDerivative i (realCast f) := by
  funext x
  simp [realCast,rationalQueryDerivative,queryDerivative]

private theorem rationalEnergyObservation_cast {J : Type*} (f : Cube J → ℚ) :
    realCast (rationalEnergyObservation f) = energyObservation (realCast f) := by
  funext p
  simp [rationalEnergyObservation,energyObservation,realCast]

omit [Fintype I] in
theorem rationalVertexEstimate_cast {m : ℕ} (f : Cube I → ℚ) (z : EnergyTape I m) (i : I) :
    (rationalVertexEstimate f z i:ℝ) = vertexEstimate (realCast f) z i := by
  rw [rationalVertexEstimate,rationalSampleMean_cast,rationalEnergyObservation_cast,rationalQueryDerivative_cast]
  rfl

omit [Fintype I] in
theorem rationalPairEstimate_cast {m : ℕ} (f : Cube I → ℚ) (z : EnergyTape I m) (i j : I) :
    (rationalPairEstimate f z i j:ℝ) = pairEstimate (realCast f) z i j := by
  rw [rationalPairEstimate,rationalSampleMean_cast,rationalEnergyObservation_cast,
    rationalQueryDerivative_cast,rationalQueryDerivative_cast]
  rfl

private theorem ratMax_cast (a b : ℚ) : ((max a b : ℚ):ℝ) = max (a:ℝ) (b:ℝ) := by
  rcases le_total a b with h | h
  · simp only [max_eq_right h,max_eq_right (show (a:ℝ) ≤ b by exact_mod_cast h)]
  · simp only [max_eq_left h,max_eq_left (show (b:ℝ) ≤ a by exact_mod_cast h)]

omit [Fintype I] in
theorem rationalObservedEdge_eq {m : ℕ} (f : Cube I → ℚ) (z w : EnergyTape I m) (η τ : ℚ) (v u : I) :
    rationalObservedEdge f z w η τ v u = true ↔
      observePair (graphUpper (realCast f) z η) (graphLower (realCast f) w η) τ v u := by
  simp only [rationalObservedEdge,decide_eq_true_eq,observePair,graphUpper,graphLower]
  have hp : ((max 0 (rationalPairEstimate f w v u - η) : ℚ):ℝ) =
      max 0 (pairEstimate (realCast f) w v u - (η:ℝ)) := by
    rw [ratMax_cast,Rat.cast_sub,rationalPairEstimate_cast,Rat.cast_zero]
  have hv : ((max (rationalVertexEstimate f z v+η) (rationalVertexEstimate f z u+η) : ℚ):ℝ) =
      max (vertexEstimate (realCast f) z v + (η:ℝ)) (vertexEstimate (realCast f) z u + (η:ℝ)) := by
    rw [ratMax_cast,Rat.cast_add,Rat.cast_add,rationalVertexEstimate_cast,rationalVertexEstimate_cast]
  have he : ((τ*max (rationalVertexEstimate f z v+η) (rationalVertexEstimate f z u+η) : ℚ):ℝ) =
      (τ:ℝ)*max (vertexEstimate (realCast f) z v + (η:ℝ)) (vertexEstimate (realCast f) z u + (η:ℝ)) := by
    rw [Rat.cast_mul,hv]
  rw [← hp,← he,← Rat.cast_zero (α := ℝ),Rat.cast_lt,Rat.cast_le]

theorem rationalClosedBag_eq {m : ℕ} (f : Cube I → ℚ) (z w : EnergyTape I m) (η τ : ℚ) :
    rationalClosedBag f z w η τ = observedClosedBag (realCast f) z w η τ := by
  funext v
  unfold rationalClosedBag observedClosedBag observedNeighbors
  congr 1
  ext u
  simp only [Finset.mem_filter,rationalObservedEdge_eq]

end LeanPapers.LowRankCuts
