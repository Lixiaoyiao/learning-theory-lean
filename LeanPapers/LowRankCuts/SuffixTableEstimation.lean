import LeanPapers.LowRankCuts.TerminalEstimation

/-! Sample estimation at a fixed suffix and the size of literal suffix enumeration. -/

namespace LeanPapers.LowRankCuts

noncomputable section

variable {X Y : Type*}

def fixedSuffixQueries (y : Y) (m : ℕ) (z : Samples X m) : List (X × Y) :=
  sampleValues (fun x => (x,y)) m z

theorem fixedSuffixQueries_length (y : Y) (m : ℕ) (z : Samples X m) :
    (fixedSuffixQueries y m z).length = m := sampleValues_length _ _ _

section

variable [Fintype X] [Nonempty X]

/-- At a single fixed suffix, one query per sample suffices. The bound is
uniform in the suffix and does not depend on the number of possible suffixes. -/
theorem fixedSuffix_sampleMean_failure_le (g : X × Y → ℝ) (hg : IsBounded g)
    (φ : X → ℝ) (hφ : l2Sq φ = 1) (y : Y) {m : ℕ} (hm : 0 < m)
    {η : ℝ} (hη : 0 < η) :
    eventMass (fun z : Samples X m =>
      η < |sampleMean (fun x => g (x,y) * φ x) m z - projectedCoordinate g φ y|) ≤
      1 / ((m : ℝ) * η^2) := by
  let f (x : X) := g (x,y) * φ x
  change eventMass (fun z : Samples X m => η < |sampleMean f m z - average f|) ≤ _
  have h := eventMass_abs_exceeds (fun z => sampleMean f m z - average f) hη
  rw [sampleMean_squared_error f hm,div_div] at h
  apply h.trans
  have hf : l2Sq f ≤ 1 := unit_feature_sample_secondMoment (fun x => hg (x,y)) hφ
  exact div_le_div_of_nonneg_right ((sub_le_self _ (sq_nonneg _)).trans hf) (by positivity)

theorem fixedSuffix_sampleMean_failure_quarter (g : X × Y → ℝ) (hg : IsBounded g)
    (φ : X → ℝ) (hφ : l2Sq φ = 1) (y : Y) {m : ℕ} (hm : 0 < m) {η : ℝ}
    (hη : 0 < η) (hsize : 4 / η^2 ≤ (m : ℝ)) :
    eventMass (fun z : Samples X m =>
      η < |sampleMean (fun x => g (x,y) * φ x) m z - projectedCoordinate g φ y|) ≤ 1/4 := by
  apply (fixedSuffix_sampleMean_failure_le g hg φ hφ y hm hη).trans
  have hmη := (div_le_iff₀ (show 0 < η^2 by positivity)).mp hsize
  apply (div_le_iff₀ (by positivity : 0 < (m : ℝ)*η^2)).mpr
  linarith

end

/-- The literal table algorithm estimates each suffix separately. Its
query list keeps repetitions so the count reflects this execution. -/
def suffixTableQueries [Fintype Y] (m : ℕ) (z : Y → Samples X m) : List (X × Y) :=
  (Finset.univ : Finset Y).toList.flatMap (fun y => fixedSuffixQueries y m (z y))

theorem suffixTableQueries_length [Fintype Y] (m : ℕ) (z : Y → Samples X m) :
    (suffixTableQueries m z).length = (Fintype.card Y) * m := by
  have h (l : List Y) : (l.flatMap (fun y => fixedSuffixQueries y m (z y))).length = l.length * m := by
    induction l with
    | nil => simp
    | cons y l ih => simp [ih,fixedSuffixQueries_length,Nat.succ_mul,Nat.add_comm]
  unfold suffixTableQueries
  simpa using h (Finset.univ : Finset Y).toList

theorem booleanSuffixTableQueries_length (k m : ℕ) (z : Cube (Fin k) → Samples X m) :
    (suffixTableQueries m z).length = 2^k*m := by
  rw [suffixTableQueries_length]
  simp [Cube]

end
end LeanPapers.LowRankCuts
