import LeanPapers.LowRankCuts.EnergySampling
import LeanPapers.LowRankCuts.EnergyGraph
import LeanPapers.LowRankCuts.HeadEnergy
import LeanPapers.LowRankCuts.Median

/-! The sampled observed graph and its low-degree missed-mass certificate. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical
open LeanPapers.DirectSums.Risk (Law)

noncomputable section

abbrev EnergyTape (I : Type*) (m : ℕ) := Samples (I → Bool × Bool) m

variable {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}

def vertexEstimate (f : Cube I → ℝ) (z : EnergyTape I m) (i : I) : ℝ :=
  sampleMean (energyObservation (queryDerivative i f)) m z

def pairEstimate (f : Cube I → ℝ) (z : EnergyTape I m) (i j : I) : ℝ :=
  sampleMean (energyObservation (queryDerivative i (queryDerivative j f))) m z

def graphUpper (f : Cube I → ℝ) (z : EnergyTape I m) (η : ℝ) (i : I) : ℝ :=
  vertexEstimate f z i + η

def graphLower (f : Cube I → ℝ) (z : EnergyTape I m) (η : ℝ) (i j : I) : ℝ :=
  max 0 (pairEstimate f z i j - η)

omit [Fintype I] in
theorem observedPair_symm (f : Cube I → ℝ) (z w : EnergyTape I m) (η τ : ℝ) (i j : I) :
    observePair (graphUpper f z η) (graphLower f w η) τ i j ↔
      observePair (graphUpper f z η) (graphLower f w η) τ j i := by
  unfold observePair graphLower pairEstimate
  rw [queryDerivative_comm i j, max_comm (graphUpper f z η i) (graphUpper f z η j)]

private def vertexQueries (i : I) (p : I → Bool × Bool) : List (Cube I) :=
  let x : Cube I := fun k => (p k).1
  let y : Cube I := fun k => (p k).2
  [x, flipBit i x, y, flipBit i y]

private def pairQueries (i j : I) (p : I → Bool × Bool) : List (Cube I) :=
  let x : Cube I := fun k => (p k).1
  let y : Cube I := fun k => (p k).2
  [x, flipBit j x, flipBit i x, flipBit j (flipBit i x),
   y, flipBit j y, flipBit i y, flipBit j (flipBit i y)]

/-- All oracle queries needed by the paired energy tapes, counting repeats. -/
def energyQueryTape (z w : EnergyTape I m) : List (Cube I) :=
  (Finset.univ : Finset I).toList.flatMap (fun i => (sampleValues id m z).flatMap (vertexQueries i)) ++
  (Finset.univ : Finset (I × I)).toList.flatMap (fun i =>
    (sampleValues id m w).flatMap (pairQueries i.1 i.2))

private theorem length_flatMap_of_fixed {X Y : Type*} (xs : List X) (f : X → List Y) (n : ℕ)
    (h : ∀ x, (f x).length = n) : (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, h, ih]; ring

theorem energyQueryTape_length (z w : EnergyTape I m) :
    (energyQueryTape z w).length = m * (4 * Fintype.card I + 8 * Fintype.card I ^ 2) := by
  unfold energyQueryTape
  simp only [List.length_append]
  have hv (i : I) : ((sampleValues id m z).flatMap (vertexQueries i)).length = m * 4 := by
    rw [length_flatMap_of_fixed _ _ 4 (fun _ => rfl), sampleValues_length]
  have hp (i : I × I) : ((sampleValues id m w).flatMap (pairQueries i.1 i.2)).length = m * 8 := by
    rw [length_flatMap_of_fixed _ _ 8 (fun _ => rfl), sampleValues_length]
  rw [length_flatMap_of_fixed _ _ (m*4) hv, length_flatMap_of_fixed _ _ (m*8) hp]
  simp only [Finset.length_toList, Finset.card_univ, Fintype.card_prod]
  ring

/-- The estimates, hence the graph, depend on the oracle only through the tape. -/
theorem energyEstimates_congr_on (z w : EnergyTape I m) {f g : Cube I → ℝ}
    (h : ∀ x ∈ energyQueryTape z w, f x = g x) :
    vertexEstimate f z = vertexEstimate g z ∧ pairEstimate f w = pairEstimate g w := by
  constructor
  · funext i
    unfold vertexEstimate sampleMean
    congr 1
    apply sampleSum_congr_on
    intro p hp
    have hpoint (x) (hx : x ∈ vertexQueries i p) : f x = g x :=
      h x (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, by simp,
        List.mem_flatMap.mpr ⟨p, hp, hx⟩⟩))
    simp [energyObservation, queryDerivative, hpoint, vertexQueries]
  · funext i j
    unfold pairEstimate sampleMean
    congr 1
    apply sampleSum_congr_on
    intro p hp
    have hpoint (x) (hx : x ∈ pairQueries i j p) : f x = g x :=
      h x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(i,j), by simp,
        List.mem_flatMap.mpr ⟨p, hp, hx⟩⟩))
    simp [energyObservation, queryDerivative, hpoint, pairQueries]

private theorem expect_add_prod {A B : Type*} [Fintype A] [Fintype B]
    (p : Law A) (q : Law B) (f : A → ℝ) (g : B → ℝ) :
    (p.prod q).expect (fun z => f z.1 + g z.2) = p.expect f + q.expect g := by
  rw [Law.expect, Fintype.sum_prod_type]
  simp only [Law.prod, mul_add, Finset.sum_add_distrib]
  congr 1
  · simp_rw [mul_right_comm (p.mass _) (q.mass _) (f _), ← Finset.mul_sum,
      q.sum_mass, mul_one, Law.expect]
  · rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.sum_mul, p.sum_mass, one_mul, Law.expect]

/-- Use one shared tape per correlation parameter. All vertex and pair
estimates are accurate together except on the stated finite-measure event. -/
theorem joint_energy_confidence {α : ℝ} (ha : 0 ≤ α) (ha₁ : α ≤ 1)
    {f : Cube I → ℝ} (hf : IsBounded f) (hm : 0 < m) {η : ℝ} (hη : 0 < η) :
    let p := sampleLaw (cubeNoiseLaw α (by linarith) ha₁) m
    let q := sampleLaw (cubeNoiseLaw (α^2) (by nlinarith [sq_nonneg α] : -1 ≤ α^2)
      (by nlinarith [mul_nonneg ha (sub_nonneg.mpr ha₁)] : α^2 ≤ 1)) m
    (p.prod q).expect (indicator (fun z =>
      (∃ i, η < |vertexEstimate f z.1 i - vertexEnergy α f i|) ∨
      (∃ i : I × I, η < |pairEstimate f z.2 i.1 i.2 - pairEnergy (α^2) f i.1 i.2|))) ≤
        ((Fintype.card I : ℝ) + (Fintype.card I : ℝ)^2) / ((m : ℝ) * η^2) := by
  dsimp only
  refine (Law.expect_mono _ (indicator_or_le _ _)).trans ?_
  have he := expect_add_prod
    (sampleLaw (cubeNoiseLaw α (by linarith) ha₁) m)
    (sampleLaw (cubeNoiseLaw (α^2) (by nlinarith [sq_nonneg α] : -1 ≤ α^2)
      (by nlinarith [mul_nonneg ha (sub_nonneg.mpr ha₁)] : α^2 ≤ 1)) m)
    (indicator (fun z => ∃ i, η < |vertexEstimate f z i - vertexEnergy α f i|))
    (indicator (fun z => ∃ i : I × I,
      η < |pairEstimate f z i.1 i.2 - pairEnergy (α^2) f i.1 i.2|))
  refine he.le.trans ?_
  rw [add_div]
  exact add_le_add (vertices_joint_energy_confidence _ _ hf hm hη)
    (pairs_joint_energy_confidence _ _ hf hm hη)

/-- On the joint accuracy event, the observed graph has bounded degree and
the mean mass of all missed low-degree tail modes has the given bound.
Native pairs are counted with directed incidence bounds on both projections. -/
theorem sampledGraph_certificate {H T : Type*} [Fintype H] [Fintype T]
    [DecidableEq H] [DecidableEq T] {α τ η : ℝ}
    (ha : 0 ≤ α) (ha₁ : α < 1) (ht : 0 < τ) (ht₁ : τ ≤ 1) (hη : 0 ≤ η)
    {f : Cube (H ⊕ T) → ℝ} (hf : IsBounded f)
    (z w : EnergyTape (H ⊕ T) m)
    (hv : ∀ i, |vertexEstimate f z i - vertexEnergy α f i| ≤ η)
    (hp : ∀ i j, |pairEstimate f w i j - pairEnergy (α^2) f i j| ≤ η)
    (native : Finset (T × T)) (d D : ℕ)
    (hl : ∀ v, (native.filter (fun p => p.1 = v)).card ≤ d)
    (hr : ∀ v, (native.filter (fun p => p.2 = v)).card ≤ d) :
    let upper := graphUpper f z η
    let lower := graphLower f w η
    let missed := native.filter (fun p => ¬observePair upper lower τ (.inr p.1) (.inr p.2))
    (∀ i, ((observedNeighbors upper lower τ i).card : ℝ) ≤ (1-α)⁻¹ / τ) ∧
    (α^2)^D * average (fiberMissedEnergy f missed D) ≤
      2 * τ * d * (1-α)⁻¹ + 4 * η * native.card := by
  let E := vertexEnergy α f
  let P := pairEnergy (α^2) f
  let upper := graphUpper f z η
  let lower := graphLower f w η
  let missed := native.filter (fun p => ¬observePair upper lower τ (.inr p.1) (.inr p.2))
  have hE₀ (i) : 0 ≤ E i := by
    unfold E vertexEnergy
    exact Finset.sum_nonneg (fun _ _ => by split <;> positivity)
  have hP₀ (i j) : 0 ≤ P i j := by
    unfold P pairEnergy
    exact Finset.sum_nonneg (fun _ _ => by split <;> positivity)
  have hE (i) : E i ≤ upper i ∧ upper i ≤ E i + 2*η := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp (hv i)
    change E i ≤ vertexEstimate f z i + η ∧ vertexEstimate f z i + η ≤ E i + 2*η
    exact ⟨by linarith, by linarith⟩
  have hP (i j) : lower i j ≤ P i j ∧ P i j ≤ lower i j + 2*η := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp (hp i j)
    change max 0 (pairEstimate f w i j - η) ≤ P i j ∧
      P i j ≤ max 0 (pairEstimate f w i j - η) + 2*η
    refine ⟨max_le (hP₀ i j) (by linarith), ?_⟩
    linarith [le_max_right (0 : ℝ) (pairEstimate f w i j - η)]
  refine ⟨observedNeighbors_degree_le ht (inv_nonneg.mpr (by linarith : 0 ≤ 1-α)) hE₀ hP₀
    (fun i => (hE i).1) (fun i j => (hP i j).1) ?_, ?_⟩
  · intro i
    have he (j : H ⊕ T) : P i j = P j i := by simp [P, pairEnergy, and_comm]
    simp_rw [he]
    exact pairEnergy_sum_le ha ha₁ f i
  have hα₂ : α^2 ≤ 1 := by nlinarith [mul_nonneg ha (sub_nonneg.mpr ha₁.le)]
  have hEl : ∑ v : T, E (.inr v) ≤ (1-α)⁻¹ := by
    have h := vertexEnergy_sum_le ha ha₁ hf
    rw [Fintype.sum_sum_type] at h
    have hhead : 0 ≤ ∑ v : H, E (.inl v) := Finset.sum_nonneg (fun _ _ => hE₀ _)
    exact le_trans (le_add_of_nonneg_left hhead) h
  have hs : missed ⊆ native := Finset.filter_subset _ _
  have hb := missedPairs_mass_bound missed (E := fun v => E (Sum.inr v))
    (P := fun v u => P (Sum.inr v) (Sum.inr u))
    ht.le ht₁ hη (fun _ => hE₀ _) (fun _ => (hE _).1) (fun _ => (hE _).2)
    (fun _ _ => (hP _ _).2) (fun _ p => (Finset.mem_filter.mp p).2)
    (fun v => (Finset.card_le_card (Finset.filter_subset_filter _ hs)).trans (hl v))
    (fun v => (Finset.card_le_card (Finset.filter_subset_filter _ hs)).trans (hr v))
  refine (average_fiberMissedEnergy_le f missed D (sq_nonneg α) hα₂).trans (hb.trans ?_)
  exact add_le_add (mul_le_mul_of_nonneg_left hEl (by positivity))
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hs) (by positivity))

/-- The probability that the sampled graph fails either certificate in Lemma B.9. -/
theorem sampledGraph_failure_le {H T : Type*} [Fintype H] [Fintype T]
    [DecidableEq H] [DecidableEq T] {α τ η : ℝ}
    (ha : 0 ≤ α) (ha₁ : α < 1) (ht : 0 < τ) (ht₁ : τ ≤ 1) (hη : 0 < η)
    {f : Cube (H ⊕ T) → ℝ} (hf : IsBounded f) (hm : 0 < m)
    (native : Finset (T × T)) (d D : ℕ)
    (hl : ∀ v, (native.filter (fun p => p.1 = v)).card ≤ d)
    (hr : ∀ v, (native.filter (fun p => p.2 = v)).card ≤ d) :
    let p := sampleLaw (cubeNoiseLaw α (by linarith) ha₁.le) m
    let q := sampleLaw (cubeNoiseLaw (α^2) (by nlinarith [sq_nonneg α] : -1 ≤ α^2)
      (by nlinarith [mul_nonneg ha (sub_nonneg.mpr ha₁.le)] : α^2 ≤ 1)) m
    (p.prod q).expect (indicator (fun z =>
      let upper := graphUpper f z.1 η
      let lower := graphLower f z.2 η
      let missed := native.filter (fun e => ¬observePair upper lower τ (.inr e.1) (.inr e.2))
      ¬((∀ i, ((observedNeighbors upper lower τ i).card : ℝ) ≤ (1-α)⁻¹ / τ) ∧
        (α^2)^D * average (fiberMissedEnergy f missed D) ≤
          2 * τ * d * (1-α)⁻¹ + 4 * η * native.card))) ≤
      ((Fintype.card (H ⊕ T) : ℝ) + (Fintype.card (H ⊕ T) : ℝ)^2) / ((m : ℝ) * η^2) := by
  dsimp only
  refine (Law.expect_mono _ ?_).trans (joint_energy_confidence ha ha₁.le hf hm hη)
  intro z
  by_cases hb : (∃ i, η < |vertexEstimate f z.1 i - vertexEnergy α f i|) ∨
      (∃ i : (H ⊕ T) × (H ⊕ T),
        η < |pairEstimate f z.2 i.1 i.2 - pairEnergy (α^2) f i.1 i.2|)
  · simp only [indicator, if_pos hb]
    split <;> norm_num
  · have hv (i) : |vertexEstimate f z.1 i - vertexEnergy α f i| ≤ η :=
      le_of_not_gt (fun h => hb (Or.inl ⟨i, h⟩))
    have hp (i j) : |pairEstimate f z.2 i j - pairEnergy (α^2) f i j| ≤ η :=
      le_of_not_gt (fun h => hb (Or.inr ⟨(i,j), h⟩))
    have hc := sampledGraph_certificate ha ha₁ ht ht₁ hη.le hf z.1 z.2 hv hp native d D hl hr
    simp only [indicator, if_neg hb, if_neg (not_not_intro hc), le_refl]

end
end LeanPapers.LowRankCuts
