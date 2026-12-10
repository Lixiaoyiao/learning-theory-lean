import LeanPapers.DirectSums.Risk.RandomRealProbabilityAlgebra

/-! Binary codes for countable cylinder covers of arbitrarily small measure. -/

namespace LeanPapers.DirectSums.Risk

open Set Filter MeasureTheory
open scoped BigOperators Classical ENNReal Topology

noncomputable section

/-- The streams extending a finite word. -/
def binaryWordCylinder (p : List Bool) : Set (ℕ → Bool) :=
  {x | ∀ i : Fin p.length, x i.val = p.get i}

theorem measurableSet_binaryWordCylinder (p : List Bool) : MeasurableSet (binaryWordCylinder p) := by
  unfold binaryWordCylinder
  rw [setOf_forall]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_singleton _).preimage (measurable_pi_apply i.val)

/-- The measure of a prefix cylinder is the dyadic weight of its word length. -/
theorem fairBinaryRealMeasure_wordCylinder (p : List Bool) :
    fairBinaryRealMeasure (binaryWordCylinder p) = (1/2:ℝ≥0∞)^p.length := by
  let t (i : ℕ) : Set Bool := if hi : i < p.length then {p.get ⟨i,hi⟩} else univ
  have ht0 (i : ℕ) (hi : i < p.length) : t i = {p.get ⟨i,hi⟩} := dif_pos hi
  have ht : binaryWordCylinder p = (Finset.range p.length : Set ℕ).pi t := by
    ext x
    constructor
    · intro hx i hi
      have hi' := Finset.mem_range.mp hi
      exact (show x i ∈ t i by rw [ht0 i hi']; exact hx ⟨i,hi'⟩)
    · intro hx i
      simpa only [ht0 i.val i.isLt,mem_singleton_iff] using
        hx i.val (Finset.mem_range.mpr i.isLt)
  let m : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure
  change Measure.infinitePi (fun _ : ℕ => m) (binaryWordCylinder p) = _
  rw [ht,Measure.infinitePi_pi _ (fun i hi => by
    rw [ht0 i (Finset.mem_range.mp hi)]
    exact measurableSet_singleton _)]
  calc
    _ = ∏ i ∈ Finset.range p.length, (1/2:ℝ≥0∞) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [ht0 i (Finset.mem_range.mp hi)]
      change (PMF.uniformOfFintype Bool).toMeasure {p.get ⟨i, Finset.mem_range.mp hi⟩} = _
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),PMF.uniformOfFintype_apply]
      norm_num
    _ = _ := by simp only [Finset.prod_const,Finset.card_range]

/-- The index of the activation bit of a word at a cover level. -/
def binaryCoverBitIndex (k : ℕ) (p : List Bool) : ℕ := Encodable.encode (k,p)

theorem binaryCoverBitIndex_injective :
    Function.Injective (fun z : ℕ × List Bool => binaryCoverBitIndex z.1 z.2) :=
  Encodable.encode_injective

/-- The activation bits describe the words included at each level. -/
def binaryCoverActive (c : ℕ → Bool) (k : ℕ) (p : List Bool) : Prop :=
  c (binaryCoverBitIndex k p) = true

/-- Every choice of words at each level is representable by activation bits. -/
theorem exists_binaryCover_code (A : ℕ → Set (List Bool)) :
    ∃ c : ℕ → Bool, ∀ k p, binaryCoverActive c k p ↔ p ∈ A k := by
  let c (n : ℕ) : Bool := decide (∃ k p, binaryCoverBitIndex k p = n ∧ p ∈ A k)
  refine ⟨c,fun k p => ?_⟩
  simp only [binaryCoverActive,c,decide_eq_true_eq]
  constructor
  · rintro ⟨k',p',he,h⟩
    have he' : (k',p') = (k,p) := binaryCoverBitIndex_injective he
    rcases Prod.mk.inj he' with ⟨rfl,rfl⟩
    exact h
  · exact fun hp => ⟨k,p,rfl,hp⟩

/-- A finite family of cylinders costs the sum of its dyadic word weights. -/
def binaryCoverCost (F : Finset (List Bool)) : ℝ≥0∞ :=
  ∑ p ∈ F, (1/2:ℝ≥0∞)^p.length

/-- The countable Boolean validity tests exclude every finite subfamily
whose dyadic cost exceeds its level budget. -/
def BinaryCoverValid (c : ℕ → Bool) : Prop :=
  ∀ k (F : Finset (List Bool)), (1/2:ℝ≥0∞)^k < binaryCoverCost F →
    ¬ (∀ p ∈ F, binaryCoverActive c k p)

/-- The union of activated cylinders at one level. -/
def binaryCoverLevel (c : ℕ → Bool) (k : ℕ) : Set (ℕ → Bool) :=
  {x | ∃ p : List Bool, binaryCoverActive c k p ∧ x ∈ binaryWordCylinder p}

/-- The streams covered at every level of the code. -/
def binaryCoveredSet (c : ℕ → Bool) : Set (ℕ → Bool) :=
  ⋂ k, binaryCoverLevel c k

theorem measurableSet_binaryCoverActive (k : ℕ) (p : List Bool) :
    MeasurableSet {c | binaryCoverActive c k p} :=
  (measurableSet_singleton true).preimage (measurable_pi_apply (binaryCoverBitIndex k p))

theorem measurableSet_binaryCoverValid : MeasurableSet {c | BinaryCoverValid c} := by
  unfold BinaryCoverValid
  rw [setOf_forall]
  apply MeasurableSet.iInter
  intro k
  rw [setOf_forall]
  apply MeasurableSet.iInter
  intro F
  by_cases h : (1/2:ℝ≥0∞)^k < binaryCoverCost F
  · have he : {c | ∀ p ∈ F, binaryCoverActive c k p} =
        ⋂ p : F, {c | binaryCoverActive c k p.val} := by ext c; simp [Subtype.forall]
    simp only [h,true_implies]
    have hM : MeasurableSet {c | ∀ p ∈ F, binaryCoverActive c k p} := by
      rw [he]
      exact MeasurableSet.iInter (fun p : F => measurableSet_binaryCoverActive k p.val)
    exact hM.compl
  · simp only [h,false_implies,setOf_true,MeasurableSet.univ]

theorem measurableSet_binaryCoverLevel_joint (k : ℕ) :
    MeasurableSet {z : (ℕ → Bool) × (ℕ → Bool) | z.2 ∈ binaryCoverLevel z.1 k} := by
  have he : {z : (ℕ → Bool) × (ℕ → Bool) | z.2 ∈ binaryCoverLevel z.1 k} =
      ⋃ p, Prod.fst ⁻¹' {c | binaryCoverActive c k p} ∩ Prod.snd ⁻¹' binaryWordCylinder p := by
    ext z
    simp [binaryCoverLevel]
  rw [he]
  exact MeasurableSet.iUnion (fun p =>
    ((measurableSet_binaryCoverActive k p).preimage measurable_fst).inter
      ((measurableSet_binaryWordCylinder p).preimage measurable_snd))

theorem measurableSet_binaryCoveredSet_joint :
    MeasurableSet {z : (ℕ → Bool) × (ℕ → Bool) | z.2 ∈ binaryCoveredSet z.1} := by
  simp only [binaryCoveredSet,mem_iInter,setOf_forall]
  exact MeasurableSet.iInter measurableSet_binaryCoverLevel_joint

theorem measure_binaryCoverLevel_le_of_valid {c : ℕ → Bool} (hc : BinaryCoverValid c) (k : ℕ) :
    fairBinaryRealMeasure (binaryCoverLevel c k) ≤ (1/2:ℝ≥0∞)^k := by
  let U (p : List Bool) := if binaryCoverActive c k p then binaryWordCylinder p else ∅
  have hU : binaryCoverLevel c k = ⋃ p, U p := by ext x; simp [U,binaryCoverLevel]
  have hμ (p : List Bool) :
      fairBinaryRealMeasure (U p) = if binaryCoverActive c k p then (1/2:ℝ≥0∞)^p.length else 0 := by
    by_cases hp : binaryCoverActive c k p
    · simp only [U,hp,if_true,fairBinaryRealMeasure_wordCylinder]
    · simp only [U,hp,if_false,measure_empty]
  rw [hU]
  refine (measure_iUnion_le U).trans ?_
  simp_rw [hμ]
  apply ENNReal.summable.tsum_le_of_sum_le
  intro F
  rw [← Finset.sum_filter]
  change binaryCoverCost (F.filter (binaryCoverActive c k)) ≤ (1/2:ℝ≥0∞)^k
  exact le_of_not_gt fun hg => hc k _ hg (fun p hp => (Finset.mem_filter.mp hp).2)

theorem measure_binaryCoveredSet_eq_zero_of_valid {c : ℕ → Bool} (hc : BinaryCoverValid c) :
    fairBinaryRealMeasure (binaryCoveredSet c) = 0 := by
  have hBound (k : ℕ) : fairBinaryRealMeasure (binaryCoveredSet c) ≤ (1/2:ℝ≥0∞)^k :=
    (measure_mono (iInter_subset (binaryCoverLevel c) k)).trans (measure_binaryCoverLevel_le_of_valid hc k)
  exact le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (1/2:ℝ≥0∞) < 1))
      (Eventually.of_forall hBound)) (zero_le _)

/-- The guarded relation records coverage by a valid cylinder code. -/
def binaryNullCoverRelation : Set ((ℕ → Bool) × (ℕ → Bool)) :=
  {z | BinaryCoverValid z.1 ∧ z.2 ∈ binaryCoveredSet z.1}

theorem measurableSet_binaryNullCoverRelation : MeasurableSet binaryNullCoverRelation :=
  (measurableSet_binaryCoverValid.preimage measurable_fst).inter measurableSet_binaryCoveredSet_joint

theorem measure_binaryNullCoverRelation_section (c : ℕ → Bool) :
    fairBinaryRealMeasure (Prod.mk c ⁻¹' binaryNullCoverRelation) = 0 := by
  by_cases hc : BinaryCoverValid c
  · have h : Prod.mk c ⁻¹' binaryNullCoverRelation = binaryCoveredSet c := by
      ext x; simp [binaryNullCoverRelation,hc]
    rw [h,measure_binaryCoveredSet_eq_zero_of_valid hc]
  · have h : Prod.mk c ⁻¹' binaryNullCoverRelation = ∅ := by ext x; simp [binaryNullCoverRelation,hc]
    rw [h,measure_empty]

end
end LeanPapers.DirectSums.Risk
