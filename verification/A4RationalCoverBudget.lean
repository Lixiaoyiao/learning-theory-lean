import A4FreshRationalNullCovers

/-! Boolean length tests for countable lists of named rational intervals. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open Set MeasureTheory
open scoped bSet Flypitch Classical ENNReal

noncomputable section

private abbrev Sample (I : Type) := I → ℕ → Bool

/-- The total length of a finite rational interval list, counting reversed
or empty intervals at zero. -/
def rationalIntervalPrefixCost {m : ℕ} (p : Fin m → ℚ × ℚ) : ℝ≥0∞ :=
  ∑ n, ENNReal.ofReal ((p n).2 - ((p n).1 : ℝ))

/-- The Boolean test for the geometric length budget: every finite prefix
agrees with some checked endpoint list meeting its level's budget. -/
def namedRationalIntervalCoverBudgetValue {I : Type} (a b : ℕ → ℕ → RandomRationalName I) :
    RandomRealProbabilityAlgebra I :=
  ⨅ k : ℕ, ⨅ m : ℕ, ⨆ p : {p : Fin m → ℚ × ℚ // rationalIntervalPrefixCost p ≤ (1/2 : ℝ≥0∞)^k},
    ⨅ n : Fin m, (a k n =ᴮ rationalNameTag (p.val n).1) ⊓ (b k n =ᴮ rationalNameTag (p.val n).2)

/-- A rational value name is a checked rational on precisely its decoding fiber. -/
theorem rationalValueName_eq_tag {I : Type} (a : Sample I → ℚ)
    (ha : Measurable fun ω => (a ω : ℝ)) (q : ℚ) :
    (measurableRationalValueName a ha =ᴮ rationalNameTag q) = rationalValueBit a ha q := by
  let v := (measurableRationalValueName a ha =ᴮ rationalNameTag q)
  change v = rationalValueBit a ha q
  apply le_antisymm _ (rationalValueBit_forces_tag a ha q)
  change v ≤ rationalValueBit a ha q
  rw [← top_inf_eq v,← iSup_rationalValueBit a ha,iSup_inf_eq]
  apply iSup_le
  intro r
  by_cases h : r = q
  · subst r
    exact inf_le_left
  · have hEq : rationalValueBit a ha r ⊓ v ≤ (rationalNameTag r =ᴮ rationalNameTag q) :=
      bSet.bv_trans (bSet.bv_symm (inf_le_left.trans (rationalValueBit_forces_tag a ha r))) inf_le_right
    rw [rationalNameTag_neq h] at hEq
    exact hEq.trans bot_le

private theorem rationalIntervalCoverBudget_iff_prefix (a b : ℕ → ℕ → ℚ) :
    rationalIntervalCoverBudget a b ↔ ∀ k m : ℕ,
      rationalIntervalPrefixCost (fun n : Fin m => (a k n,b k n)) ≤ (1/2 : ℝ≥0∞)^k := by
  unfold rationalIntervalCoverBudget rationalIntervalPrefixCost
  simp_rw [ENNReal.tsum_eq_iSup_nat,iSup_le_iff,Finset.sum_fin_eq_sum_range]
  have hSum (k m : ℕ) :
      (∑ x ∈ Finset.range m, if x < m then ENNReal.ofReal ((b k x : ℝ) - (a k x : ℝ)) else 0) =
        ∑ x ∈ Finset.range m, ENNReal.ofReal ((b k x : ℝ) - (a k x : ℝ)) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [if_pos (Finset.mem_range.mp hx)]
  have h' (k m : ℕ) :
      (∑ x ∈ Finset.range m, if _ : x < m then ENNReal.ofReal ((b k x : ℝ) - (a k x : ℝ)) else 0) =
        ∑ x ∈ Finset.range m, ENNReal.ofReal ((b k x : ℝ) - (a k x : ℝ)) := by
    simpa only [dite_eq_ite] using hSum k m
  simp only [h']

private def matchingPrefix {X : Type*} (a b : X → ℕ → ℕ → ℚ) (k : ℕ) {m : ℕ}
    (p : Fin m → ℚ × ℚ) : Set X :=
  ⋂ n : Fin m, {ω | a ω k n = (p n).1} ∩ {ω | b ω k n = (p n).2}

private theorem extBudget_eq {X : Type*} (a b : X → ℕ → ℕ → ℚ) :
    {ω | rationalIntervalCoverBudget (a ω) (b ω)} =
      ⋂ k : ℕ, ⋂ m : ℕ, ⋃ p : {p : Fin m → ℚ × ℚ // rationalIntervalPrefixCost p ≤ (1/2 : ℝ≥0∞)^k},
        matchingPrefix a b k p.val := by
  ext ω
  simp only [mem_setOf_eq,mem_iInter,mem_iUnion,rationalIntervalCoverBudget_iff_prefix]
  constructor
  · intro h k m
    exact ⟨⟨fun n => (a ω k n,b ω k n),h k m⟩,mem_iInter.mpr (fun _ => ⟨rfl,rfl⟩)⟩
  · intro h k m
    obtain ⟨p,hp⟩ := h k m
    have he : (fun n : Fin m => (a ω k n,b ω k n)) = p.val := by
      funext n
      exact Prod.ext (mem_iInter.mp hp n).1 (mem_iInter.mp hp n).2
    rw [he]
    exact p.property

/-- The finite-prefix length code evaluates to the actual geometric-budget
event of a countable list of measurable rational endpoints. -/
theorem namedRationalIntervalCoverBudgetValue_measurable {I : Type}
    (a b : Sample I → ℕ → ℕ → ℚ)
    (ha : ∀ k n, Measurable fun ω => (a ω k n : ℝ))
    (hb : ∀ k n, Measurable fun ω => (b ω k n : ℝ)) :
    ∃ h : MeasurableSet {ω | rationalIntervalCoverBudget (a ω) (b ω)},
      namedRationalIntervalCoverBudgetValue
        (fun k n => measurableRationalValueName (fun ω => a ω k n) (ha k n))
        (fun k n => measurableRationalValueName (fun ω => b ω k n) (hb k n)) = ofSet _ h := by
  let M (k m : ℕ) (p : Fin m → ℚ × ℚ) := matchingPrefix a b k p
  have hM (k m : ℕ) (p : Fin m → ℚ × ℚ) : MeasurableSet (M k m p) :=
    MeasurableSet.iInter (fun n => (measurableSet_ratFiber (ha k n) _).inter (measurableSet_ratFiber (hb k n) _))
  let U (k m : ℕ) := ⋃ p : {p : Fin m → ℚ × ℚ // rationalIntervalPrefixCost p ≤ (1/2 : ℝ≥0∞)^k}, M k m p.val
  have hU (k m : ℕ) : MeasurableSet (U k m) := MeasurableSet.iUnion fun p => hM k m p.val
  have h : MeasurableSet {ω | rationalIntervalCoverBudget (a ω) (b ω)} := by
    rw [extBudget_eq]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter (hU k)
  refine ⟨h,?_⟩
  unfold namedRationalIntervalCoverBudgetValue
  simp_rw [rationalValueName_eq_tag]
  have hMatch (k m : ℕ) (p : Fin m → ℚ × ℚ) :
      (⨅ n : Fin m, rationalValueBit (fun ω => a ω k n) (ha k n) (p n).1 ⊓
        rationalValueBit (fun ω => b ω k n) (hb k n) (p n).2) = ofSet (M k m p) (hM k m p) := by
    unfold rationalValueBit
    simp_rw [← ofSet_inter]
    exact (ofSet_iInter _ _).symm
  simp_rw [hMatch]
  have hUnion (k m : ℕ) :
      (⨆ p : {p : Fin m → ℚ × ℚ // rationalIntervalPrefixCost p ≤ (1/2 : ℝ≥0∞)^k},
        (ofSet (M k m p.val) (hM k m p.val) : RandomRealProbabilityAlgebra I)) = ofSet (U k m) (hU k m) :=
    (ofSet_iUnion _ _).symm
  simp_rw [hUnion]
  have hInter (k : ℕ) : (⨅ m, (ofSet (U k m) (hU k m) : RandomRealProbabilityAlgebra I)) =
      ofSet (⋂ m, U k m) (MeasurableSet.iInter (hU k)) := (ofSet_iInter _ _).symm
  simp_rw [hInter]
  rw [← ofSet_iInter]
  exact ofSet_congr (extBudget_eq a b).symm _ _

#print axioms namedRationalIntervalCoverBudgetValue_measurable

end
