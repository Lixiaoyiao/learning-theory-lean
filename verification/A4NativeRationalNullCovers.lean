import A4RationalNullCovers

/-! Budgeted, rational open-interval lists characterize Lebesgue outer-null
sets, including sets not assumed to be Borel. -/

open LeanPapers.DirectSums.Risk
open MeasureTheory Set
open scoped Classical ENNReal NNReal Cardinal

noncomputable section

private theorem exists_rational_interval_of_length (t : Set ℝ) (δ : ℝ≥0) (hδ : 0 < δ)
    (ht : StieltjesFunction.id.length t ≠ ∞) :
    ∃ a b : ℚ, t ⊆ Ioo (a : ℝ) (b : ℝ) ∧
      ENNReal.ofReal ((b : ℝ) - (a : ℝ)) ≤ StieltjesFunction.id.length t + (δ : ℝ≥0∞) := by
  let r := (StieltjesFunction.id.length t).toReal + (δ : ℝ)
  have hδ' : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  have hr : 0 < r := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hδ'
  have hCast : ENNReal.ofReal r = StieltjesFunction.id.length t + (δ : ℝ≥0∞) := by
    unfold r
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hδ'.le,ENNReal.ofReal_toReal ht,ENNReal.ofReal_coe_nnreal]
  have hL : StieltjesFunction.id.length t < ENNReal.ofReal r := by
    rw [hCast]
    exact ENNReal.lt_add_right ht (by exact_mod_cast hδ.ne')
  rw [StieltjesFunction.length_eq] at hL
  simp only [iInf_lt_iff,StieltjesFunction.id_apply] at hL
  obtain ⟨c,d,hSub,hSize⟩ := hL
  have hBot : (botSet : Set ℝ) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have h := hx (x-1)
    linarith
  simp only [hBot,diff_empty] at hSub
  have hGap : d - c < r := (ENNReal.ofReal_lt_ofReal_iff hr).mp hSize
  let e := (r - (d - c)) / 3
  have he : 0 < e := by unfold e; linarith
  obtain ⟨a,ha₀,ha₁⟩ := exists_rat_btwn (show c - e < c by linarith)
  obtain ⟨b,hb₀,hb₁⟩ := exists_rat_btwn (show d < d + e by linarith)
  refine ⟨a,b,fun x hx => ⟨ha₁.trans (hSub hx).1,(hSub hx).2.trans_lt hb₀⟩,?_⟩
  rw [← hCast]
  apply ENNReal.ofReal_le_ofReal
  unfold e at ha₀ hb₁
  linarith

private theorem volume_null_exists_rational_interval_list {N : Set ℝ} (hN : volume N = 0)
    {ε : ℝ≥0∞} (hε : 0 < ε) (hfin : ε ≠ ∞) :
    ∃ a b : ℕ → ℚ, N ⊆ (⋃ n, Ioo (a n : ℝ) (b n : ℝ)) ∧
      (∑' n, ENNReal.ofReal ((b n : ℝ) - (a n : ℝ))) ≤ ε := by
  have hz : StieltjesFunction.id.outer N = 0 := by
    rw [Real.volume_val,StieltjesFunction.measure] at hN
    exact hN
  have hhalf : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have hlt : StieltjesFunction.id.outer N < ε / 2 := hz.symm ▸ hhalf
  rw [StieltjesFunction.outer,OuterMeasure.ofFunction_apply] at hlt
  simp only [iInf_lt_iff] at hlt
  obtain ⟨t,hSub,hMass⟩ := hlt
  obtain ⟨δ,hδ,hSum⟩ := ENNReal.exists_pos_sum_of_countable hhalf.ne' ℕ
  have ht (n : ℕ) : StieltjesFunction.id.length (t n) ≠ ∞ :=
    ((ENNReal.le_tsum (f := fun i => StieltjesFunction.id.length (t i)) n).trans_lt
      (hMass.trans (ENNReal.div_lt_top hfin (by norm_num)))).ne
  choose a b hEnd hCost using (fun n => exists_rational_interval_of_length (t n) (δ n) (hδ n) (ht n))
  refine ⟨a,b,hSub.trans (iUnion_mono hEnd),?_⟩
  calc
    _ ≤ ∑' n, (StieltjesFunction.id.length (t n) + (δ n : ℝ≥0∞)) := ENNReal.tsum_le_tsum hCost
    _ = (∑' n, StieltjesFunction.id.length (t n)) + (∑' n, (δ n : ℝ≥0∞)) := ENNReal.tsum_add
    _ ≤ ε / 2 + ε / 2 := add_le_add hMass.le hSum.le
    _ = ε := ENNReal.add_halves ε

/-- A subset of the real line has Lebesgue outer measure zero exactly when
it has a rational interval cover at each of the geometric length budgets. -/
theorem volume_eq_zero_iff_rationalIntervalCover (N : Set ℝ) :
    volume N = 0 ↔ ∃ a b : ℕ → ℕ → ℚ,
      rationalIntervalCoverBudget a b ∧ N ⊆ rationalIntervalCoveredSet a b := by
  constructor
  · intro hN
    have h (k : ℕ) := volume_null_exists_rational_interval_list hN
      (ε := (1/2 : ℝ≥0∞)^k) (ENNReal.pow_pos (by norm_num) _)
      (by finiteness)
    choose a b hS hCost using h
    exact ⟨a,b,hCost,fun ω hω => mem_iInter.mpr (fun k => hS k hω)⟩
  · rintro ⟨a,b,hBudget,hSub⟩
    exact measure_mono_null hSub (rationalIntervalCoveredSet_volume_zero hBudget)

/-- The native learning implication can use the same rational interval
cover tests as the random-model cardinal argument. -/
theorem borelFixedMarginalSeparation_of_rationalIntervalCover_preimages {I : Type}
    (weights : StandardCircle.Weights) (r : I → ℝ) (hI : (ℵ₁ : Cardinal) < #I)
    (h : ∀ a b, rationalIntervalCoverBudget a b → (r ⁻¹' rationalIntervalCoveredSet a b).Countable) :
    BorelFixedMarginalSeparation := by
  apply borelFixedMarginalSeparation_of_countable_null_preimages weights r hI
  intro N _ hN
  obtain ⟨a,b,hBudget,hSub⟩ := (volume_eq_zero_iff_rationalIntervalCover N).mp hN
  exact (h a b hBudget).mono (preimage_mono hSub)

#print axioms volume_eq_zero_iff_rationalIntervalCover
#print axioms borelFixedMarginalSeparation_of_rationalIntervalCover_preimages

end
