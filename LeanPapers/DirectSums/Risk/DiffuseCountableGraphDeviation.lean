import LeanPapers.DirectSums.Risk.DiffuseGraphDeviation
import Mathlib.Data.Set.FiniteExhaustion

/-! The graph deviation theorem for countable classes on general probability spaces. -/

open MeasureTheory
open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

private def graphDeviationScore {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {n : ℕ} (μ : Measure (X × Y)) (s : Fin (n+1) → X × Y) (f : X → Y) : ℝ :=
  |empiricalLoss s f-(∫ z, error (f z.1) z.2 ∂μ)|

private def graphDeviation {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {n : ℕ} (μ : Measure (X × Y)) (H : Set (X → Y)) (s : Fin (n+1) → X × Y) : ℝ :=
  sSup (graphDeviationScore μ s '' H)

private theorem graphDeviationScore_le_one {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {n : ℕ} (μ : Measure (X × Y)) [IsProbabilityMeasure μ] (s : Fin (n+1) → X × Y) (f : X → Y) :
    graphDeviationScore μ s f ≤ 1 := by
  have he₀ : 0 ≤ empiricalLoss s f :=
    div_nonneg (Finset.sum_nonneg (fun _ _ => error_nonneg _ _)) (by positivity)
  have he₁ : empiricalLoss s f ≤ 1 := by
    unfold empiricalLoss
    apply (div_le_one₀ (by positivity : 0 < ((n+1 : ℕ) : ℝ))).mpr
    calc
      _ ≤ ∑ _i : Fin (n+1), (1 : ℝ) := Finset.sum_le_sum (fun _ _ => error_le_one _ _)
      _ = _ := by simp
  have hp₀ : 0 ≤ ∫ z, error (f z.1) z.2 ∂μ := integral_nonneg (fun _ => error_nonneg _ _)
  have hp₁ : (∫ z, error (f z.1) z.2 ∂μ) ≤ 1 := by
    simpa only [integral_const,probReal_univ,one_smul] using
      (integral_mono_of_nonneg (μ := μ) (ae_of_all μ (fun z => error_nonneg (f z.1) z.2))
        (integrable_const (1 : ℝ)) (ae_of_all μ (fun z => error_le_one (f z.1) z.2)))
  unfold graphDeviationScore
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem graphDeviation_bddAbove {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {n : ℕ} (μ : Measure (X × Y)) [IsProbabilityMeasure μ] (s : Fin (n+1) → X × Y)
    (H : Set (X → Y)) : BddAbove (graphDeviationScore μ s '' H) := by
  refine ⟨1,?_⟩
  rintro _ ⟨f,_,rfl⟩
  exact graphDeviationScore_le_one μ s f

private theorem graphDeviation_bounds {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {n : ℕ} (μ : Measure (X × Y)) [IsProbabilityMeasure μ] (s : Fin (n+1) → X × Y)
    {H : Set (X → Y)} (hH : H.Nonempty) :
    0 ≤ graphDeviation μ H s ∧ graphDeviation μ H s ≤ 1 := by
  obtain ⟨f,hf⟩ := hH
  refine ⟨(abs_nonneg _).trans (le_csSup (graphDeviation_bddAbove μ s H) ⟨f,hf,rfl⟩),?_⟩
  exact csSup_le ((show H.Nonempty from ⟨f,hf⟩).image _) (by
    rintro _ ⟨g,_,rfl⟩
    exact graphDeviationScore_le_one μ s g)

private theorem graphDeviation_measurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {n : ℕ} (μ : Measure (X × Y)) (H : Set (X → Y)) [Countable ↥H]
    (hLoss : ∀ f ∈ H, Measurable (booleanLoss f)) :
    Measurable (graphDeviation (n := n) μ H) := by
  have he : graphDeviation (n := n) μ H =
      (fun s => ⨆ f : ↥H, graphDeviationScore μ s f.val) := by
    funext s
    unfold graphDeviation
    rw [Set.image_eq_range]
    rfl
  rw [he]
  apply Measurable.iSup
  intro f
  have hm : Measurable (fun z : X × Y => error (f.val z.1) z.2) := by
    have heq : (fun z : X × Y => error (f.val z.1) z.2) =
        (fun a : Bool => if a then (1 : ℝ) else 0) ∘ booleanLoss f.val := by
      funext z
      by_cases h : f.val z.1 = z.2 <;> simp [booleanLoss,error,h]
    rw [heq]
    exact (measurable_of_countable _).comp (hLoss f.val f.property)
  unfold graphDeviationScore empiricalLoss
  exact continuous_abs.measurable.comp
    (((Finset.measurable_sum Finset.univ (fun i _ => hm.comp (measurable_pi_apply i))).div_const _).sub
      measurable_const)

set_option maxHeartbeats 1000000 in
/-- Exhaustion by finite subfamilies with fixed graph-shattering witnesses
extends the sharp rate to every countable class of measurable losses. -/
theorem measured_graph_expectedDeviation_upper_countableClass {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {H : Set (X → Y)} [Countable ↥H]
    {d n : ℕ} (hd : 0 < d) (hG : HasGraphDim H d)
    (hLoss : ∀ f ∈ H, Measurable (booleanLoss f))
    (μ : Measure (X × Y)) [IsProbabilityMeasure μ] :
    (∫ s : Fin (n+1) → X × Y,
      sSup ((fun f => |empiricalLoss s f-(∫ z, error (f z.1) z.2 ∂μ)|) '' H)
      ∂Measure.pi (fun _ => μ)) ≤
        2*finiteRademacherChainConstant*Real.sqrt ((d : ℝ)/((n : ℝ)+1)) := by
  obtain ⟨x,lab,hR⟩ := hG.1
  choose rep hrep hEq using hR
  let W : Set (X → Y) := Set.range rep
  have hW : W.Nonempty := Set.range_nonempty rep
  have hWH : W ⊆ H := by rintro _ ⟨b,rfl⟩; exact hrep b
  have hH : H.Nonempty := hW.mono hWH
  let E := (Set.countable_coe_iff.mp (inferInstance : Countable ↥H)).finiteExhaustion
  let F (k : ℕ) := W ∪ E k
  have hF (k : ℕ) : (F k).Nonempty := hW.mono Set.subset_union_left
  have hFin (k : ℕ) : (F k).Finite := (Set.finite_range rep).union (E.finite k)
  have hFH (k : ℕ) : F k ⊆ H := by
    apply Set.union_subset hWH
    intro f hf
    rw [← E.iUnion_eq]
    exact Set.mem_iUnion.mpr ⟨k,hf⟩
  have hG' (k : ℕ) : HasGraphDim (F k) d := by
    refine ⟨⟨x,lab,fun b => ⟨rep b,Or.inl ⟨b,rfl⟩,hEq b⟩⟩,fun m y h => ?_⟩
    apply hG.2 m y
    obtain ⟨l,hS⟩ := h
    refine ⟨l,fun b => ?_⟩
    obtain ⟨g,hg,hb⟩ := hS b
    exact ⟨g,hFH k hg,hb⟩
  let ν := Measure.pi (fun _ : Fin (n+1) => μ)
  let D (k : ℕ) := graphDeviation (n := n) μ (F k)
  let A := graphDeviation (n := n) μ H
  have hD (k : ℕ) (s : Fin (n+1) → X×Y) : 0 ≤ D k s ∧ D k s ≤ 1 :=
    graphDeviation_bounds μ s (hF k)
  have hA (s : Fin (n+1) → X×Y) : 0 ≤ A s ∧ A s ≤ 1 := graphDeviation_bounds μ s hH
  have hInt (g : (Fin (n+1) → X×Y) → ℝ) (hg : Measurable g)
      (hb : ∀ s, 0 ≤ g s ∧ g s ≤ 1) : Integrable g ν :=
    (integrable_const (μ := ν) (1 : ℝ)).mono' hg.aestronglyMeasurable
      (ae_of_all ν (fun s => by simpa only [Real.norm_eq_abs,abs_of_nonneg (hb s).1] using (hb s).2))
  have hIntegrable (k : ℕ) : Integrable (D k) ν := by
    letI : Finite ↥(F k) := hFin k
    exact hInt (D k) (graphDeviation_measurable μ (F k) (fun f hf => hLoss f (hFH k hf))) (hD k)
  have hm (s : Fin (n+1) → X×Y) : Monotone (fun k => D k s) := by
    intro j k hj
    apply csSup_le_csSup (graphDeviation_bddAbove μ s (F k)) ((hF j).image _)
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨f,hf.elim Or.inl (fun he => Or.inr (E.mono hj he)),rfl⟩
  have hB (s : Fin (n+1) → X×Y) : BddAbove (Set.range (fun k => D k s)) := by
    refine ⟨1,?_⟩
    rintro _ ⟨k,rfl⟩
    exact (hD k s).2
  have hSup (s : Fin (n+1) → X×Y) : A s = ⨆ k, D k s := by
    apply le_antisymm
    · apply csSup_le (hH.image _)
      rintro _ ⟨f,hf,rfl⟩
      have hmem : f ∈ ⋃ k, E k := E.iUnion_eq.symm ▸ hf
      obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hmem
      exact (le_csSup (graphDeviation_bddAbove μ s (F k)) ⟨f,Or.inr hk,rfl⟩).trans (le_ciSup (hB s) k)
    · apply ciSup_le
      intro k
      apply csSup_le_csSup (graphDeviation_bddAbove μ s H) ((hF k).image _)
      exact Set.image_mono (hFH k)
  have hT := integral_tendsto_of_tendsto_of_monotone (μ := ν) hIntegrable
    (hInt A (graphDeviation_measurable μ H hLoss) hA) (ae_of_all ν hm)
    (ae_of_all ν (fun s => hSup s ▸ tendsto_atTop_ciSup (hm s) (hB s)))
  apply le_of_tendsto' hT
  intro k
  letI : Finite ↥(F k) := hFin k
  exact measured_graph_expectedDeviation_upper_finiteClass hd (hG' k)
    (fun f hf => hLoss f (hFH k hf)) μ

/-- The sharp worst-law upper rate for countable measurable classes. The
underlying observation law may have diffuse components. -/
theorem measuredUniformDeviation_logFree_upper_countableClass {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {H : Set (X → Y)} [Countable ↥H]
    {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (hG : HasGraphDim H d)
    (hLoss : ∀ f ∈ H, Measurable (booleanLoss f)) :
    measuredUniformDeviation H n ≤
      2*finiteRademacherChainConstant*min 1 (Real.sqrt ((d : ℝ)/(n : ℝ))) := by
  have hH : H.Nonempty := by
    obtain ⟨_,_,h⟩ := hG.1
    obtain ⟨f,hf,_⟩ := h (fun _ => false)
    exact ⟨f,hf⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  unfold measuredUniformDeviation
  apply csSup_le
  · obtain ⟨x,y,_⟩ := hG.1
    let i : Fin d := ⟨0,hd⟩
    exact ⟨_,Measure.dirac (x i,y i),inferInstance,rfl⟩
  · rintro _ ⟨μ,hμ,rfl⟩
    letI : IsProbabilityMeasure μ := hμ
    rw [Nat.cast_succ]
    by_cases hs : Real.sqrt ((d : ℝ)/((k : ℝ)+1)) ≤ 1
    · rw [min_eq_right hs]
      exact measured_graph_expectedDeviation_upper_countableClass hd hG hLoss μ
    · rw [min_eq_left (le_of_not_ge hs),mul_one]
      have h₁ : (∫ s : Fin (k+1) → X × Y, graphDeviation μ H s ∂Measure.pi (fun _ => μ)) ≤ 1 := by
        let ν := Measure.pi (fun _ : Fin (k+1) => μ)
        simpa only [integral_const,probReal_univ,one_smul] using
          (integral_mono_of_nonneg (μ := ν) (ae_of_all ν (fun s => (graphDeviation_bounds μ s hH).1))
            (integrable_const (1 : ℝ)) (ae_of_all ν (fun s => (graphDeviation_bounds μ s hH).2)))
      exact h₁.trans (by linarith [one_le_finiteRademacherChainConstant])

/-- The positive-dimensional two-sided rate for countable measurable classes
on arbitrary spaces with measurable singletons. -/
theorem measuredUniformDeviation_logFree_two_sided_countableClass {X Y : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {H : Set (X → Y)} [Countable ↥H] {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hG : HasGraphDim H d) (hLoss : ∀ f ∈ H, Measurable (booleanLoss f)) :
    (1/32 : ℝ)*min 1 (Real.sqrt ((d : ℝ)/n)) ≤ measuredUniformDeviation H n ∧
    measuredUniformDeviation H n ≤
      2*finiteRademacherChainConstant*min 1 (Real.sqrt ((d : ℝ)/n)) := by
  obtain ⟨x,hx⟩ := hG.1
  exact ⟨measuredUniformDeviation_graph_lower hn hd hx,
    measuredUniformDeviation_logFree_upper_countableClass hd hn hG hLoss⟩

end LeanPapers.DirectSums.Risk
