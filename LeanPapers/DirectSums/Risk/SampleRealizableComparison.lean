import LeanPapers.DirectSums.Risk.SampleRealizableRisk

/-! Theorem 2.1 for finite-sample realizability in the admitted measurable model. -/

open MeasureTheory
open scoped Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSingletonClass X] [MeasurableEq Y] [Nonempty X] [Nonempty Y]

omit [MeasurableSingletonClass X] [MeasurableEq Y] [Nonempty X] [Nonempty Y] in
private theorem concepts_power_measurable {H : Set (X → Y)} (hMeas : ∀ h ∈ H, Measurable h)
    (r : ℕ) : ∀ h ∈ conceptPower H r, Measurable h := by
  rintro _ ⟨f,hf,rfl⟩
  exact measurable_pi_iff.mpr (fun i => (hMeas _ (hf i)).comp (measurable_pi_apply i))

theorem sampleRealizableRisk_power_infiniteDS {H : Set (X → Y)} (hH : H.Nonempty)
    (hMeas : ∀ h ∈ H, Measurable h) {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (hInf : ∀ m, DS.HasDim H 1 m) :
    (1/8 : ℝ) ≤ sampleRealizableRisk (conceptPower H r) n ∧
      sampleRealizableRisk (conceptPower H r) n ≤ 1 :=
  ⟨(countableRealizableRisk_power_infiniteDS hH hn hr hInf).1.trans
      (measuredRealizableRisk_le_sampleRealizableRisk (conceptPower_nonempty hH r)
        (concepts_power_measurable hMeas r) n),
    sampleRealizableRisk_le_one (conceptPower_nonempty hH r) n⟩

theorem sampleRealizableRisk_power_rate_of_agree_disagree {H : Set (X → Y)}
    (hMeas : ∀ h ∈ H, Measurable h) {d n r : ℕ} (hD : DS.Exact H 1 d)
    (hRule : HasMeasurableOrderedOneInclusion H d n)
    {f g : X → Y} (hf : f ∈ H) (hg : g ∈ H) (anchor varied : X)
    (hEq : f anchor = g anchor) (hNe : f varied ≠ g varied) (hn : 0 < n) (hr : 0 < r) :
    (1/16 : ℝ) * min 1 ((r : ℝ) * (d : ℝ) / (n : ℝ)) ≤ sampleRealizableRisk (conceptPower H r) n ∧
      sampleRealizableRisk (conceptPower H r) n ≤ 2 * min 1 ((r : ℝ) * (d : ℝ) / (n : ℝ)) := by
  let hH : H.Nonempty := ⟨f,hf⟩
  refine ⟨(measuredRealizableRisk_power_rate_lower_of_agree_disagree hD hf hg anchor varied hEq hNe hn hr).trans
    (measuredRealizableRisk_le_sampleRealizableRisk (conceptPower_nonempty hH r)
      (concepts_power_measurable hMeas r) n), ?_⟩
  refine (sampleRealizableRisk_power_upper hH n r).trans (truncation_double_le _ _ ?_)
  have hn' : 0 < (n : ℝ) := by positivity
  have hbase : sampleRealizableRisk H n ≤ 2 * (d : ℝ) / (n : ℝ) :=
    (sampleRealizableRisk_le_twice_ds_div_succ hH hRule).trans
      (div_le_div_of_nonneg_left (by positivity) hn' (by linarith))
  calc
    (r : ℝ) * sampleRealizableRisk H n ≤ (r : ℝ) * (2 * (d : ℝ) / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hbase (by positivity)
    _ = 2 * ((r : ℝ) * (d : ℝ) / (n : ℝ)) := by ring

/-- The same universal constants apply to joint labeled IID row laws
with arbitrary dependence within a row and almost-sure finite realizability. -/
theorem sampleRealizableRisk_power_comparison {H : Set (X → Y)} (hH : H.Nonempty)
    (hMeas : ∀ h ∈ H, Measurable h) {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (hRule : ∀ d, DS.Exact H 1 d → HasMeasurableOrderedOneInclusion H d n)
    (hIdentification : (∀ {f g : X → Y}, f ∈ H → g ∈ H → ∀ x, f x = g x → f = g) →
      HasMeasurableIdentification H) :
    (1/32 : ℝ) * min 1 ((r : ℝ) * sampleRealizableRisk H n) ≤ sampleRealizableRisk (conceptPower H r) n ∧
      sampleRealizableRisk (conceptPower H r) n ≤ min 1 ((r : ℝ) * sampleRealizableRisk H n) := by
  refine ⟨?_, sampleRealizableRisk_power_upper hH n r⟩
  by_cases hFin : ∃ d, DS.Exact H 1 d
  · obtain ⟨d,hd⟩ := hFin
    by_cases h : ∃ f ∈ H, ∃ g ∈ H, ∃ x, f x = g x ∧ f ≠ g
    · obtain ⟨f,hf,g,hg,x,hx,hne⟩ := h
      have hy : ∃ y, f y ≠ g y := by by_contra! he; exact hne (funext he)
      obtain ⟨y,hy⟩ := hy
      have hbound := (sampleRealizableRisk_power_rate_of_agree_disagree hMeas hd (hRule d hd)
        hf hg x y hx hy hn hr).1
      have hbase := (sampleRealizableRisk_le_twice_ds_div_succ hH (hRule d hd)).trans
        (div_le_div_of_nonneg_left (by positivity) (show 0 < (n : ℝ) by positivity) (by linarith))
      have hmul := mul_le_mul_of_nonneg_left hbase (show 0 ≤ (r : ℝ) by positivity)
      have hc := truncation_double_le ((r : ℝ) * sampleRealizableRisk H n) ((r : ℝ) * (d : ℝ) / (n : ℝ)) (by
        calc
          _ ≤ (r : ℝ) * (2 * (d : ℝ) / (n : ℝ)) := hmul
          _ = _ := by ring)
      linarith
    · have hId : ∀ {f g : X → Y}, f ∈ H → g ∈ H → ∀ x, f x = g x → f = g := by
        intro f g hf hg x hx
        by_contra hne
        exact h ⟨f,hf,g,hg,x,hx,hne⟩
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [sampleRealizableRisk_identified hH j (hIdentification hId),
        sampleRealizableRisk_identified_power hH j r (hIdentification hId)]
      norm_num
  · have hs := (sampleRealizableRisk_power_infiniteDS hH hMeas hn hr
      (hasDim_all_of_no_finite_exact hH hFin)).1
    have hm := min_le_left (1 : ℝ) ((r : ℝ) * sampleRealizableRisk H n)
    linarith

omit [MeasurableEq Y] in
/-- In the countable discrete model both admissibility conditions follow
from countability. The distribution may be only finitely realizable. -/
theorem countableSampleRealizableRisk_power_comparison [Countable X] [Countable Y]
    [MeasurableSingletonClass Y] {H : Set (X → Y)} (hH : H.Nonempty)
    {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    (1/32 : ℝ) * min 1 ((r : ℝ) * sampleRealizableRisk H n) ≤ sampleRealizableRisk (conceptPower H r) n ∧
      sampleRealizableRisk (conceptPower H r) n ≤ min 1 ((r : ℝ) * sampleRealizableRisk H n) := by
  letI : MeasurableEq Y := ⟨(Set.to_countable _).measurableSet⟩
  have hMeas : ∀ h ∈ H, Measurable h := fun _ _ => measurable_of_countable _
  apply sampleRealizableRisk_power_comparison hH hMeas hn hr
  · intro d hD
    exact exists_measurable_ordered_oneInclusion hH hMeas (hasCountableLossCore_of_countable H) hD.2
  · intro hId
    let pred (z : X × Y × X) : Y :=
      if h : ∃ f ∈ H, f z.1 = z.2.1 then h.choose z.2.2 else Classical.choice ‹Nonempty Y›
    refine ⟨pred,measurable_of_countable _,fun f hf x x' => ?_⟩
    unfold pred
    split
    · rename_i he
      exact congrFun (hId he.choose_spec.1 hf x he.choose_spec.2) x'
    · rename_i he
      exact (he ⟨f,hf,rfl⟩).elim

end LeanPapers.DirectSums.Risk
