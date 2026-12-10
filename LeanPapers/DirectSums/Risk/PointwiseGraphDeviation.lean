import LeanPapers.DirectSums.Risk.DiffuseCountableGraphDeviation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Pointwise measurable loss classes have the same uniform deviation as their countable cores. -/

open MeasureTheory Filter
open scoped BigOperators Classical Topology

noncomputable section
namespace LeanPapers.DirectSums.Risk

/-- For Boolean losses, pointwise convergence to a class member is eventual
agreement at each labeled input. The convergence sequence may depend on the member. -/
def HasCountableLossCore {X Y : Type*} (H : Set (X → Y)) : Prop :=
  ∃ G : Set (X → Y), G ⊆ H ∧ G.Countable ∧
    ∀ f ∈ H, ∃ seq : ℕ → ↥G, ∀ z, ∀ᶠ k in atTop, booleanLoss (seq k).val z = booleanLoss f z

private theorem error_eq_boolLoss {X Y : Type*} (f : X → Y) (z : X × Y) :
    error (f z.1) z.2 = if booleanLoss f z then 1 else 0 := by
  by_cases h : f z.1 = z.2 <;> simp [booleanLoss,error,h]

private theorem finiteGraphTraceBounds {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}
    (μ : Measure (X×Y)) [IsProbabilityMeasure μ] (s : Fin (n+1) → X×Y) (J : Set (X → Y)) :
    BddAbove ((fun f => |empiricalLoss s f-(∫ z,error (f z.1) z.2 ∂μ)|) '' J) := by
  refine ⟨1,?_⟩
  rintro _ ⟨f,_,rfl⟩
  have he₀ : 0 ≤ empiricalLoss s f :=
    div_nonneg (Finset.sum_nonneg (fun _ _ => error_nonneg _ _)) (by positivity)
  have he₁ : empiricalLoss s f ≤ 1 := by
    unfold empiricalLoss
    apply (div_le_one₀ (by positivity : 0 < ((n+1 : ℕ) : ℝ))).mpr
    calc
      _ ≤ ∑ _i : Fin (n+1), (1 : ℝ) := Finset.sum_le_sum (fun _ _ => error_le_one _ _)
      _ = _ := by simp
  have hp₀ : 0 ≤ ∫ z,error (f z.1) z.2 ∂μ := integral_nonneg (fun _ => error_nonneg _ _)
  have hp₁ : (∫ z,error (f z.1) z.2 ∂μ) ≤ 1 := by
    simpa only [integral_const,probReal_univ,one_smul] using
      (integral_mono_of_nonneg (μ := μ) (ae_of_all μ (fun z => error_nonneg (f z.1) z.2))
        (integrable_const (1 : ℝ)) (ae_of_all μ (fun z => error_le_one (f z.1) z.2)))
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem graphShatters_of_lossCore {X Y : Type*} {H G : Set (X → Y)} {d : ℕ}
    (hCore : ∀ f ∈ H, ∃ seq : ℕ → ↥G, ∀ z, ∀ᶠ k in atTop,
      booleanLoss (seq k).val z = booleanLoss f z)
    {x : Fin d → X} (h : GraphShatters H x) : GraphShatters G x := by
  obtain ⟨y,hR⟩ := h
  refine ⟨y,fun b => ?_⟩
  obtain ⟨f,hf,he⟩ := hR b
  obtain ⟨seq,hs⟩ := hCore f hf
  have hAll : ∀ᶠ k in atTop, ∀ i : Fin d,
      booleanLoss (seq k).val (x i,y i) = booleanLoss f (x i,y i) :=
    eventually_all.mpr (fun i => hs (x i,y i))
  obtain ⟨k,hk⟩ := hAll.exists
  refine ⟨(seq k).val,(seq k).property,fun i => ?_⟩
  have hSame : ((seq k).val (x i) = y i) ↔ f (x i) = y i := by
    have hh := hk i
    constructor
    · intro hg
      simpa [booleanLoss,hg] using hh.symm
    · intro hf'
      simpa [booleanLoss,hf'] using hh
  exact hSame.trans (he i)

set_option maxHeartbeats 1000000 in
/-- Passing from a loss class to a countable pointwise dense core preserves
ordinary iid uniform deviation exactly. -/
theorem measuredUniformDeviation_eq_lossCore {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {H G : Set (X → Y)} (hGH : G ⊆ H)
    (hG : G.Nonempty) (hLoss : ∀ g ∈ G, Measurable (booleanLoss g))
    (hCore : ∀ f ∈ H, ∃ seq : ℕ → ↥G, ∀ z, ∀ᶠ k in atTop,
      booleanLoss (seq k).val z = booleanLoss f z)
    {n : ℕ} (hn : 0 < n) :
    measuredUniformDeviation H n = measuredUniformDeviation G n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hTrace (μ : Measure (X × Y)) [IsProbabilityMeasure μ] (s : Fin (m+1) → X × Y) :
      sSup ((fun f => |empiricalLoss s f-(∫ z,error (f z.1) z.2 ∂μ)|) '' H) =
      sSup ((fun f => |empiricalLoss s f-(∫ z,error (f z.1) z.2 ∂μ)|) '' G) := by
    let score (f : X → Y) := |empiricalLoss s f-(∫ z,error (f z.1) z.2 ∂μ)|
    change sSup (score '' H) = sSup (score '' G)
    refine le_antisymm ?_ (csSup_le_csSup (finiteGraphTraceBounds μ s H) (hG.image _) (Set.image_mono hGH))
    apply csSup_le ((hG.mono hGH).image _)
    rintro _ ⟨f,hf,rfl⟩
    obtain ⟨seq,hs⟩ := hCore f hf
    have hE (z : X×Y) : ∀ᶠ k in atTop, error ((seq k).val z.1) z.2 = error (f z.1) z.2 :=
      (hs z).mono (fun k he => by rw [error_eq_boolLoss (seq k).val z,error_eq_boolLoss f z,he])
    have hEmp : ∀ᶠ k in atTop, empiricalLoss s (seq k).val = empiricalLoss s f := by
      filter_upwards [eventually_all.mpr (fun i : Fin (m+1) => hE (s i))] with k hk
      unfold empiricalLoss
      congr 1
      exact Finset.sum_congr rfl (fun i _ => hk i)
    have hMeas (k : ℕ) : Measurable (fun z : X×Y => error ((seq k).val z.1) z.2) := by
      simp_rw [error_eq_boolLoss]
      exact (measurable_of_countable (fun a : Bool => if a then (1 : ℝ) else 0)).comp
        (hLoss (seq k).val (seq k).property)
    have hPop : Tendsto (fun k => ∫ z,error ((seq k).val z.1) z.2 ∂μ) atTop
        (𝓝 (∫ z,error (f z.1) z.2 ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun k => (hMeas k).aestronglyMeasurable) (integrable_const _)
        (fun k => ae_of_all μ (fun z => by
          simpa only [Real.norm_eq_abs,abs_of_nonneg (error_nonneg _ _)] using
            error_le_one ((seq k).val z.1) z.2))
        (ae_of_all μ (fun z => tendsto_const_nhds.congr' ((hE z).mono (fun _ h => h.symm))))
    have hScore : Tendsto (fun k => score (seq k).val) atTop (𝓝 (score f)) :=
      (continuous_abs.tendsto _).comp
        ((tendsto_const_nhds.congr' (hEmp.mono (fun _ h => h.symm))).sub hPop)
    exact le_of_tendsto' hScore (fun k =>
      le_csSup (finiteGraphTraceBounds μ s G) ⟨(seq k).val,(seq k).property,rfl⟩)
  have hIntegral (μ : Measure (X × Y)) [IsProbabilityMeasure μ] :
      (∫ s : Fin (m+1) → X × Y, sSup ((fun f => |empiricalLoss s f-(∫ z,error (f z.1) z.2 ∂μ)|) '' H)
        ∂Measure.pi (fun _ => μ)) =
      (∫ s : Fin (m+1) → X × Y, sSup ((fun f => |empiricalLoss s f-(∫ z,error (f z.1) z.2 ∂μ)|) '' G)
        ∂Measure.pi (fun _ => μ)) := integral_congr_ae (ae_of_all _ (hTrace μ))
  unfold measuredUniformDeviation
  congr 1
  ext r
  constructor
  · rintro ⟨μ,hμ,rfl⟩
    letI := hμ
    exact ⟨μ,hμ,hIntegral μ⟩
  · rintro ⟨μ,hμ,rfl⟩
    letI := hμ
    exact ⟨μ,hμ,(hIntegral μ).symm⟩

/-- The positive-dimensional sharp rate under the usual pointwise
measurability condition, including classes and input spaces of arbitrary cardinality. -/
theorem measuredUniformDeviation_logFree_two_sided_pointwiseMeasurable {X Y : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {H : Set (X → Y)} {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hG : HasGraphDim H d) (hLoss : ∀ f ∈ H, Measurable (booleanLoss f))
    (hSep : HasCountableLossCore H) :
    (1/32 : ℝ)*min 1 (Real.sqrt ((d : ℝ)/n)) ≤ measuredUniformDeviation H n ∧
    measuredUniformDeviation H n ≤
      2*finiteRademacherChainConstant*min 1 (Real.sqrt ((d : ℝ)/n)) := by
  obtain ⟨G,hGH,hC,hCore⟩ := hSep
  letI : Countable ↥G := Set.countable_coe_iff.mpr hC
  obtain ⟨x,hx⟩ := hG.1
  have hX := graphShatters_of_lossCore hCore hx
  have hNE : G.Nonempty := by
    obtain ⟨_,h⟩ := hX
    obtain ⟨f,hf,_⟩ := h (fun _ => false)
    exact ⟨f,hf⟩
  have hDim : HasGraphDim G d := by
    refine ⟨⟨x,hX⟩,fun m y h => ?_⟩
    apply hG.2 m y
    obtain ⟨lab,hs⟩ := h
    refine ⟨lab,fun b => ?_⟩
    obtain ⟨f,hf,hb⟩ := hs b
    exact ⟨f,hGH hf,hb⟩
  have hLossG (f : X → Y) (hf : f ∈ G) := hLoss f (hGH hf)
  rw [measuredUniformDeviation_eq_lossCore hGH hNE hLossG hCore hn]
  exact measuredUniformDeviation_logFree_two_sided_countableClass hd hn hDim hLossG

end LeanPapers.DirectSums.Risk
