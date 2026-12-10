import LeanPapers.DirectSums.Risk.PointwiseGraphDeviation
import LeanPapers.DirectSums.Risk.CountableLogFreeLower
import Mathlib.MeasureTheory.Integral.Prod

/-! A measurable empirical risk minimizer over a countable pointwise loss
core, with a dimension-dependent agnostic excess bound for diffuse laws. -/

open MeasureTheory Filter
open scoped BigOperators Classical Topology

noncomputable section
namespace LeanPapers.DirectSums.Risk

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y]

private theorem loss_measurable {f : X → Y} (hf : Measurable f) :
    Measurable (fun z : X × Y => error (f z.1) z.2) :=
  Measurable.ite (measurableSet_eq_fun (hf.comp measurable_fst) measurable_snd)
    measurable_const measurable_const

private theorem booleanLoss_measurable {f : X → Y} (hf : Measurable f) :
    Measurable (booleanLoss f) := by
  have he : booleanLoss f = (fun z : X × Y => if f z.1 = z.2 then false else true) := by
    funext z
    by_cases h : f z.1 = z.2 <;> simp [booleanLoss,h]
  rw [he]
  exact Measurable.ite (measurableSet_eq_fun (hf.comp measurable_fst) measurable_snd)
    measurable_const measurable_const

private theorem probabilityIntegral_unit {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] (f : Z → ℝ)
    (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) : 0 ≤ (∫ z, f z ∂μ) ∧ (∫ z, f z ∂μ) ≤ 1 := by
  refine ⟨integral_nonneg (fun z => (hf z).1),?_⟩
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono_of_nonneg (μ := μ) (ae_of_all μ (fun z => (hf z).1))
      (integrable_const (1 : ℝ)) (ae_of_all μ (fun z => (hf z).2))

private def errorCount {n : ℕ} (s : LabeledSample X Y n) (f : X → Y) : ℕ :=
  ∑ i, if f (s i).1 = (s i).2 then 0 else 1

omit [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y] in
private theorem empiricalLoss_eq_count {n : ℕ} (s : LabeledSample X Y n) (f : X → Y) :
    empiricalLoss s f = (errorCount s f : ℝ) / (n : ℝ) := by
  unfold empiricalLoss errorCount
  push_cast
  congr 1

omit [MeasurableEq Y] in
private theorem empiricalDeviation_le_one {n : ℕ} (μ : Measure (X × Y))
    [IsProbabilityMeasure μ] (s : LabeledSample X Y (n+1)) (f : X → Y) :
    |empiricalLoss s f-(∫ z,error (f z.1) z.2 ∂μ)| ≤ 1 := by
  have hP := probabilityIntegral_unit μ (fun z => error (f z.1) z.2)
    (fun _ => ⟨error_nonneg _ _,error_le_one _ _⟩)
  have he₀ : 0 ≤ empiricalLoss s f :=
    div_nonneg (Finset.sum_nonneg (fun _ _ => error_nonneg _ _)) (by positivity)
  have he₁ : empiricalLoss s f ≤ 1 := by
    unfold empiricalLoss
    apply (div_le_one₀ (by positivity : 0 < ((n+1 : ℕ) : ℝ))).mpr
    calc
      _ ≤ ∑ _i : Fin (n+1), (1 : ℝ) := Finset.sum_le_sum (fun _ _ => error_le_one _ _)
      _ = _ := by simp
  exact abs_le.mpr ⟨by linarith [hP.2],by linarith [hP.1]⟩

omit [MeasurableEq Y] in
private theorem empiricalDeviationSup_unit {n : ℕ} (μ : Measure (X × Y))
    [IsProbabilityMeasure μ] (s : LabeledSample X Y (n+1)) {G : Set (X → Y)} (hG : G.Nonempty) :
    let u := sSup ((fun f => |empiricalLoss s f-(∫ z,error (f z.1) z.2 ∂μ)|) '' G)
    0 ≤ u ∧ u ≤ 1 := by
  dsimp only
  have hOne (f : X → Y) := empiricalDeviation_le_one μ s f
  refine ⟨?_,csSup_le (hG.image _) (by rintro _ ⟨j,_,rfl⟩; exact hOne j)⟩
  obtain ⟨f,hf⟩ := hG
  exact (abs_nonneg _).trans (le_csSup ⟨1,by rintro _ ⟨j,_,rfl⟩; exact hOne j⟩ ⟨f,hf,rfl⟩)

/-- A countable-valued measurable index attains the empirical minimum, so
the selected predictor is jointly measurable in training and test inputs. -/
theorem exists_measurable_pointwise_core_erm {G : Set (X → Y)} (hG : G.Nonempty)
    (hCount : G.Countable) (hMeas : ∀ f ∈ G, Measurable f) (n : ℕ) :
    ∃ A : Learner X Y n, Measurable (fun sx : LabeledSample X Y n × X => A sx.1 sx.2) ∧
      (∀ s, A s ∈ G) ∧ ∀ s f, f ∈ G → empiricalLoss s (A s) ≤ empiricalLoss s f := by
  letI : Countable ↥G := Set.countable_coe_iff.mpr hCount
  letI : Nonempty ↥G := hG.coe_sort
  obtain ⟨enum,hEnum⟩ := exists_surjective_nat ↥G
  let good (s : LabeledSample X Y n) (k : ℕ) := ∀ j, errorCount s (enum k).val ≤ errorCount s (enum j).val
  have hGood (s : LabeledSample X Y n) : ∃ k, good s k := by
    let q (m : ℕ) := ∃ k, errorCount s (enum k).val = m
    have hq : ∃ m, q m := ⟨_,0,rfl⟩
    obtain ⟨k,hk⟩ := Nat.find_spec hq
    exact ⟨k,fun j => hk.symm ▸ Nat.find_min' hq ⟨j,rfl⟩⟩
  let pick (s : LabeledSample X Y n) := Nat.find (hGood s)
  let A (s : LabeledSample X Y n) := (enum (pick s)).val
  have hc (k : ℕ) : Measurable (fun s : LabeledSample X Y n => errorCount s (enum k).val) := by
    unfold errorCount
    apply Finset.measurable_sum
    intro i _
    apply Measurable.ite _ measurable_const measurable_const
    exact measurableSet_eq_fun
      (((hMeas _ (enum k).property).comp measurable_fst).comp (measurable_pi_apply i))
      (measurable_snd.comp (measurable_pi_apply i))
  have hp : Measurable pick := by
    apply measurable_find
    intro k
    change MeasurableSet {s | ∀ j, errorCount s (enum k).val ≤ errorCount s (enum j).val}
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter (fun j => measurableSet_le (hc k) (hc j))
  refine ⟨A,?_,fun s => (enum (pick s)).property,fun s f hf => ?_⟩
  · have hEval : Measurable (fun p : ℕ × X => (enum p.1).val p.2) :=
      measurable_from_prod_countable_right (fun k => hMeas _ (enum k).property)
    exact hEval.comp ((hp.comp measurable_fst).prodMk measurable_snd)
  · obtain ⟨j,hj⟩ := hEnum ⟨f,hf⟩
    rw [empiricalLoss_eq_count,empiricalLoss_eq_count]
    have hle := Nat.find_spec (hGood s) j
    change errorCount s (A s) ≤ errorCount s (enum j).val at hle
    rw [hj] at hle
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (by positivity)

/-- Pointwise eventual agreement of a countable loss core preserves the
best comparator population risk under every probability law. -/
theorem populationInf_eq_pointwise_core {H G : Set (X → Y)} (hGH : G ⊆ H) (hG : G.Nonempty)
    (hMeas : ∀ f ∈ G, Measurable f)
    (hCore : ∀ f ∈ H, ∃ seq : ℕ → ↥G, ∀ z, ∀ᶠ k in atTop,
      booleanLoss (seq k).val z = booleanLoss f z)
    (μ : Measure (X × Y)) [IsProbabilityMeasure μ] :
    sInf ((fun f : X → Y => ∫ z, error (f z.1) z.2 ∂μ) '' G) =
      sInf ((fun f : X → Y => ∫ z, error (f z.1) z.2 ∂μ) '' H) := by
  let P (f : X → Y) := ∫ z, error (f z.1) z.2 ∂μ
  have hB (J : Set (X → Y)) : BddBelow (P '' J) :=
    ⟨0,by rintro _ ⟨f,_,rfl⟩; exact integral_nonneg (fun _ => error_nonneg _ _)⟩
  apply le_antisymm _ (csInf_le_csInf (hB H) (hG.image _) (Set.image_mono hGH))
  apply le_csInf ((hG.mono hGH).image _)
  rintro _ ⟨f,hf,rfl⟩
  obtain ⟨seq,hs⟩ := hCore f hf
  have hLossEq (z : X × Y) : ∀ᶠ k in atTop, error ((seq k).val z.1) z.2 = error (f z.1) z.2 :=
    (hs z).mono (fun k he => by
      have hc (g : X → Y) : error (g z.1) z.2 = if booleanLoss g z then 1 else 0 := by
        by_cases h : g z.1 = z.2 <;> simp [booleanLoss,error,h]
      rw [hc,hc,he])
  have hT : Tendsto (fun k => P (seq k).val) atTop (𝓝 (P f)) :=
    tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun k => (loss_measurable (hMeas _ (seq k).property)).aestronglyMeasurable)
      (integrable_const _)
      (fun k => ae_of_all μ (fun z => by
        simpa only [Real.norm_eq_abs,abs_of_nonneg (error_nonneg _ _)] using
          error_le_one ((seq k).val z.1) z.2))
      (ae_of_all μ (fun z => tendsto_const_nhds.congr' ((hLossEq z).mono (fun _ h => h.symm))))
  exact ge_of_tendsto' hT (fun k => csInf_le (hB G) ⟨(seq k).val,(seq k).property,rfl⟩)

private theorem measuredExpected_eq_train_test {n : ℕ} (A : Learner X Y n)
    (hA : Measurable (fun sx : LabeledSample X Y n × X => A sx.1 sx.2))
    (μ : Measure (X × Y)) [IsProbabilityMeasure μ] :
    (∫ s : Fin (n+1) → X × Y, error (A (Fin.tail s) (s 0).1) (s 0).2 ∂Measure.pi (fun _ => μ)) =
      ∫ s : Fin n → X × Y, ∫ z, error (A s z.1) z.2 ∂μ ∂Measure.pi (fun _ => μ) := by
  let σ := Measure.pi (fun _ : Fin n => μ)
  let loss (p : (X × Y) × LabeledSample X Y n) := error (A p.2 p.1.1) p.1.2
  have hM : Measurable loss := Measurable.ite
    (measurableSet_eq_fun (hA.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))
      (measurable_snd.comp measurable_fst)) measurable_const measurable_const
  have hInt : Integrable loss (μ.prod σ) :=
    (integrable_const (1 : ℝ)).mono' hM.aestronglyMeasurable (ae_of_all _ (fun p => by
      simpa only [loss,Real.norm_eq_abs,abs_of_nonneg (error_nonneg _ _)] using error_le_one (A p.2 p.1.1) p.1.2))
  rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm).integral_comp']
  simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Equiv.coe_fn_mk,
    Fin.insertNth_zero',Fin.tail_cons,Fin.cons_zero]
  exact integral_prod_symm loss hInt

set_option maxHeartbeats 700000 in
/-- The graph complexity bound yields a single distribution-free ERM for
infinite classes with a countable pointwise loss core. -/
theorem exists_measurable_pointwiseCore_agnosticUpper_graph {H : Set (X → Y)}
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (hMeas : ∀ f ∈ H, Measurable f) (hSep : HasCountableLossCore H)
    {g n : ℕ} (hg : 0 < g) (hn : 0 < n) (hGraph : HasGraphDim H g) :
    ∃ A : Learner X Y n, Measurable (fun sx : LabeledSample X Y n × X => A sx.1 sx.2) ∧
      ∀ μ : Measure (X × Y), IsProbabilityMeasure μ → measuredAgnosticExcess H μ A ≤
        4 * finiteRademacherChainConstant * min 1 (Real.sqrt ((g : ℝ)/n)) := by
  have hH : H.Nonempty := by
    obtain ⟨_,_,h⟩ := hGraph.1
    obtain ⟨f,hf,_⟩ := h (fun _ => false)
    exact ⟨f,hf⟩
  obtain ⟨G,hGH,hCount,hCore⟩ := hSep
  have hG : G.Nonempty := by
    obtain ⟨f,hf⟩ := hH
    obtain ⟨seq,_⟩ := hCore f hf
    exact ⟨(seq 0).val,(seq 0).property⟩
  letI : Countable ↥G := Set.countable_coe_iff.mpr hCount
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨A,hA,hAG,hErm⟩ := exists_measurable_pointwise_core_erm hG hCount
    (fun f hf => hMeas f (hGH hf)) (m+1)
  refine ⟨A,hA,fun μ hμ => ?_⟩
  letI : IsProbabilityMeasure μ := hμ
  let σ := Measure.pi (fun _ : Fin (m+1) => μ)
  let P (f : X → Y) := ∫ z, error (f z.1) z.2 ∂μ
  let D (s : LabeledSample X Y (m+1)) := sSup ((fun f => |empiricalLoss s f-P f|) '' G)
  have hP (f : X → Y) : 0 ≤ P f ∧ P f ≤ 1 :=
    probabilityIntegral_unit μ _ (fun _ => ⟨error_nonneg _ _,error_le_one _ _⟩)
  have hD (s : LabeledSample X Y (m+1)) (f : X → Y) (hf : f ∈ G) :
      |empiricalLoss s f - P f| ≤ D s :=
    le_csSup ⟨1,by rintro _ ⟨j,_,rfl⟩; exact empiricalDeviation_le_one μ s j⟩ ⟨f,hf,rfl⟩
  have hDB (s : LabeledSample X Y (m+1)) : 0 ≤ D s ∧ D s ≤ 1 := empiricalDeviationSup_unit μ s hG
  have hDM : Measurable D := by
    have he : D = (fun s => ⨆ f : ↥G, |empiricalLoss s f.val - P f.val|) := by
      funext s
      unfold D
      rw [Set.image_eq_range]
      rfl
    rw [he]
    apply Measurable.iSup
    intro f
    unfold empiricalLoss
    exact continuous_abs.measurable.comp
      (((Finset.measurable_sum Finset.univ (fun i _ =>
        (loss_measurable (hMeas _ (hGH f.property))).comp (measurable_pi_apply i))).div_const _).sub measurable_const)
  have hDI : Integrable D σ := (integrable_const (1 : ℝ)).mono' hDM.aestronglyMeasurable
    (ae_of_all _ (fun s => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hDB s).1] using (hDB s).2))
  have hBound (f : X → Y) (hf : f ∈ G) :
      (∫ s, P (A s) ∂σ) ≤ P f + 2*(∫ s, D s ∂σ) := by
    have hu (s : LabeledSample X Y (m+1)) : P (A s) ≤ P f + 2*D s := by
      have h1 := (abs_le.mp (hD s (A s) (hAG s))).1
      have h2 := (abs_le.mp (hD s f hf)).2
      linarith [hErm s f hf]
    have h := integral_mono_of_nonneg (μ := σ) (ae_of_all σ (fun s => (hP (A s)).1))
      ((integrable_const (P f)).add (hDI.const_mul 2)) (ae_of_all σ hu)
    have he : (∫ s, (P f + 2*D s) ∂σ) = P f + 2*(∫ s, D s ∂σ) := calc
      _ = (∫ _ : LabeledSample X Y (m+1), P f ∂σ) + (∫ s, 2*D s ∂σ) :=
        integral_add (integrable_const _) (hDI.const_mul 2)
      _ = _ := by simp only [integral_const_mul,integral_const,probReal_univ,one_smul]
    exact h.trans_eq he
  have hInf : (∫ s, P (A s) ∂σ) - 2*(∫ s, D s ∂σ) ≤ sInf (P '' G) := by
    apply le_csInf (hG.image _)
    rintro _ ⟨f,hf,rfl⟩
    linarith [hBound f hf]
  have hDev : (∫ s, D s ∂σ) ≤ measuredUniformDeviation G (m+1) := by
    unfold measuredUniformDeviation
    refine le_csSup ?_ ?_
    · refine ⟨1,?_⟩
      rintro _ ⟨ν,hν,rfl⟩
      letI : IsProbabilityMeasure ν := hν
      exact (probabilityIntegral_unit (Measure.pi (fun _ : Fin (m+1) => ν)) _
        (fun s => empiricalDeviationSup_unit ν s hG)).2
    · exact ⟨μ,hμ,rfl⟩
  have hEqual := measuredUniformDeviation_eq_lossCore hGH hG
    (fun f hf => booleanLoss_measurable (hMeas f (hGH hf))) hCore (n := m+1) (by omega)
  have hRate := (measuredUniformDeviation_logFree_two_sided_pointwiseMeasurable hg
    (n := m+1) (by omega) hGraph (fun f hf => booleanLoss_measurable (hMeas f hf))
    ⟨G,hGH,hCount,hCore⟩).2
  rw [← hEqual] at hDev
  unfold measuredAgnosticExcess
  rw [measuredExpected_eq_train_test A hA μ,← populationInf_eq_pointwise_core hGH hG
    (fun f hf => hMeas f (hGH hf)) hCore μ]
  change (∫ s, P (A s) ∂σ) - sInf (P '' G) ≤ _
  have hb := hDev.trans hRate
  linarith [hInf]

end LeanPapers.DirectSums.Risk
