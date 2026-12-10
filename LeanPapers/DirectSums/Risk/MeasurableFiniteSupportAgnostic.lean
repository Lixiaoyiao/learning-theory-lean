import LeanPapers.DirectSums.Risk.EmpiricalLawExtension
import LeanPapers.DirectSums.Risk.FiniteSupportUpper
import LeanPapers.DirectSums.Risk.CountableIIDMeasure

/-! Measurable finite-support agnostic rules extend to all iid measures. -/

open MeasureTheory Set
open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

private def finiteMeasureLaw {Z : Type*} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (m : Measure Z) [IsProbabilityMeasure m] : Law Z where
  mass z := m.real {z}
  mass_nonneg _ := measureReal_nonneg
  sum_mass := by
    have he := integral_fintype (μ := m) (f := fun _ : Z => (1 : ℝ)) (.of_finite)
    simpa only [integral_const,probReal_univ,one_smul,smul_eq_mul,mul_one] using he.symm

private theorem integral_eq_finiteMeasureLaw_expect {Z : Type*} [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (m : Measure Z) [IsProbabilityMeasure m] (f : Z → ℝ) :
    (∫ x, f x ∂m) = (finiteMeasureLaw m).expect f := by
  rw [integral_fintype .of_finite]
  rfl

private theorem integral_pi_eq_finiteMeasureLaw_expect {Z : Type*} [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (m : Measure Z) [IsProbabilityMeasure m] (n : ℕ) (f : (Fin n → Z) → ℝ) :
    (∫ x, f x ∂Measure.pi (fun _ : Fin n => m)) = (Law.pi (fun _ : Fin n => finiteMeasureLaw m)).expect f := by
  rw [integral_fintype .of_finite]
  simp only [Law.expect,measureReal_def,Measure.pi_singleton,ENNReal.toReal_prod, Law.pi,
    finiteMeasureLaw,smul_eq_mul]

private theorem finiteAtomLaw_representation {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    [MeasurableEq Y] {n : ℕ} (A : Learner X Y n)
    (hA : Measurable (fun sx : LabeledSample X Y n × X => A sx.1 sx.2))
    (ν : Measure (X × Y)) [IsProbabilityMeasure ν]
    (hSupp : ∃ S : Set (X × Y), S.Finite ∧ ν Sᶜ = 0) :
    ∃ p : FiniteAtomLaw (X × Y),
      p.expectedLoss A =
        (∫ s : Fin (n+1) → X×Y, error (A (Fin.tail s) (s 0).1) (s 0).2 ∂Measure.pi (fun _ => ν)) ∧
      ∀ f : X → Y, Measurable f → p.populationLoss f = ∫ z, error (f z.1) z.2 ∂ν := by
  obtain ⟨S,hS,hNull⟩ := hSupp
  let T := hS.toFinset
  have hT : (↑T : Set (X × Y)) = S := hS.coe_toFinset
  let coe : ↥T → X × Y := Subtype.val
  let m : Measure ↥T := ν.comap coe
  have hEmb : MeasurableEmbedding coe :=
    ⟨Subtype.val_injective,measurable_subtype_coe,fun s _ => ((Set.toFinite s).image coe).measurableSet⟩
  have hRange : Set.range coe = S := by
    rw [← hT]
    ext z
    exact ⟨fun ⟨q,hq⟩ => hq ▸ q.property,fun hz => ⟨⟨z,hz⟩,rfl⟩⟩
  have hMap : m.map coe = ν := by
    rw [show m.map coe = ν.restrict (Set.range coe) from hEmb.map_comap ν,hRange]
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    exact hNull
  letI : IsProbabilityMeasure (m.map coe) := hMap.symm ▸ inferInstance
  letI : IsProbabilityMeasure m := Measure.isProbabilityMeasure_of_map coe
  have hVal : MeasurePreserving coe m ν := ⟨measurable_subtype_coe,hMap⟩
  let p : FiniteAtomLaw (X × Y) := ⟨T,finiteMeasureLaw m⟩
  refine ⟨p,?_,fun f hf => ?_⟩
  · let g (s : Fin (n+1) → X × Y) := error (A (Fin.tail s) (s 0).1) (s 0).2
    have hh : Measurable (fun s : Fin (n+1) → X×Y => (Fin.tail s,(s 0).1)) :=
      (measurable_pi_iff.mpr (fun i => measurable_pi_apply i.succ)).prodMk
        (measurable_fst.comp (measurable_pi_apply 0))
    have hg : Measurable g := Measurable.ite
      (measurableSet_eq_fun (hA.comp hh) (measurable_snd.comp (measurable_pi_apply 0)))
      measurable_const measurable_const
    let l (s : Fin (n+1) → ↥T) := g (coe ∘ s)
    have hMP := measurePreserving_pi (fun _ : Fin (n+1) => m) (fun _ => ν) (fun _ => hVal)
    have he : (∫ s, l s ∂Measure.pi (fun _ : Fin (n+1) => m)) =
        (∫ s, g s ∂Measure.pi (fun _ : Fin (n+1) => ν)) := by
      change (∫ s, g (fun i => coe (s i)) ∂Measure.pi (fun _ : Fin (n+1) => m)) = _
      rw [← integral_map hMP.measurable.aemeasurable hg.aestronglyMeasurable,hMP.map_eq]
    change p.expectedLoss A = ∫ s, g s ∂Measure.pi (fun _ : Fin (n+1) => ν)
    rw [← he]
    rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => m) 0).symm).integral_comp']
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Equiv.coe_fn_mk,Fin.insertNth_zero']
    let J (q : ↥T × (Fin n → ↥T)) := error (A (coe ∘ q.2) (coe q.1).1) (coe q.1).2
    have hChange : (fun q : ↥T × (Fin n → ↥T) => l (Fin.cons q.1 q.2)) = J := by
      funext q
      have ht : Fin.tail (coe ∘ Fin.cons q.1 q.2) = coe ∘ q.2 := by
        funext i
        simp [Fin.tail]
      simp only [l,g,J,ht,Function.comp_apply,Fin.cons_zero]
    rw [hChange,integral_prod_symm J (.of_finite)]
    change (Law.pi (fun _ : Fin n => finiteMeasureLaw m)).expect
      (fun s => (finiteMeasureLaw m).expect (fun z => J (z,s))) =
      ∫ s, ∫ z, J (z,s) ∂m ∂Measure.pi (fun _ : Fin n => m)
    simp_rw [integral_eq_finiteMeasureLaw_expect m,integral_pi_eq_finiteMeasureLaw_expect m]
  · have hLoss : Measurable (fun z : X×Y => error (f z.1) z.2) := Measurable.ite
      (measurableSet_eq_fun (hf.comp measurable_fst) measurable_snd) measurable_const measurable_const
    rw [← hMap,integral_map hVal.measurable.aemeasurable hLoss.aestronglyMeasurable]
    exact (integral_eq_finiteMeasureLaw_expect m _).symm

/-- For a fixed jointly measurable rule, the finite-atom and unrestricted
iid excess-risk guarantees have exactly the same upper bound. -/
theorem measuredAgnosticExcess_le_of_finiteAtomLaw {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    [MeasurableEq Y] {H : Set (X → Y)} (hH : H.Nonempty) (hMeas : ∀ f ∈ H, Measurable f)
    {n : ℕ} (A : Learner X Y n)
    (hA : Measurable (fun sx : LabeledSample X Y n × X => A sx.1 sx.2))
    {C : ℝ} (hFinite : ∀ p : FiniteAtomLaw (X × Y), p.agnosticExcess H A ≤ C)
    (μ : Measure (X × Y)) [IsProbabilityMeasure μ] : measuredAgnosticExcess H μ A ≤ C := by
  let l (s : Fin (n+1) → X×Y) := error (A (Fin.tail s) (s 0).1) (s 0).2
  have ht : Measurable (fun s : Fin (n+1) → X×Y => (Fin.tail s,(s 0).1)) :=
    (measurable_pi_iff.mpr (fun i => measurable_pi_apply i.succ)).prodMk
      (measurable_fst.comp (measurable_pi_apply 0))
  have hl : Measurable l := Measurable.ite
    (measurableSet_eq_fun (hA.comp ht) (measurable_snd.comp (measurable_pi_apply 0)))
    measurable_const measurable_const
  have hPop (f : X → Y) (hf : f ∈ H) : Measurable (fun z : X×Y => error (f z.1) z.2) :=
    Measurable.ite (measurableSet_eq_fun ((hMeas f hf).comp measurable_fst) measurable_snd)
      measurable_const measurable_const
  unfold measuredAgnosticExcess
  apply sub_le_iff_le_add'.mpr
  have hInf : (∫ s, l s ∂Measure.pi (fun _ : Fin (n+1) => μ)) - C ≤
      sInf ((fun h : X → Y => ∫ z, error (h z.1) z.2 ∂μ) '' H) := by
    apply le_csInf (hH.image _)
    rintro _ ⟨f,hf,rfl⟩
    apply sub_le_iff_le_add.mpr
    apply iid_integral_le_of_finiteSupport l (fun z => error (f z.1) z.2) hl (hPop f hf)
      (fun _ => ⟨error_nonneg _ _,error_le_one _ _⟩)
      (fun _ => ⟨error_nonneg _ _,error_le_one _ _⟩) C _ μ
    intro ν hν hSupp
    letI : IsProbabilityMeasure ν := hν
    obtain ⟨p,hp,hg⟩ := finiteAtomLaw_representation A hA ν hSupp
    have hC := hFinite p
    unfold FiniteAtomLaw.agnosticExcess at hC
    have hB : BddBelow (p.populationLoss '' H) :=
      ⟨0,by rintro _ ⟨g,_,rfl⟩; exact p.law.expect_nonneg _ (fun _ => error_nonneg _ _)⟩
    have hInfLe := csInf_le hB ⟨f,hf,rfl⟩
    change (∫ s, l s ∂Measure.pi (fun _ : Fin (n+1) => ν)) ≤ _
    rw [← hp,← hg f (hMeas f hf)]
    linarith
  change _ ≤ _ at hInf ⊢
  linarith

/-- The finite-support construction already suffices for the diffuse upper
bound if its common learner can be selected jointly measurably. -/
theorem exists_measurable_agnosticUpper_of_finiteAtomLaw_selector {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    [MeasurableEq Y] {H : Set (X → Y)} (hH : H.Nonempty) (hMeas : ∀ f ∈ H, Measurable f)
    {d v n : ℕ}
    (hSelect : ∃ A : Learner X Y n,
      Measurable (fun sx : LabeledSample X Y n × X => A sx.1 sx.2) ∧
      ∀ p : FiniteAtomLaw (X×Y), p.agnosticExcess H A ≤
        finiteAgnosticUpperConstant*agnosticEnvelope (n : ℝ) (d : ℝ) (v : ℝ)) :
    ∃ A : Learner X Y n, Measurable (fun sx : LabeledSample X Y n × X => A sx.1 sx.2) ∧
      ∀ μ : Measure (X × Y), IsProbabilityMeasure μ → measuredAgnosticExcess H μ A ≤
        finiteAgnosticUpperConstant*agnosticEnvelope (n : ℝ) (d : ℝ) (v : ℝ) := by
  obtain ⟨A,hA,hBound⟩ := hSelect
  exact ⟨A,hA,fun μ hμ => by
    letI : IsProbabilityMeasure μ := hμ
    exact measuredAgnosticExcess_le_of_finiteAtomLaw hH hMeas A hA hBound μ⟩

end LeanPapers.DirectSums.Risk
