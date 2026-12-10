import LeanPapers.DirectSums.Risk.FinitePriorTensorization

/-! Fixed-marginal targetwise minimax tensorization under the finite-prior identity. -/

open MeasureTheory
open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk.FinitePrior

variable {Θ Z O Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSingletonClass Y]

def targetAccuracy (μ : Measure Z) (obs : Z → Θ → O) (label : Z → Θ → Y)
    (K : Z → O → Measure Y) (t : Θ) : ℝ :=
  ∫ z, (K z (obs z t)).real {label z t} ∂μ

def achievable (μ : Measure Z) (obs : Z → Θ → O) (label : Z → Θ → Y) : Set ℝ :=
  {a | ∃ K, Admissible μ obs label K ∧ ∀ t, a ≤ targetAccuracy μ obs label K t}

def targetwiseMinimaxAccuracy (μ : Measure Z) (obs : Z → Θ → O) (label : Z → Θ → Y) : ℝ :=
  sSup (achievable μ obs label)

def targetwiseMinimaxRisk (μ : Measure Z) (obs : Z → Θ → O) (label : Z → Θ → Y) : ℝ :=
  1-targetwiseMinimaxAccuracy μ obs label

omit [MeasurableSingletonClass Y] in
private theorem targetAccuracy_nonneg (μ : Measure Z) (obs : Z → Θ → O) (label : Z → Θ → Y)
    (K : Z → O → Measure Y) (t : Θ) :
    0 ≤ targetAccuracy μ obs label K t := integral_nonneg (fun _ => measureReal_nonneg)

omit [MeasurableSingletonClass Y] in
theorem targetAccuracy_le_one (μ : Measure Z) [IsProbabilityMeasure μ]
    {obs : Z → Θ → O} {label : Z → Θ → Y} {K : Z → O → Measure Y}
    (hK : Admissible μ obs label K) (t : Θ) :
    targetAccuracy μ obs label K t ≤ 1 := by
  have hu : ∀ z, (K z (obs z t)).real {label z t} ≤ 1 := fun z => by
    letI := hK.1 z (obs z t)
    exact measureReal_le_one
  simpa only [targetAccuracy,integral_const,probReal_univ,one_smul] using
    integral_mono_of_nonneg (μ := μ) (ae_of_all μ (fun _ => measureReal_nonneg))
      (integrable_const (1:ℝ)) (ae_of_all μ hu)

variable [Nonempty Θ]

theorem zero_achievable (μ : Measure Z) (obs : Z → Θ → O) {label : Z → Θ → Y}
    (he : MeasurableAgreement label) : 0 ∈ achievable μ obs label := by
  let t : Θ := Classical.choice ‹Nonempty Θ›
  let K (z : Z) (_ : O) := Measure.dirac (label z t)
  refine ⟨K,⟨fun _ _ => inferInstance,fun i => ?_⟩,fun i => targetAccuracy_nonneg _ _ _ _ i⟩
  change AEStronglyMeasurable (fun z => (Measure.dirac (label z t)).real {label z i}) μ
  simp_rw [dirac_real_singleton]
  exact (Measurable.ite (he t i) measurable_const measurable_const).aestronglyMeasurable

omit [MeasurableSingletonClass Y] in
theorem achievable_bdd (μ : Measure Z) [IsProbabilityMeasure μ]
    (obs : Z → Θ → O) (label : Z → Θ → Y) : BddAbove (achievable μ obs label) := by
  refine ⟨1,?_⟩
  rintro a ⟨K,hK,hR⟩
  exact (hR (Classical.choice ‹Nonempty Θ›)).trans (targetAccuracy_le_one μ hK _)

/-- Bayes accuracies for all finite target lists and finite priors. Lists may
repeat targets, which does not change the finite-prior range. -/
def finitePriorValues (μ : Measure Z) (obs : Z → Θ → O) (label : Z → Θ → Y) : Set ℝ :=
  {b | ∃ (m : ℕ) (t : Fin (m+1) → Θ) (π : Law (Fin (m+1))),
    b = ∫ z, value π (fun z i => obs z (t i)) (fun z i => label z (t i)) z ∂μ}

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
theorem finitePriorValues_nonempty (μ : Measure Z) (obs : Z → Θ → O)
    (label : Z → Θ → Y) : (finitePriorValues μ obs label).Nonempty :=
  ⟨_,0,fun _ => Classical.choice ‹Nonempty Θ›,Law.point 0,rfl⟩

omit [Nonempty Θ] [MeasurableSpace Y] [MeasurableSingletonClass Y] in
theorem finitePriorValues_bddBelow (μ : Measure Z) (obs : Z → Θ → O) (label : Z → Θ → Y) :
    BddBelow (finitePriorValues μ obs label) := by
  refine ⟨0,?_⟩
  rintro _ ⟨m,t,π,rfl⟩
  exact integral_nonneg (fun z => (value_nonneg_le_one π _ _ z).1)

theorem targetwiseMinimaxAccuracy_le_sInf_finitePriorValues (μ : Measure Z) [IsProbabilityMeasure μ]
    {obs : Z → Θ → O} {label : Z → Θ → Y}
    (hObs : MeasurableAgreement obs) (hLabel : MeasurableAgreement label) :
    targetwiseMinimaxAccuracy μ obs label ≤ sInf (finitePriorValues μ obs label) := by
  apply le_csInf (finitePriorValues_nonempty μ obs label)
  rintro _ ⟨m,t,π,rfl⟩
  apply csSup_le ⟨0,zero_achievable μ obs hLabel⟩
  rintro a ⟨K,hK,hR⟩
  have h := (π.expect_const a).symm.le.trans (π.expect_mono (fun i => hR (t i)))
  exact h.trans (averagedAccuracy_le_integral_value π (fun i j => hObs (t i) (t j))
    (fun i j => hLabel (t i) (t j)) ⟨hK.1,fun i => hK.2 (t i)⟩)

omit [Nonempty Θ] in
theorem productAgreement (r : ℕ) {A : Type*} {f : Z → Θ → A} (h : MeasurableAgreement f) :
    MeasurableAgreement (productPath r f) := by
  intro t u
  rw [show {z | productPath r f z t = productPath r f z u} =
      ⋂ i : Fin r, (fun z : Fin r → Z => z i) ⁻¹' {z | f z (t i) = f z (u i)} from by
    ext z
    simp [productPath,funext_iff]]
  exact MeasurableSet.iInter (fun i => (h (t i) (u i)).preimage (measurable_pi_apply i))

private def independentRule (r : ℕ) (K : Z → O → Measure Y)
    (z : Fin r → Z) (o : Fin r → O) : Measure (Fin r → Y) :=
  Measure.pi (fun i => K (z i) (o i))

omit [MeasurableSpace Z] [MeasurableSingletonClass Y] in
private theorem independentRule_mass (r : ℕ) (K : Z → O → Measure Y)
    (hK : ∀ z o, IsProbabilityMeasure (K z o))
    (z : Fin r → Z) (o : Fin r → O) (y : Fin r → Y) :
    (independentRule r K z o).real {y} = ∏ i, (K (z i) (o i)).real {y i} := by
  letI (i : Fin r) : IsProbabilityMeasure (K (z i) (o i)) := hK _ _
  simp only [independentRule,measureReal_def,Measure.pi_singleton,ENNReal.toReal_prod]

omit [Nonempty Θ] [MeasurableSingletonClass Y] in
private theorem independentRule_admissible (r : ℕ) (μ : Measure Z) [IsProbabilityMeasure μ]
    {obs : Z → Θ → O} {label : Z → Θ → Y} {K : Z → O → Measure Y}
    (hK : Admissible μ obs label K) :
    Admissible (Measure.pi (fun _ : Fin r => μ)) (productPath r obs) (productPath r label)
      (independentRule r K) := by
  refine ⟨fun z o => ?_,fun t => ?_⟩
  · letI (i : Fin r) : IsProbabilityMeasure (K (z i) (o i)) := hK.1 _ _
    change IsProbabilityMeasure (Measure.pi (fun i : Fin r => K (z i) (o i)))
    exact inferInstance
  · simp_rw [independentRule_mass r K hK.1]
    let f (i : Fin r) (z : Fin r → Z) := (K (z i) (obs (z i) (t i))).real {label (z i) (t i)}
    have hf (i : Fin r) : AEStronglyMeasurable (f i) (Measure.pi (fun _ : Fin r => μ)) :=
      (hK.2 (t i)).comp_quasiMeasurePreserving
        (measurePreserving_eval (fun _ : Fin r => μ) i).quasiMeasurePreserving
    have he : (fun z : Fin r → Z => ∏ i, f i z) = ∏ i, f i := by
      funext z
      rw [Finset.prod_apply]
    change AEStronglyMeasurable (fun z : Fin r → Z => ∏ i, f i z) _
    rw [he]
    exact Finset.aestronglyMeasurable_prod Finset.univ (fun i _ => hf i)

omit [Nonempty Θ] [MeasurableSingletonClass Y] in
private theorem independentRule_accuracy (r : ℕ) (μ : Measure Z) [IsProbabilityMeasure μ]
    (obs : Z → Θ → O) (label : Z → Θ → Y) (K : Z → O → Measure Y)
    (hK : ∀ z o, IsProbabilityMeasure (K z o)) (t : Fin r → Θ) :
    targetAccuracy (Measure.pi (fun _ : Fin r => μ)) (productPath r obs) (productPath r label)
      (independentRule r K) t = ∏ i, targetAccuracy μ obs label K (t i) := by
  simp only [targetAccuracy,independentRule_mass r K hK]
  exact integral_fintype_prod_eq_prod (fun i z => (K z (obs z (t i))).real {label z (t i)})

theorem unit_pow_gap (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (r : ℕ) :
    b^r-a^r ≤ (r : ℝ)*(b-a) := by
  have h := abs_pow_sub_pow_le (a := b) (b := a) (n := r)
  rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ha hab r)),
    abs_of_nonneg (sub_nonneg.mpr hab),abs_of_nonneg (ha.trans hab),abs_of_nonneg ha,max_eq_left hab] at h
  refine h.trans ?_
  calc
    _ ≤ (b-a)*(r : ℝ)*1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ (ha.trans hab) hb)
        (mul_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg _))
    _ = _ := by ring

set_option maxHeartbeats 900000 in
/-- The conditional assertion of Proposition A.2 for targetwise measurable
probability rules. The single-task finite-prior identity is the premise. -/
theorem targetwiseMinimaxRisk_power_of_finite_prior_identity (r : ℕ)
    (μ : Measure Z) [IsProbabilityMeasure μ] {obs : Z → Θ → O} {label : Z → Θ → Y}
    (hObs : MeasurableAgreement obs) (hLabel : MeasurableAgreement label)
    (hPrior : targetwiseMinimaxAccuracy μ obs label = sInf (finitePriorValues μ obs label)) :
    targetwiseMinimaxRisk (Measure.pi (fun _ : Fin r => μ)) (productPath r obs) (productPath r label) =
      1-(1-targetwiseMinimaxRisk μ obs label)^r := by
  let P := Measure.pi (fun _ : Fin r => μ)
  let v := targetwiseMinimaxAccuracy μ obs label
  let w := targetwiseMinimaxAccuracy P (productPath r obs) (productPath r label)
  have hV := achievable_bdd μ obs label
  have hW := achievable_bdd P (productPath r obs) (productPath r label)
  have hV0 := zero_achievable μ obs hLabel
  have hW0 := zero_achievable P (productPath r obs) (productAgreement r hLabel)
  have hv₀ : 0 ≤ v := le_csSup hV hV0
  have hv₁ : v ≤ 1 := csSup_le ⟨0,hV0⟩ (fun a ⟨K,hK,hR⟩ =>
    (hR (Classical.choice ‹Nonempty Θ›)).trans (targetAccuracy_le_one μ hK _))
  have hr : 0 < (r : ℝ)+1 := by positivity
  have hOpt : w = v^r := by
    apply le_antisymm
    · by_contra! hbig
      let δ := (w-v^r)/((r : ℝ)+1)
      have hδ : 0 < δ := div_pos (sub_pos.mpr hbig) hr
      have hinf : sInf (finitePriorValues μ obs label) < v+δ := by
        rw [← hPrior]
        exact lt_add_of_pos_right v hδ
      obtain ⟨_,⟨m,t,π,rfl⟩,hb⟩ :=
        exists_lt_of_csInf_lt (finitePriorValues_nonempty μ obs label) hinf
      let obs' (z : Z) (i : Fin (m+1)) := obs z (t i)
      let lab' (z : Z) (i : Fin (m+1)) := label z (t i)
      let b := ∫ z, value π obs' lab' z ∂μ
      change b < v+δ at hb
      have ho : MeasurableAgreement obs' := fun i j => hObs (t i) (t j)
      have hl : MeasurableAgreement lab' := fun i j => hLabel (t i) (t j)
      have hvb : v ≤ b := by
        apply csSup_le ⟨0,hV0⟩
        rintro a ⟨K,hK,hR⟩
        exact ((π.expect_const a).symm.le.trans
          (π.expect_mono (fun i => hR (t i)))).trans
          (averagedAccuracy_le_integral_value π ho hl ⟨hK.1,fun i => hK.2 (t i)⟩)
      have hb1 : b ≤ 1 := by
        simpa only [integral_const,probReal_univ,one_smul] using
          (integral_mono_of_nonneg (μ := μ)
            (ae_of_all μ (fun z => (value_nonneg_le_one π obs' lab' z).1))
            (integrable_const (1 : ℝ))
            (ae_of_all μ (fun z => (value_nonneg_le_one π obs' lab' z).2)))
      have hw : w ≤ b^r := by
        apply csSup_le ⟨0,hW0⟩
        rintro a ⟨K,hK,hR⟩
        let p := Law.pi (fun _ : Fin r => π)
        have ha : a ≤ averagedAccuracy P p (productPath r obs') (productPath r lab') K :=
          (p.expect_const a).symm.le.trans (p.expect_mono (fun s => hR (fun i => t (s i))))
        exact ha.trans ((finite_prior_tensorization_targetwise r μ π ho hl).1 K
          ⟨hK.1,fun s => hK.2 (fun i => t (s i))⟩)
      have hGap := unit_pow_gap v b hv₀ hvb hb1 r
      have hδeq : δ*((r : ℝ)+1) = w-v^r := div_mul_cancel₀ _ hr.ne'
      have hErr := mul_le_mul_of_nonneg_left (show b-v ≤ δ by linarith) (show 0 ≤ (r : ℝ) by positivity)
      nlinarith
    · by_contra! hsmall
      let δ := (v^r-w)/((r : ℝ)+1)
      have hδ : 0 < δ := div_pos (sub_pos.mpr hsmall) hr
      have hlt : v-δ < sSup (achievable μ obs label) := sub_lt_self v hδ
      obtain ⟨a,⟨K,hK,hR⟩,ha⟩ := exists_lt_of_lt_csSup ⟨0,hV0⟩ hlt
      let b := max 0 a
      have hb0 : 0 ≤ b := le_max_left _ _
      have hb (t : Θ) : b ≤ targetAccuracy μ obs label K t :=
        max_le (targetAccuracy_nonneg _ _ _ _ _) (hR t)
      have hbv : b ≤ v := le_csSup hV ⟨K,hK,hb⟩
      have hw : b^r ≤ w := by
        apply le_csSup hW
        refine ⟨independentRule r K,independentRule_admissible r μ hK,fun s => ?_⟩
        rw [independentRule_accuracy r μ obs label K hK.1 s]
        simpa using (Finset.prod_le_prod (s := (Finset.univ : Finset (Fin r)))
          (f := fun _ => b) (g := fun i => targetAccuracy μ obs label K (s i))
          (fun _ _ => hb0) (fun i _ => hb (s i)))
      have hGap := unit_pow_gap b v hb0 hbv hv₁ r
      have hδeq : δ*((r : ℝ)+1) = v^r-w := div_mul_cancel₀ _ hr.ne'
      have haB : a ≤ b := le_max_right _ _
      have hErr := mul_le_mul_of_nonneg_left (show v-b ≤ δ by linarith) (show 0 ≤ (r : ℝ) by positivity)
      nlinarith
  change 1-w = 1-(1-(1-v))^r
  rw [hOpt]
  ring

end LeanPapers.DirectSums.Risk.FinitePrior
