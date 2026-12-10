import LeanPapers.DirectSums.Risk.BorelAsymptoticSeparation

/-! Rational-cut descriptions of the exact targetwise deterministic risk. -/

namespace LeanPapers.DirectSums.Risk.FinitePrior

open MeasureTheory Set CountablySupported Filter
open scoped Classical

noncomputable section

variable {I S X A Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- Test inputs correctly labelled by a fixed deterministic rule after one
training observation, for one fixed target. -/
def decisionSuccessSection (obs : S × X → I → A) (label : S × X → I → Y)
    (d : S × X → A → Y) (t : I) (s : S) : Set X :=
  {x | d (s,x) (obs (s,x) t) = label (s,x) t}

omit [MeasurableSpace S] [MeasurableSpace X] in
private theorem decisionSection_indicator (obs : S × X → I → A) (label : S × X → I → Y)
    (d : S × X → A → Y) (t : I) (s : S) :
    (fun x => (diracRule d (s,x) (obs (s,x) t)).real {label (s,x) t}) =
      (decisionSuccessSection obs label d t s).indicator (fun _ => (1:ℝ)) := by
  funext x
  simp only [diracRule,dirac_real_singleton,indicator,decisionSuccessSection,mem_setOf_eq]

private theorem decisionSection_inner (μ : Measure S) (D : Measure X)
    (obs : S × X → I → A) (label : S × X → I → Y) (d : S × X → A → Y) (t : I)
    (hSections : ∀ᵐ s ∂μ, NullMeasurableSet (decisionSuccessSection obs label d t s) D) :
    (fun s => ∫ x, (diracRule d (s,x) (obs (s,x) t)).real {label (s,x) t} ∂D) =ᵐ[μ]
      (fun s => D.real (decisionSuccessSection obs label d t s)) := by
  filter_upwards [hSections] with s hs
  rw [decisionSection_indicator,integral_indicator₀ hs]
  simp [integral_const,measureReal_def]

/-- Targetwise admissibility uses only completed measurability of the test
agreement sections and of their probabilities as functions of training. -/
theorem diracRule_iteratedAdmissible_iff_sections (μ : Measure S) (D : Measure X)
    (obs : S × X → I → A) (label : S × X → I → Y) (d : S × X → A → Y) :
    IteratedAdmissible μ D obs label (diracRule d) ↔ ∀ t,
      (∀ᵐ s ∂μ, NullMeasurableSet (decisionSuccessSection obs label d t s) D) ∧
      AEMeasurable (fun s => D.real (decisionSuccessSection obs label d t s)) μ := by
  have hRows (t : I) (s : S) :
      AEStronglyMeasurable (fun x => (diracRule d (s,x) (obs (s,x) t)).real {label (s,x) t}) D ↔
        NullMeasurableSet (decisionSuccessSection obs label d t s) D := by
    rw [decisionSection_indicator,aestronglyMeasurable_iff_aemeasurable]
    exact aemeasurable_indicator_const_iff (1:ℝ)
  constructor
  · rintro ⟨_,h⟩ t
    have hNull := (h t).1.mono fun s hs => (hRows t s).mp hs
    exact ⟨hNull,((h t).2.congr (decisionSection_inner μ D obs label d t hNull)).aemeasurable⟩
  · intro h
    refine ⟨fun _ _ => inferInstance,fun t => ?_⟩
    obtain ⟨hNull,hProb⟩ := h t
    exact ⟨hNull.mono (fun s hs => (hRows t s).mpr hs),
      hProb.aestronglyMeasurable.congr (decisionSection_inner μ D obs label d t hNull).symm⟩

/-- For admissible deterministic rules, the outer integration can be done
directly over probabilities of correct test sections. -/
theorem diracRule_iteratedAccuracy_eq_sectionMeasure (μ : Measure S) (D : Measure X)
    (obs : S × X → I → A) (label : S × X → I → Y) (d : S × X → A → Y)
    (hd : IteratedAdmissible μ D obs label (diracRule d)) (t : I) :
    iteratedAccuracy μ D obs label (diracRule d) t = ∫ s, D.real (decisionSuccessSection obs label d t s) ∂μ :=
  integral_congr_ae (decisionSection_inner μ D obs label d t
    ((diracRule_iteratedAdmissible_iff_sections μ D obs label d).mp hd t).1)

/-- A single admissible rule gives a strict rational upper bound on minimax
risk, with a uniform margin over targets. -/
def IteratedRiskUpperCut (μ : Measure S) (D : Measure X)
    (obs : S × X → I → A) (label : S × X → I → Y) (u : ℚ) : Prop :=
  ∃ q : ℚ, q < u ∧ ∃ d : S × X → A → Y,
    IteratedAdmissible μ D obs label (diracRule d) ∧
      ∀ t, 1 - iteratedAccuracy μ D obs label (diracRule d) t ≤ (q : ℝ)

/-- Every admissible rule has a target witnessing a rational lower bound. -/
def IteratedRiskLowerCut (μ : Measure S) (D : Measure X)
    (obs : S × X → I → A) (label : S × X → I → Y) (l : ℚ) : Prop :=
  ∃ q : ℚ, l < q ∧ ∀ d : S × X → A → Y,
    IteratedAdmissible μ D obs label (diracRule d) →
      ∃ t, (q : ℝ) < 1 - iteratedAccuracy μ D obs label (diracRule d) t

variable [Nonempty I]

theorem iteratedRiskUpperCut_iff (μ : Measure S) (D : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure D]
    (obs : S × X → I → A) {label : S × X → I → Y} (hL : MeasurableAgreement label) (u : ℚ) :
    IteratedRiskUpperCut μ D obs label u ↔ deterministicIteratedRisk μ D obs label < (u : ℝ) := by
  let achievable := deterministicIteratedAchievable μ D obs label
  have hne : achievable.Nonempty := ⟨0,zero_deterministicIteratedAchievable μ D obs hL⟩
  have hb : BddAbove achievable := deterministicIteratedAchievable_bdd μ D obs label
  constructor
  · rintro ⟨q,hq,d,hd,hErr⟩
    have hMem : 1-(q:ℝ) ∈ achievable := ⟨d,hd,fun t => by linarith [hErr t]⟩
    have hLe := le_csSup hb hMem
    have hq' : (q:ℝ) < (u:ℝ) := by exact_mod_cast hq
    change 1 - sSup achievable < (u:ℝ)
    linarith
  · intro h
    obtain ⟨q,hlo,hhi⟩ := exists_rat_btwn h
    have hBound : 1-(q:ℝ) < sSup achievable := by
      change 1-sSup achievable < (q:ℝ) at hlo
      linarith
    obtain ⟨a,⟨d,hd,hAcc⟩,ha⟩ := exists_lt_of_lt_csSup hne hBound
    refine ⟨q,by exact_mod_cast hhi,d,hd,fun t => ?_⟩
    linarith [hAcc t]

theorem iteratedRiskLowerCut_iff (μ : Measure S) (D : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure D]
    (obs : S × X → I → A) {label : S × X → I → Y} (hL : MeasurableAgreement label) (l : ℚ) :
    IteratedRiskLowerCut μ D obs label l ↔ (l : ℝ) < deterministicIteratedRisk μ D obs label := by
  let achievable := deterministicIteratedAchievable μ D obs label
  have hne : achievable.Nonempty := ⟨0,zero_deterministicIteratedAchievable μ D obs hL⟩
  have hb : BddAbove achievable := deterministicIteratedAchievable_bdd μ D obs label
  constructor
  · rintro ⟨q,hq,hWitness⟩
    have hBound : sSup achievable ≤ 1-(q:ℝ) := by
      apply csSup_le hne
      rintro a ⟨d,hd,hAcc⟩
      obtain ⟨t,hErr⟩ := hWitness d hd
      linarith [hAcc t]
    have hq' : (l:ℝ) < (q:ℝ) := by exact_mod_cast hq
    change (l:ℝ) < 1-sSup achievable
    linarith
  · intro h
    obtain ⟨q,hlo,hhi⟩ := exists_rat_btwn h
    refine ⟨q,by exact_mod_cast hlo,fun d hd => ?_⟩
    by_contra! hAll
    have hMem : 1-(q:ℝ) ∈ achievable := ⟨d,hd,fun t => by linarith [hAll t]⟩
    have hLe := le_csSup hb hMem
    change (q:ℝ) < 1-sSup achievable at hhi
    linarith

omit [MeasurableSingletonClass Y] in
theorem deterministicIteratedRisk_nonneg_of_rule (μ : Measure S) (D : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure D] (obs : S × X → I → A)
    (label : S × X → I → Y) (h : (deterministicIteratedAchievable μ D obs label).Nonempty) :
    0 ≤ deterministicIteratedRisk μ D obs label := by
  apply sub_nonneg.mpr
  apply csSup_le h
  rintro a ⟨d,hd,hAcc⟩
  let t := Classical.choice ‹Nonempty I›
  exact (hAcc t).trans (iteratedAccuracy_unit μ D hd.1 t).2

end
end LeanPapers.DirectSums.Risk.FinitePrior

namespace LeanPapers.DirectSums.Risk

open MeasureTheory Set Filter FinitePrior CountablySupported

noncomputable section

private theorem strict_risk_gap_exists_rational (p q α : ℝ) (hα : 0 < α) (r : ℕ)
    (h : p < α*min 1 ((r:ℝ)*q)) :
    ∃ u l : ℚ, p < (u:ℝ) ∧ (l:ℝ) < q ∧ (u:ℝ) < α*min 1 ((r:ℝ)*(l:ℝ)) := by
  obtain ⟨u,hu,hcut⟩ := exists_rat_btwn h
  by_cases hz : r = 0
  · obtain ⟨l,_,hl⟩ := exists_rat_btwn (sub_lt_self q zero_lt_one)
    refine ⟨u,l,hu,hl,?_⟩
    simpa only [hz,Nat.cast_zero,zero_mul] using hcut
  have hR : 0 < (r:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hPos : 0 < α*(r:ℝ) := mul_pos hα hR
  have hLeft : (u:ℝ) < α := hcut.trans_le (mul_le_of_le_one_right hα.le (min_le_left _ _))
  have hRight : (u:ℝ) < α*((r:ℝ)*q) :=
    hcut.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) hα.le)
  have hDiv : (u:ℝ)/(α*(r:ℝ)) < q := (div_lt_iff₀ hPos).mpr (by simpa only [mul_assoc,mul_comm q] using hRight)
  obtain ⟨l,hlo,hl⟩ := exists_rat_btwn hDiv
  refine ⟨u,l,hu,hl,?_⟩
  rw [mul_min_of_nonneg _ _ hα.le,mul_one]
  refine lt_min hLeft ?_
  have he := (div_lt_iff₀ hPos).mp hlo
  calc (u:ℝ) < (l:ℝ) * (α * (r:ℝ)) := he
    _ = α * ((r:ℝ) * (l:ℝ)) := by ring

variable {I X Y : Type*} [Nonempty I] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- The asymptotic comparison can be stated using only strict rational cuts
obtained from individual admissible rules and their witnesses. -/
def IidRuleCutSeparation (D : Measure X) (h : I → X → Y) (r : ℕ → ℕ) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ u l : ℚ,
    IteratedRiskUpperCut (Measure.pi (fun _ : Fin (n+1) => Measure.pi (fun _ : Fin (r n) => D)))
      (Measure.pi (fun _ : Fin (r n) => D))
      (splitTraining (productConcept (r n) h)) (splitTest (productConcept (r n) h)) u ∧
    IteratedRiskLowerCut (Measure.pi (fun _ : Fin (n+1) => D)) D (splitTraining h) (splitTest h) l ∧
    u < ε * min 1 ((r n:ℚ)*l)

theorem iidAsymptoticSeparation_iff_ruleCuts (D : Measure X) [IsProbabilityMeasure D]
    (h : I → X → Y) (hEq : ∀ t t', MeasurableSet {x | h t x = h t' x}) (r : ℕ → ℕ) :
    IidAsymptoticSeparation D h r ↔ IidRuleCutSeparation D h r := by
  have hSingle (n : ℕ) : MeasurableAgreement (splitTest (n := n+1) h) :=
    fun t t' => (hEq t t').preimage measurable_snd
  have hProd (n : ℕ) : MeasurableAgreement (splitTest (n := n+1) (productConcept (r n) h)) := by
    intro t t'
    have he : {x | productConcept (r n) h t x = productConcept (r n) h t' x} =
        ⋂ i : Fin (r n), (fun x => x i) ⁻¹' {x | h (t i) x = h (t' i) x} := by
      ext x
      simp only [mem_setOf_eq,mem_iInter,mem_preimage]
      exact funext_iff
    exact (he ▸ (MeasurableSet.iInter fun i => (hEq (t i) (t' i)).preimage (measurable_pi_apply i))).preimage measurable_snd
  have hUpper (n : ℕ) (u : ℚ) := iteratedRiskUpperCut_iff
    (Measure.pi (fun _ : Fin (n+1) => Measure.pi (fun _ : Fin (r n) => D)))
    (Measure.pi (fun _ : Fin (r n) => D)) (splitTraining (productConcept (r n) h)) (hProd n) u
  have hLower (n : ℕ) (l : ℚ) := iteratedRiskLowerCut_iff
    (Measure.pi (fun _ : Fin (n+1) => D)) D (splitTraining h) (hSingle n) l
  constructor
  · intro hSep ε hε
    have hε' : (0:ℝ) < (ε:ℝ) := by exact_mod_cast hε
    filter_upwards [hSep (ε:ℝ) hε'] with n hn
    obtain ⟨u,l,hu,hl,hStrict⟩ := strict_risk_gap_exists_rational _ _ (ε:ℝ) hε' (r n) hn
    have hRat : u < ε * min 1 ((r n:ℚ)*l) := by
      apply (Rat.cast_lt (K := ℝ)).mp
      simpa only [Rat.cast_mul,Rat.cast_min,Rat.cast_one,Rat.cast_natCast] using hStrict
    exact ⟨u,l,(hUpper n u).mpr hu,(hLower n l).mpr hl,hRat⟩
  · intro hCuts ε hε
    obtain ⟨δ,hδ,hδε⟩ := exists_rat_btwn hε
    filter_upwards [hCuts δ (by exact_mod_cast hδ)] with n hn
    obtain ⟨u,l,hu,hl,hRat⟩ := hn
    have hStrict : (u:ℝ) < (δ:ℝ) * min 1 ((r n:ℝ)*(l:ℝ)) := by
      simpa only [Rat.cast_mul,Rat.cast_min,Rat.cast_one,Rat.cast_natCast] using (Rat.cast_lt (K := ℝ)).mpr hRat
    have hUpperRisk := (hUpper n u).mp hu
    have hRiskNonneg : 0 ≤ iidDeterministicIteratedProductRisk D h (r n) (n+1) :=
      deterministicIteratedRisk_nonneg_of_rule _ _ _ _ ⟨0,zero_deterministicIteratedAchievable _ _ _ (hProd n)⟩
    have hCap : 0 ≤ min 1 ((r n:ℝ)*(l:ℝ)) := by
      by_contra! hNeg
      exact (not_lt_of_ge (hRiskNonneg.trans hUpperRisk.le))
        (hStrict.trans_le (mul_nonpos_of_nonneg_of_nonpos hδ.le hNeg.le))
    apply hUpperRisk.trans (hStrict.trans_le ?_)
    exact (mul_le_mul_of_nonneg_right hδε.le hCap).trans (mul_le_mul_of_nonneg_left
      (min_le_min le_rfl (mul_le_mul_of_nonneg_left ((hLower n l).mp hl).le (Nat.cast_nonneg _))) hε.le)

/-- The cut formulation applies to every standard Borel witness of A.4. -/
theorem iidBorelAsymptoticSeparation_iff_ruleCuts {X Y : Type}
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSingletonClass Y]
    (D : Measure X) [IsProbabilityMeasure D] (H : Set {f : X → Y // Measurable f})
    [Nonempty (BorelConcept H)] (r : ℕ → ℕ) :
    let h := fun f : BorelConcept H => f.val.val
    IidAsymptoticSeparation D h r ↔ IidRuleCutSeparation D h r := by
  exact iidAsymptoticSeparation_iff_ruleCuts D _
    measurableSet_borelConcept_eq r

end
end LeanPapers.DirectSums.Risk
