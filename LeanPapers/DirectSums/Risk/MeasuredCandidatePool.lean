import LeanPapers.DirectSums.Risk.CandidatePool
import LeanPapers.DirectSums.Risk.DiffuseFiniteClassAgnostic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ConditionalProbability

/-! Conditioning on a finite residual-membership pattern for actual iid observations. -/

open MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators

noncomputable section
namespace LeanPapers.DirectSums.Risk

private theorem cond_pi_rectangle {I Z : Type*} [Fintype I] [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] (S : I → Set Z)
    (hS : ∀ i, MeasurableSet (S i)) (hPos : ∀ i, μ (S i) ≠ 0) :
    cond (Measure.pi (fun _ : I => μ)) (Set.univ.pi S) = Measure.pi (fun i => cond μ (S i)) := by
  haveI (i : I) : IsProbabilityMeasure (cond μ (S i)) := cond_isProbabilityMeasure (hPos i)
  symm
  apply Measure.pi_eq
  intro T hT
  rw [cond_apply (MeasurableSet.univ_pi hS), ← Set.pi_inter_distrib,
    Measure.pi_pi,Measure.pi_pi,
    ENNReal.prod_inv_distrib (s := Finset.univ) (f := fun i => μ (S i))
      (fun i _ j _ _ => Or.inl (hPos i)), ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => (cond_apply (hS i) μ (T i)).symm)

private theorem measurePreserving_subsequence {I J Z : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace Z] (μ : I → Measure Z) [∀ i, IsProbabilityMeasure (μ i)]
    (e : J ↪ I) :
    MeasurePreserving (fun s : I → Z => s ∘ e) (Measure.pi μ)
      (Measure.pi (fun j => μ (e j))) := by
  let S : I → Prop := fun i => i ∈ Set.range e
  letI : DecidablePred S := Classical.decPred S
  letI : Fintype (Subtype S) := Subtype.fintype S
  let d : J ≃ Subtype S := Equiv.ofInjective e e.injective
  let v := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => Z) S
  have hV := measurePreserving_piEquivPiSubtypeProd μ S
  have hF := measurePreserving_fst (μ := Measure.pi fun i : Subtype S => μ i.val)
    (ν := Measure.pi fun i : {i // ¬S i} => μ i.val)
  have hD := measurePreserving_piCongrLeft (fun j : J => μ (e j)) d.symm
  have hSource : (fun i : Subtype S => μ (e (d.symm i))) = fun i => μ i.val := by
    funext i
    exact congrArg (fun a : Subtype S => μ a.val) (d.apply_symm_apply i)
  rw [hSource] at hD
  have hFun : (⇑(MeasurableEquiv.piCongrLeft (fun _ : J => Z) d.symm)) ∘ Prod.fst ∘ v =
      fun s : I → Z => s ∘ e := by
    funext s j
    have hh := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : J => Z) d.symm (v s).1 (d j)
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using hh
  rw [← hFun]
  exact hD.comp (hF.comp hV)

/-- Any subsequence chosen from the positive positions of a fixed membership
pattern has the iid conditional law of the positive event. -/
theorem measurePreserving_residual_subsequence {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] {n k : ℕ} {R : Set Z} (hR : MeasurableSet R)
    (b : Fin n → Bool) (e : SubsequenceIndex n k)
    (hPos : ∀ i, μ (if b i then R else Rᶜ) ≠ 0)
    (hTrue : ∀ i, b (e.val.orderEmbOfFin e.property i) = true) :
    MeasurePreserving (fun s => subsequenceSample s e)
      (cond (Measure.pi (fun _ : Fin n => μ)) (Set.univ.pi (fun i => if b i then R else Rᶜ)))
      (Measure.pi (fun _ : Fin k => cond μ R)) := by
  let S (i : Fin n) : Set Z := if b i then R else Rᶜ
  have hSM (i : Fin n) : MeasurableSet (S i) := by unfold S; split <;> first | exact hR | exact hR.compl
  haveI (i : Fin n) : IsProbabilityMeasure (cond μ (S i)) := cond_isProbabilityMeasure (hPos i)
  rw [cond_pi_rectangle μ S hSM hPos]
  let f := (e.val.orderEmbOfFin e.property).toEmbedding
  have hEq : (fun i => cond μ (S (f i))) = fun _ => cond μ R := by
    funext i
    change cond μ (if b (e.val.orderEmbOfFin e.property i) then R else Rᶜ) = _
    simp [hTrue i]
  rw [← hEq]
  exact measurePreserving_subsequence (fun i => cond μ (S i)) f

/-- Failure event for the full ordered subsequence candidate pool. -/
def subsequenceFailure {Z : Type*} (n k : ℕ) (score : (Fin k → Z) → ℝ) : Set (Fin n → Z) :=
  {s | ∀ e : SubsequenceIndex n k, 1/8 < score (subsequenceSample s e)}

theorem measurableSet_subsequenceFailure {Z : Type*} [MeasurableSpace Z] {n k : ℕ}
    {score : (Fin k → Z) → ℝ} (hScore : Measurable score) :
    MeasurableSet (subsequenceFailure n k score) := by
  have hM (e : SubsequenceIndex n k) : Measurable (fun s => score (subsequenceSample s e)) :=
    hScore.comp (measurable_pi_iff.mpr fun i => measurable_pi_apply (e.val.orderEmbOfFin e.property i))
  have hSet : subsequenceFailure n k score = ⋂ e : SubsequenceIndex n k,
      {s | (1/8 : ℝ) < score (subsequenceSample s e)} := by ext s; simp [subsequenceFailure]
  rw [hSet]
  exact MeasurableSet.iInter (fun e => measurableSet_lt measurable_const (hM e))

/-- The candidate failure probability is bounded by the chance of having
fewer than `k` residual observations plus the conditional score tail. -/
theorem measured_subsequence_failure_le {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    [IsProbabilityMeasure μ] {R : Set Z} (hR : MeasurableSet R) (n k : ℕ)
    (score : (Fin k → Z) → ℝ) (hM : Measurable score) (h0 : ∀ s, 0 ≤ score s)
    (hI : Integrable score (Measure.pi (fun _ : Fin k => cond μ R)))
    (hFit : (∫ s, score s ∂Measure.pi (fun _ : Fin k => cond μ R)) ≤ 1/128) :
    (Measure.pi (fun _ : Fin n => μ)).real (subsequenceFailure n k score) ≤
      (Measure.pi (fun _ : Fin n => μ)).real {s | (Finset.univ.filter fun i => s i ∈ R).card < k} + 1/16 := by
  let Q := Measure.pi (fun _ : Fin n => μ)
  let B := subsequenceFailure n k score
  let mask (s : Fin n → Z) (i : Fin n) := decide (s i ∈ R)
  let S (b : Fin n → Bool) := mask ⁻¹' {b}
  let indices (b : Fin n → Bool) := Finset.univ.filter fun i => b i = true
  let short := {s : Fin n → Z | (Finset.univ.filter fun i => s i ∈ R).card < k}
  have hMask (b : Fin n → Bool) : S b = Set.univ.pi (fun i => if b i then R else Rᶜ) := by
    ext s
    change mask s = b ↔ s ∈ Set.univ.pi _
    rw [Set.mem_univ_pi,funext_iff]
    apply forall_congr'
    intro i
    cases b i <;> simp [mask]
  have hSM (b : Fin n → Bool) : MeasurableSet (S b) := by
    rw [hMask]
    apply MeasurableSet.univ_pi
    intro i
    split <;> first | exact hR | exact hR.compl
  have hCount (s : Fin n → Z) : indices (mask s) = Finset.univ.filter fun i => s i ∈ R := by
    ext i
    simp [indices,mask]
  have hDisj : Pairwise (fun b c => Disjoint (S b) (S c)) := by
    intro b c hbc
    exact Disjoint.preimage mask (Set.disjoint_singleton.mpr hbc)
  have hLocal (b : Fin n → Bool) : Q.real (S b ∩ B) ≤ Q.real (S b ∩ short) + (1/16)*Q.real (S b) := by
    by_cases hShort : (indices b).card < k
    · have hSub : S b ⊆ short := by
        intro s hs
        change mask s = b at hs
        change (Finset.univ.filter fun i => s i ∈ R).card < k
        rw [← hCount,hs]
        exact hShort
      have hMono : Q.real (S b ∩ B) ≤ Q.real (S b ∩ short) :=
        measureReal_mono (fun s hs => ⟨hs.1,hSub hs.1⟩)
      exact hMono.trans (le_add_of_nonneg_right (by positivity))
    by_cases hZero : Q (S b) = 0
    · have hNull := measure_mono_null (Set.inter_subset_left : S b ∩ B ⊆ S b) hZero
      rw [measureReal_def,hNull,ENNReal.toReal_zero]
      positivity
    have hPos (i : Fin n) : μ (if b i then R else Rᶜ) ≠ 0 := by
      intro hi
      apply hZero
      rw [hMask,Measure.pi_pi]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hi
    obtain ⟨U,hU,hCard⟩ := Finset.exists_subset_card_eq (le_of_not_gt hShort)
    let e : SubsequenceIndex n k := ⟨U,hCard⟩
    have hTrue (i : Fin k) : b (U.orderEmbOfFin hCard i) = true :=
      (Finset.mem_filter.mp (hU (U.orderEmbOfFin_mem hCard i))).2
    have hP := measurePreserving_residual_subsequence μ hR b e hPos hTrue
    rw [← hMask] at hP
    letI : IsProbabilityMeasure (cond Q (S b)) := cond_isProbabilityMeasure hZero
    have hInt : Integrable (fun s => score (subsequenceSample s e)) (cond Q (S b)) :=
      hP.integrable_comp_of_integrable hI
    have hTail := mul_meas_ge_le_integral_of_nonneg
      (μ := cond Q (S b)) (f := fun s => score (subsequenceSample s e))
      (ae_of_all _ fun s => h0 _) hInt (1/8)
    have hMarkov : (cond Q (S b)).real B ≤ 1/16 := by
      have hSub : B ⊆ {s | 1/8 ≤ score (subsequenceSample s e)} := fun _ hs => (hs e).le
      have hMeasure := measureReal_mono (μ := cond Q (S b)) hSub
      have he : (∫ s, score (subsequenceSample s e) ∂cond Q (S b)) =
          ∫ s, score s ∂Measure.pi (fun _ : Fin k => cond μ R) := by
        rw [← integral_map hP.measurable.aemeasurable hM.aestronglyMeasurable,hP.map_eq]
      rw [he] at hTail
      linarith only [hTail,hMeasure,hFit]
    have hMul := congrArg ENNReal.toReal (cond_mul_eq_inter (hSM b) B Q)
    rw [ENNReal.toReal_mul] at hMul
    change (cond Q (S b)).real B * Q.real (S b) = Q.real (S b ∩ B) at hMul
    rw [← hMul]
    exact (mul_le_mul_of_nonneg_right hMarkov measureReal_nonneg).trans
      (le_add_of_nonneg_left measureReal_nonneg)
  have hUnion (T : Set (Fin n → Z)) : (⋃ b, S b ∩ T) = T := by
    ext s
    simp only [Set.mem_iUnion,Set.mem_inter_iff]
    exact ⟨fun ⟨_,_,ht⟩ => ht,fun ht => ⟨mask s,rfl,ht⟩⟩
  have hShortM : MeasurableSet short := by
    have he : short = ⋃ b : {b // (indices b).card < k}, S b.val := by
      ext s
      simp only [Set.mem_iUnion]
      change (Finset.univ.filter fun i => s i ∈ R).card < k ↔ ∃ b : {b // (indices b).card < k}, mask s = b.val
      rw [← hCount]
      exact ⟨fun h => ⟨⟨mask s,h⟩,rfl⟩,fun ⟨b,hb⟩ => hb.symm ▸ b.property⟩
    rw [he]
    exact MeasurableSet.iUnion (fun b => hSM b.val)
  have hTotal (T : Set (Fin n → Z)) (hT : MeasurableSet T) : Q.real T = ∑ b, Q.real (S b ∩ T) := by
    calc
      Q.real T = Q.real (⋃ b, S b ∩ T) := congrArg Q.real (hUnion T).symm
      _ = _ := measureReal_iUnion_fintype
        (fun _ _ hab => (hDisj hab).mono Set.inter_subset_left Set.inter_subset_left)
        (fun b => (hSM b).inter hT)
  have hOne : (∑ b, Q.real (S b)) = 1 := by
    have h := hTotal Set.univ MeasurableSet.univ
    simpa only [probReal_univ,Set.inter_univ] using h.symm
  change Q.real B ≤ Q.real short + 1/16
  rw [hTotal B (measurableSet_subsequenceFailure hM),hTotal short hShortM]
  apply (Finset.sum_le_sum (fun b _ => hLocal b)).trans_eq
  rw [Finset.sum_add_distrib,← Finset.mul_sum,hOne,mul_one]

private theorem measured_iid_residual_count_tail {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    [IsProbabilityMeasure μ] {R : Set Z} (hR : MeasurableSet R) (n k : ℕ)
    (hMean : 64 ≤ (n : ℝ) * μ.real R) (hBlock : 2*(k:ℝ) ≤ (n : ℝ) * μ.real R) :
    (Measure.pi (fun _ : Fin n => μ)).real {s | (Finset.univ.filter fun i => s i ∈ R).card < k} ≤ 1/16 := by
  let tag (z : Z) : Bool := decide (z ∈ R)
  have htT : tag ⁻¹' {true} = R := by ext a; simp [tag]
  have htF : tag ⁻¹' {false} = Rᶜ := by ext a; simp [tag]
  have ht : Measurable tag := measurable_to_countable' (fun b => by
    cases b
    · rw [htF]; exact hR.compl
    · rw [htT]; exact hR)
  let ν := μ.map tag
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map ht.aemeasurable
  let p := finiteProbabilityLaw ν
  let G (s : Fin n → Bool) : ℝ := if iidEventCount (· = true) s < (k : ℝ) then 1 else 0
  have hν : p.expect (fun b => if b = true then 1 else 0) = μ.real R := by
    have he : p.expect (fun b => if b = true then 1 else 0) = p.mass true := by
      unfold Law.expect
      rw [Fintype.univ_bool,Finset.sum_insert (by decide),Finset.sum_singleton]
      simp
    rw [he]
    change (μ.map tag).real {true} = _
    simp only [measureReal_def,Measure.map_apply ht (MeasurableSet.singleton true),htT]
  have hMap : MeasurePreserving (fun s : Fin n → Z => tag ∘ s)
      (Measure.pi (fun _ : Fin n => μ)) (Measure.pi (fun _ : Fin n => ν)) :=
    measurePreserving_pi (fun _ : Fin n => μ) (fun _ : Fin n => ν) (fun _ => ⟨ht,rfl⟩)
  have hScore (s : Fin n → Z) : iidEventCount (· = true) (tag ∘ s) =
      ((Finset.univ.filter fun i => s i ∈ R).card : ℝ) := by
    simp only [iidEventCount,Finset.card_filter,Nat.cast_sum]
    exact Finset.sum_congr rfl (fun i _ => by by_cases hi : s i ∈ R <;> simp [tag,hi])
  let short := {s : Fin n → Z | (Finset.univ.filter fun i => s i ∈ R).card < k}
  have hShort : short = (fun s : Fin n → Z => tag ∘ s) ⁻¹'
      {s | iidEventCount (· = true) s < (k : ℝ)} := by
    ext s
    change _ ↔ iidEventCount (· = true) (tag ∘ s) < (k : ℝ)
    rw [hScore]
    exact_mod_cast (Iff.rfl : (Finset.univ.filter fun i => s i ∈ R).card < k ↔ (Finset.univ.filter fun i => s i ∈ R).card < k)
  have hIntegral : (∫ s, G (tag ∘ s) ∂Measure.pi (fun _ : Fin n => μ)) =
      ∫ s, G s ∂Measure.pi (fun _ : Fin n => ν) := by
    rw [← integral_map hMap.measurable.aemeasurable (measurable_of_countable G).aestronglyMeasurable,hMap.map_eq]
  have hFn : (fun s => G (tag ∘ s)) = short.indicator (fun _ => (1:ℝ)) := by
    funext s
    by_cases hs : s ∈ short
    · have he : iidEventCount (· = true) (tag ∘ s) < (k : ℝ) := by rwa [hShort] at hs
      simp [G,he,Set.indicator_of_mem hs]
    · have he : ¬iidEventCount (· = true) (tag ∘ s) < (k : ℝ) := by rwa [hShort] at hs
      simp [G,he,Set.indicator_of_notMem hs]
  have hMS : MeasurableSet short := by
    rw [hShort]
    exact hMap.measurable (Set.to_countable _).measurableSet
  rw [hFn] at hIntegral
  change (∫ s, short.indicator (1 : (Fin n → Z) → ℝ) s ∂Measure.pi (fun _ => μ)) = _ at hIntegral
  rw [integral_indicator_one hMS,finiteProbabilityLaw_iid_integral] at hIntegral
  rw [hIntegral]
  let event (b : Bool) : Prop := b = true
  exact iidEventCount_lower_tail_le_one_sixteenth p event n k
    (by simpa [Law.expect,Fintype.univ_bool,event] using (show 64 ≤ (n:ℝ)*p.mass true by
      simpa [p,finiteProbabilityLaw,ν,measureReal_def,Measure.map_apply ht (MeasurableSet.singleton true),htT] using hMean))
    (by simpa [Law.expect,Fintype.univ_bool,event] using (show 2*(k:ℝ) ≤ (n:ℝ)*p.mass true by
      simpa [p,finiteProbabilityLaw,ν,measureReal_def,Measure.map_apply ht (MeasurableSet.singleton true),htT] using hBlock))

/-- A measurable score with small mean under the true residual law yields a
good ordered candidate with probability at least `7/8` under actual iid data. -/
theorem measured_iid_subsequence_failure_le_one_eighth {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] {R : Set Z} (hR : MeasurableSet R) (n k : ℕ)
    (score : (Fin k → Z) → ℝ) (hM : Measurable score) (h0 : ∀ s, 0 ≤ score s)
    (hI : Integrable score (Measure.pi (fun _ : Fin k => cond μ R)))
    (hFit : (∫ s, score s ∂Measure.pi (fun _ : Fin k => cond μ R)) ≤ 1/128)
    (hMean : 64 ≤ (n : ℝ) * μ.real R) (hBlock : 2*(k:ℝ) ≤ (n : ℝ) * μ.real R) :
    (Measure.pi (fun _ : Fin n => μ)).real (subsequenceFailure n k score) ≤ 1/8 := by
  have h := measured_subsequence_failure_le μ hR n k score hM h0 hI hFit
  have ht := measured_iid_residual_count_tail μ hR n k hMean hBlock
  linarith only [h,ht]

end LeanPapers.DirectSums.Risk
