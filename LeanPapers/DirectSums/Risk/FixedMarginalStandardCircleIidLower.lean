import LeanPapers.DirectSums.Risk.FixedMarginalStandardCircleIID

/-! Lift the one-record obstruction to the actual iid training law. -/

namespace LeanPapers.DirectSums.Risk.StandardCircle

open Set Filter MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

private def avg (n : ℕ) (f : Fin (n+1) → ℝ≥0∞) : ℝ≥0∞ :=
  (∑ i, f i) / ((n+1 : ℕ) : ℝ≥0∞)

private theorem avg_measurable {n : ℕ} {f : Fin (n+1) → G → ℝ≥0∞}
    (hf : ∀ i, AEMeasurable (f i) haar) :
    AEMeasurable (fun x => avg n (fun i => f i x)) haar :=
  (Finset.univ.aemeasurable_fun_sum (fun i _ => hf i)).div_const _

private theorem lintegral_avg {n : ℕ} {f : Fin (n+1) → G → ℝ≥0∞}
    (hf : ∀ i, AEMeasurable (f i) haar) :
    ∫⁻ x, avg n (fun i => f i x) ∂haar = avg n (fun i => ∫⁻ x, f i x ∂haar) := by
  simp only [avg,div_eq_mul_inv]
  rw [lintegral_mul_const'' _ (Finset.univ.aemeasurable_fun_sum (fun i _ => hf i)),
    lintegral_finset_sum' _ (fun i _ => hf i)]

private theorem testError_avg_pair (a : Weights) {T : Set G} {n : ℕ}
    (A : Fin (n+1) → ConditionalRule) (t : T) (s : G) :
    a.p+a.v ≤ avg n (fun i => testError a (A i) (t.val-s) t.val (.inl t)) +
      avg n (fun i => testError (T := T) a (A i) (t.val-s) t.val (.inr s)) := by
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (n+1))))
    (fun i _ => testError_pair a (A i) t s)
  unfold avg
  rw [← ENNReal.add_div,← Finset.sum_add_distrib]
  apply (ENNReal.le_div_iff_mul_le _ _).mpr
  · simpa [nsmul_eq_mul,mul_comm,add_mul] using h
  · exact Or.inl (by simp)
  · exact Or.inl (by simp)

private theorem uniform_average_bound (a : Weights) {T : Set G}
    (hT : haar T ≠ 0)
    (hNoCover : ∀ N : T → Set G, (∀ t, haar (N t) = 0) → ∃ s, ∀ t, s ∉ N t) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ n (A : Fin (n+1) → ConditionalRule),
      (∀ i, ConditionalAdmissible a T (A i)) →
      ∃ h : Target T, c ≤ avg n (fun i => ∫⁻ x, observedTestError a (A i) h x ∂haar) := by
  let R := Σ n : ℕ, {A : Fin (n+1) → ConditionalRule // ∀ i, ConditionalAdmissible a T (A i)}
  let lc (r : R) (t : T) (s : G) := avg r.1
    (fun i => observedTestError a (r.2.val i) (.inl t) (t.val-s))
  let lt (r : R) (s t : G) := avg r.1
    (fun i => observedTestError (T := T) a (r.2.val i) (.inr s) (t-s))
  have hPair (r : R) (t : T) (s : G) : a.p+a.v ≤ lc r t s + lt r s t.val := by
    simpa only [lc,lt,observedTestError,ordinaryLabel,sub_add_cancel] using testError_avg_pair a r.2.val t s
  have hcMeas (r : R) (t : T) (i : Fin (r.1+1)) :
      AEMeasurable (fun s => observedTestError a (r.2.val i) (.inl t) (t.val-s)) haar :=
    (r.2.property i (.inl t)).comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left haar t.val).quasiMeasurePreserving
  have htMeas (r : R) (s : G) (i : Fin (r.1+1)) :
      AEMeasurable (fun t => observedTestError (T := T) a (r.2.val i) (.inr s) (t-s)) haar :=
    (r.2.property i (.inr s)).comp_quasiMeasurePreserving
      (measurePreserving_sub_right haar s).quasiMeasurePreserving
  have hpos : 0 < a.p+a.v := a.p_pos.trans_le le_self_add
  have hfin : a.p+a.v ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (calc
    a.p+a.v ≤ a.w+(a.p+a.v) := le_add_self
    _ = 1 := (add_assoc _ _ _).symm.trans a.total)
  obtain ⟨c,hc,hBound⟩ := fixedMarginal_positive_conditional_risk_of_null_cover haar hT hNoCover
    hpos hfin lc lt (fun r t => avg_measurable (hcMeas r t))
    (fun r s => avg_measurable (htMeas r s)) hPair
  refine ⟨c,hc,fun n A hA => ?_⟩
  let r : R := ⟨n,A,hA⟩
  rcases hBound r with ⟨t,ht⟩ | ⟨s,hs⟩
  · refine ⟨.inl t,ht.trans_eq ?_⟩
    change (∫⁻ s, avg n (fun i => observedTestError a (A i) (.inl t) (t.val-s)) ∂haar) = _
    rw [lintegral_avg (hcMeas r t)]
    congr 1
    funext i
    exact (Measure.measurePreserving_sub_left haar t.val).lintegral_comp_emb
      (MeasurableEquiv.subLeft t.val).measurableEmbedding (observedTestError a (A i) (.inl t))
  · refine ⟨.inr s,hs.trans_eq ?_⟩
    change (∫⁻ t, avg n (fun i => observedTestError (T := T) a (A i) (.inr s) (t-s)) ∂haar) = _
    rw [lintegral_avg (htMeas r s)]
    congr 1
    funext i
    exact (measurePreserving_sub_right haar s).lintegral_comp_emb
      (MeasurableEquiv.subRight s).measurableEmbedding (observedTestError a (A i) (T := T) (.inr s))

abbrev Records (n : ℕ) := Fin (n+1) → Input × Label

/-- Per-test-label error probabilities for a learning rule after an iid
training sample. The pointwise condition is obeyed by randomized predictions. -/
structure IidRule (n : ℕ) where
  loss : Records n → Input → Label → ℝ≥0∞
  bounded : ∀ S z l, loss S z l ≤ 1
  separates : ∀ S z {l k}, l ≠ k → 1 ≤ loss S z l + loss S z k

def IidRule.deterministic {n : ℕ} (A : Records n → Input → Label) : IidRule n := by
  classical
  refine ⟨(fun S z l => if A S z = l then 0 else 1),?_,?_⟩
  · intro S z l
    change (if A S z = l then 0 else 1) ≤ 1
    split <;> simp
  · intro S z l k h
    by_cases hl : A S z = l
    · simp [hl,h]
    · simp [hl]

/-- Output distributions at each observed transcript and test input give
a rule with the requisite pairwise error bound. -/
def IidRule.probabilityPrediction {n : ℕ} (P : Records n → Input → Measure Label)
    (hP : ∀ S z, IsProbabilityMeasure (P S z)) : IidRule n := by
  refine ⟨fun S z l => P S z {l}ᶜ,?_,?_⟩
  · intro S z l
    letI := hP S z
    exact (measure_mono (subset_univ _)).trans_eq (measure_univ (μ := P S z))
  · intro S z l k h
    letI := hP S z
    have hCover : ({l}ᶜ ∪ {k}ᶜ : Set Label) = univ := by
      apply eq_univ_of_forall
      intro u
      by_cases he : u = l
      · exact Or.inr (by simpa [he] using h)
      · exact Or.inl he
    exact (by rw [hCover,measure_univ] : 1 = P S z ({l}ᶜ ∪ {k}ᶜ)) ▸ measure_union_le _ _

private def oneCircleRecords {n : ℕ} (i : Fin (n+1)) (x y : G) : Records n :=
  fun j => if j = i then (ordinary x,(3,y)) else (anchor,(0,0))

private def IidRule.conditional {n : ℕ} (r : IidRule n) (i : Fin (n+1)) : ConditionalRule :=
  ⟨fun x y => r.loss (oneCircleRecords i x y),fun _ _ => r.bounded _,fun _ _ => r.separates _⟩

def iidTrainTestError (a : Weights) {T : Set G} {n : ℕ} (r : IidRule n)
    (h : Target T) (xs : Fin (n+1) → Input) : ℝ≥0∞ := by
  classical
  let S : Records n := fun i => (xs i,targetLabel h (xs i))
  let L := fun z => r.loss S z (targetLabel h z)
  exact if AEMeasurable (L ∘ ordinary) haar then ∫⁻ z, L z ∂inputLaw a else 1

def IidAdmissible (a : Weights) (T : Set G) {n : ℕ} (r : IidRule n) : Prop :=
  ∀ h : Target T, AEMeasurable (iidTrainTestError a r h) (Measure.pi fun _ : Fin (n+1) => inputLaw a)

def iidRisk (a : Weights) {T : Set G} {n : ℕ} (r : IidRule n) (h : Target T) : ℝ≥0∞ :=
  ∫⁻ xs, iidTrainTestError a r h xs ∂Measure.pi (fun _ : Fin (n+1) => inputLaw a)

private theorem iidTrainTestError_singleCircleInput (a : Weights) {T : Set G} {n : ℕ}
    (r : IidRule n) (h : Target T) (i : Fin (n+1)) (x : G) :
    iidTrainTestError a r h (singleCircleInput i x) = observedTestError a (r.conditional i) h x := by
  have he : (fun j => (singleCircleInput i x j, targetLabel h (singleCircleInput i x j))) =
      oneCircleRecords i x (ordinaryLabel h x) := by
    funext j
    by_cases hj : j = i
    · simp [singleCircleInput,oneCircleRecords,hj]
    · simp [singleCircleInput,oneCircleRecords,hj]
  classical
  let E (S : Records n) := if AEMeasurable ((fun z => r.loss S z (targetLabel h z)) ∘ ordinary) haar then
    ∫⁻ z, r.loss S z (targetLabel h z) ∂inputLaw a else 1
  exact congrArg E he

private theorem singleCircleInput_map_ac (a : Weights) {n : ℕ} (i : Fin (n+1)) :
    Measure.map (singleCircleInput i) haar ≪ Measure.pi (fun _ : Fin (n+1) => inputLaw a) := by
  have h : singleCircleWeight a n • Measure.map (singleCircleInput i) haar ≤
      Measure.pi (fun _ : Fin (n+1) => inputLaw a) := by
    rw [← restrict_singleCircleEvent]
    exact Measure.restrict_le_self
  intro s hs
  have hZero := (Measure.absolutelyContinuous_of_le h) hs
  rw [Measure.smul_apply,smul_eq_mul] at hZero
  exact (mul_eq_zero.mp hZero).resolve_left (singleCircleWeight_pos a n).ne'

private theorem iid_conditional_of_admissible (a : Weights) {T : Set G} {n : ℕ} (r : IidRule n)
    (hr : IidAdmissible a T r) (i : Fin (n+1)) :
    ConditionalAdmissible a T (r.conditional i) := by
  intro h
  have hm := ((hr h).mono_ac (singleCircleInput_map_ac a i)).comp_measurable
    (singleCircleInput_measurable i)
  have he : iidTrainTestError a r h ∘ singleCircleInput i = observedTestError a (r.conditional i) h :=
    funext (iidTrainTestError_singleCircleInput a r h i)
  exact he ▸ hm

private theorem iidRisk_singleCircle_lower (a : Weights) {T : Set G} {n : ℕ} (r : IidRule n)
    (hr : IidAdmissible a T r) (h : Target T) :
    singleCircleWeight a n * (∑ i, ∫⁻ x, observedTestError a (r.conditional i) h x ∂haar)
      ≤ iidRisk a r h := by
  let L := iidTrainTestError a r h
  calc
    _ = ∫⁻ xs, L xs ∂(Measure.pi (fun _ : Fin (n+1) => inputLaw a)).restrict (exactlyOneCircle n) := by
      rw [restrict_exactlyOneCircle,lintegral_sum_measure,tsum_fintype,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [lintegral_smul_measure,smul_eq_mul,lintegral_map' ((hr h).mono_ac (singleCircleInput_map_ac a i))
        (singleCircleInput_measurable i).aemeasurable]
      simp only [iidTrainTestError_singleCircleInput]
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl

/-- The actual iid fixed-marginal single-task lower bound, with the same
positive constant for every sample size. -/
theorem fixedMarginal_standardCircle_iid_lower (a : Weights)
    (hGap : nullIdealUniformity haar < nullIdealCovering haar) :
    ∃ (T : Set G) (e : T ≃ (nullIdealUniformity haar).ord.ToType) (c : ℝ≥0∞),
      haar T ≠ 0 ∧ (∀ t : T, haar (orderedPrefix e t) = 0) ∧ 0 < c ∧
      ∀ n (r : IidRule n), IidAdmissible a T r →
        ∃ h : Target T, c * (((n+1 : ℕ) : ℝ≥0∞) * (a.v*a.w^n)) ≤ iidRisk a r h := by
  obtain ⟨T,hT,hCard,hCover⟩ := exists_positive_set_of_nullIdeal_cardinal_gap haar
    (by rw [haar,AddCircle.measure_univ]; simp) hGap
  obtain ⟨e,he⟩ := null_ordered_prefixes_of_minimal_cardinal hCard
  obtain ⟨c,hc,hBound⟩ := uniform_average_bound a hT hCover
  refine ⟨T,e,c,hT,he,hc,fun n r hr => ?_⟩
  obtain ⟨t,hLower⟩ := hBound n (r.conditional) (iid_conditional_of_admissible a r hr)
  have h := (ENNReal.le_div_iff_mul_le
    (Or.inl (by simp : (((n+1 : ℕ) : ℝ≥0∞)) ≠ 0)) (Or.inl (by simp))).mp hLower
  refine ⟨t,?_⟩
  calc
    _ = singleCircleWeight a n * (c * ((n+1 : ℕ) : ℝ≥0∞)) := by rw [singleCircleWeight]; ac_rfl
    _ ≤ _ := (mul_le_mul_right h _).trans (iidRisk_singleCircle_lower a r hr _)

end

end LeanPapers.DirectSums.Risk.StandardCircle

