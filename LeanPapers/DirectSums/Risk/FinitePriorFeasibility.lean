import LeanPapers.DirectSums.Risk.FiniteTargetwiseMinimax
import LeanPapers.DirectSums.Risk.TargetwisePrefixDensities

/-! Finite-prior feasibility for the compact family of targetwise success measures. -/

open MeasureTheory Set
open scoped ENNReal BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

open FinitePrior

private theorem aemeasurable_finset_sup {X J : Type*} [MeasurableSpace X] (μ : Measure X)
    (S : Finset J) (f : J → X → ℝ≥0∞) (h : ∀ i ∈ S, AEMeasurable (f i) μ) :
    AEMeasurable (fun x => S.sup (fun i => f i x)) μ := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S _ ih =>
    simpa only [Finset.sup_insert] using
      (h i (Finset.mem_insert_self _ _)).max (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable {I X A Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y]

set_option maxHeartbeats 1000000 in
/-- Keep the singleton mass of a finite rule on each represented
transcript-and-label pair, and set the other success scores to zero.
This extends finite-target feasibility to a compatible family on every target. -/
theorem consistent_success_measures_of_finite_rule {J : Type*} [Fintype J]
    (μ : Measure X) [IsProbabilityMeasure μ] (train : I → X → A) (label : I → X → Y)
    (hT : ∀ i j, MeasurableSet {x | train i x = train j x})
    (hL : ∀ i j, MeasurableSet {x | label i x = label j x}) (t : J → I)
    (K : X → A → Measure Y)
    (hK : Admissible μ (fun x j => train (t j) x) (fun x j => label (t j) x) K) :
    ∃ ν : I → Measure X,
      ConsistentSuccessMeasures μ (targetAgreementEvent train label hT hL)
        (distinctTargetEvent train label hT hL) ν ∧
      ∀ j, ENNReal.ofReal (targetAccuracy μ (fun x j => train (t j) x)
        (fun x j => label (t j) x) K j) = ν (t j) Set.univ := by
  let agreement := targetAgreementEvent train label hT hL
  let separate := distinctTargetEvent train label hT hL
  let coeff (i : I) (j : J) (x : X) :=
    (agreement (t j) i).val.indicator (fun x => K x (train (t j) x) {label (t j) x}) x
  let w (i : I) (x : X) := Finset.univ.sup (fun j : J => coeff i j x)
  have hAtom (j : J) : AEMeasurable (fun x => K x (train (t j) x) {label (t j) x}) μ := by
    have he (x : X) : ENNReal.ofReal ((K x (train (t j) x)).real {label (t j) x}) =
        K x (train (t j) x) {label (t j) x} := by
      letI := hK.1 x (train (t j) x)
      exact ENNReal.ofReal_toReal (measure_ne_top _ _)
    exact (hK.2 j).aemeasurable.ennreal_ofReal.congr (ae_of_all _ he)
  have hW (i : I) : AEMeasurable (w i) μ :=
    aemeasurable_finset_sup μ Finset.univ (coeff i) (fun j _ =>
      (hAtom j).indicator (agreement (t j) i).property)
  have hWLe (i : I) (x : X) : w i x ≤ K x (train i x) {label i x} := by
    apply Finset.sup_le_iff.mpr
    intro j _
    by_cases h : x ∈ (agreement (t j) i).val
    · exact le_of_eq ((Set.indicator_of_mem h _).trans (by
        have h' : train (t j) x = train i x ∧ label (t j) x = label i x := h
        rw [h'.1,h'.2]))
    · exact (Set.indicator_of_notMem h _).le.trans bot_le
  have hSame (i i' : I) (x : X) (h : x ∈ (agreement i i').val) : w i x = w i' x := by
    have h' : train i x = train i' x ∧ label i x = label i' x := h
    apply Finset.sup_congr rfl
    intro j _
    simp only [coeff,Set.indicator,agreement,targetAgreementEvent,Set.mem_setOf_eq,h'.1,h'.2]
  have hSum (S : Finset I) (x : X) (h : x ∈ (separate S).val) :
      ∑ i ∈ S, w i x ≤ 1 := by
    by_cases hNE : S.Nonempty
    · obtain ⟨i₀,hi₀⟩ := hNE
      let P := K x (train i₀ x)
      letI : IsProbabilityMeasure P := hK.1 _ _
      have hevent : (∀ i ∈ S, ∀ j ∈ S, train i x = train j x) ∧
          ∀ i ∈ S, ∀ j ∈ S, i ≠ j → label i x ≠ label j x := h
      have hd : (↑S : Set I).PairwiseDisjoint (fun i => ({label i x} : Set Y)) := by
        intro i hi j hj hne
        apply Set.disjoint_left.mpr
        intro y hiy hjy
        exact hevent.2 i hi j hj hne
          ((Set.mem_singleton_iff.mp hiy).symm.trans (Set.mem_singleton_iff.mp hjy))
      calc
        _ ≤ ∑ i ∈ S, P {label i x} := by
          apply Finset.sum_le_sum
          intro i hi
          simpa only [P,hevent.1 i hi i₀ hi₀] using hWLe i x
        _ = P (⋃ i ∈ S, {label i x}) := (measure_biUnion_finset hd (fun _ _ => MeasurableSet.singleton _)).symm
        _ ≤ 1 := prob_le_one
    · simp [Finset.not_nonempty_iff_eq_empty.mp hNE]
  let ν (i : I) := μ.withDensity (w i)
  refine ⟨ν,⟨?_,?_,?_⟩,fun j => ?_⟩
  · intro i
    have hu : w i ≤ᵐ[μ] (1 : X → ℝ≥0∞) := by
      exact ae_of_all μ (fun x => (hWLe i x).trans (by letI := hK.1 x (train i x); exact prob_le_one))
    exact (withDensity_mono hu).trans_eq (withDensity_one (μ := μ))
  · intro i i' s
    have hs := s.property.inter (agreement i i').property
    change (μ.withDensity (w i)) (s.val ∩ (agreement i i').val) =
      (μ.withDensity (w i')) (s.val ∩ (agreement i i').val)
    rw [withDensity_apply _ hs,withDensity_apply _ hs]
    exact lintegral_congr_ae ((ae_restrict_mem hs).mono (fun x hx => hSame i i' x hx.2))
  · intro S s
    let E := s.val ∩ (separate S).val
    have hs : MeasurableSet E := s.property.inter (separate S).property
    change (∑ i ∈ S, ν i E) ≤ μ E
    simp only [ν,withDensity_apply _ hs]
    rw [← lintegral_finset_sum' S (fun i _ => (hW i).mono_measure Measure.restrict_le_self)]
    calc
      _ ≤ ∫⁻ _ in E, (1 : ℝ≥0∞) ∂μ :=
        lintegral_mono_ae ((ae_restrict_mem hs).mono (fun x hx => hSum S x hx.2))
      _ = μ E := by simp
  · let g (x : X) := (K x (train (t j) x)).real {label (t j) x}
    have hInt : Integrable g μ := integrable_unit_bounded (hK.2 j) (fun x => by
      letI := hK.1 x (train (t j) x)
      exact ⟨measureReal_nonneg,measureReal_le_one⟩)
    have hSelf (x : X) : w (t j) x = K x (train (t j) x) {label (t j) x} := by
      refine le_antisymm (hWLe (t j) x) (Finset.le_sup_of_le (Finset.mem_univ j) ?_)
      simp only [coeff,agreement,targetAgreementEvent,Set.indicator,Set.mem_setOf_eq,and_self,if_true]
      exact le_rfl
    change ENNReal.ofReal (∫ x, g x ∂μ) = μ.withDensity (w (t j)) Set.univ
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all μ (fun _ => measureReal_nonneg))]
    apply lintegral_congr
    intro x
    letI := hK.1 x (train (t j) x)
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).trans (hSelf x).symm

set_option maxHeartbeats 1200000 in
/-- The finite feasibility premise for compactness and countable-prefix
allocation follows from any strict lower bound on all finite-prior Bayes
accuracies. This step allows an arbitrary target family. -/
theorem finite_prior_threshold_feasible [Nonempty I]
    (μ : Measure X) [IsProbabilityMeasure μ] (train : I → X → A) (label : I → X → Y)
    (hT : ∀ i j, MeasurableSet {x | train i x = train j x})
    (hL : ∀ i j, MeasurableSet {x | label i x = label j x})
    {a : ℝ} (ha : a < sInf (finitePriorValues μ (fun x i => train i x) (fun x i => label i x))) :
    ∀ F : Finset I, ∃ ν : I → Measure X,
      ConsistentSuccessMeasures μ (targetAgreementEvent train label hT hL)
        (distinctTargetEvent train label hT hL) ν ∧
      ∀ i ∈ F, ENNReal.ofReal a ≤ ν i Set.univ := by
  intro F
  let d := Classical.choice ‹Nonempty I›
  let S := insert d F
  have hS : 0 < S.card := Finset.card_pos.mpr ⟨d,Finset.mem_insert_self _ _⟩
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hS.ne'
  let e : Fin (m+1) ≃ ↥S := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hm)).symm
  let t (j : Fin (m+1)) : I := (e j).val
  let obs (x : X) (j : Fin (m+1)) := train (t j) x
  let lab (x : X) (j : Fin (m+1)) := label (t j) x
  have ho : MeasurableAgreement obs := fun i j => hT (t i) (t j)
  have hl : MeasurableAgreement lab := fun i j => hL (t i) (t j)
  have hGlobal : BddBelow (finitePriorValues μ (fun x i => train i x) (fun x i => label i x)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,u,π,rfl⟩
    exact integral_nonneg (fun x => (value_nonneg_le_one π _ _ x).1)
  have hLe : sInf (finitePriorValues μ (fun x i => train i x) (fun x i => label i x)) ≤
      sInf (Set.range (fun π : Law (Fin (m+1)) => ∫ x, value π obs lab x ∂μ)) := by
    letI : Nonempty (Law (Fin (m+1))) := ⟨Law.point 0⟩
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨π,rfl⟩
    exact csInf_le hGlobal ⟨m,t,π,rfl⟩
  have hAcc : a < targetwiseMinimaxAccuracy μ obs lab :=
    (ha.trans_le hLe).trans_eq (finite_targetwise_minimax_identity μ ho hl).symm
  have hBase := (finite_prior_measured_accuracy_attained (μ := μ) (Law.point (0 : Fin (m+1))) ho hl).1
  have hAch : (achievable μ obs lab).Nonempty :=
    ⟨0,_,hBase,fun _ => integral_nonneg (fun _ => measureReal_nonneg)⟩
  obtain ⟨c,⟨K,hK,hc⟩,hca⟩ := exists_lt_of_lt_csSup hAch hAcc
  obtain ⟨ν,hν,hLevel⟩ := consistent_success_measures_of_finite_rule μ train label hT hL t K hK
  refine ⟨ν,hν,fun i hi => ?_⟩
  obtain ⟨j,hj⟩ := e.surjective ⟨i,Finset.mem_insert_of_mem hi⟩
  have he : t j = i := congrArg (fun p : ↥S => p.val) hj
  rw [← he,← hLevel j]
  exact ENNReal.ofReal_le_ofReal (hca.le.trans (hc j))

end LeanPapers.DirectSums.Risk
