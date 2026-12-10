import LeanPapers.DirectSums.Risk.StandardCircleIteratedBridge

/-! The shared-prefix product learner in the sample-major test-first model. -/

namespace LeanPapers.DirectSums.Risk.StandardCircle

open Set Filter MeasureTheory
open FinitePrior CountablySupported
open scoped ENNReal Classical
noncomputable section

/-- Product minimax in the same sample-major convention as the CH theorem. -/
def circleProductIteratedRisk (a : Weights) (T : Set G) (r n : ℕ) : ℝ :=
  deterministicIteratedRisk (Measure.pi (fun _ : Fin (n+1) => productTestLaw a r)) (productTestLaw a r)
    (splitTraining (productConcept r (targetLabel (T := T))))
    (splitTest (productConcept r (targetLabel (T := T))))

theorem circleProductIteratedRisk_upper (a : Weights) {T : Set G} {r n : ℕ}
    (e : PrefixOrder T) (he : ∀ t : T, haar (orderedPrefix e t) = 0) :
    circleProductIteratedRisk a T r n ≤
      ((((n+1 : ℕ):ℝ≥0∞)*(a.v*a.w^n))+(r:ℝ≥0∞)*a.w^(n+1)).toReal := by
  let D := productTestLaw a r
  let μ := productTrainLaw a r n
  let obs := splitProductPath r (splitTraining (n := n+1) (targetLabel (T := T)))
  let lab := splitProductPath r (splitTest (n := n+1) (targetLabel (T := T)))
  let d (z : ProductTrain r n × (Fin r → Input)) (o : Fin r → Fin (n+1) → Label) :=
    productPrediction e (fun i j => (z.1 i j,o i j)) z.2
  have hReindex : circleProductIteratedRisk a T r n = deterministicIteratedRisk μ D obs lab := by
    let eS : (Fin (n+1) → Fin r → Input) ≃ᵐ (Fin r → Fin (n+1) → Input) := transposePaths
    let b : (Fin (n+1) → Fin r → Label) ≃ (Fin r → Fin (n+1) → Label) := transposePaths.toEquiv
    exact deterministicIteratedRisk_reindex eS (MeasurableEquiv.refl _) b
      (measurePreserving_transpose_iid (inputLaw a)) (MeasurePreserving.id D) obs lab
  let C : ℝ≥0∞ := ((n+1 : ℕ):ℝ≥0∞)*(a.v*a.w^n)+(r:ℝ≥0∞)*a.w^(n+1)
  have hw : a.w ≠ ⊤ := by
    intro h
    have htotal := a.total
    rw [h,top_add,top_add] at htotal
    simp at htotal
  have hv : a.v ≠ ⊤ := by
    intro h
    have htotal := a.total
    rw [h,add_top] at htotal
    simp at htotal
  have hC : C ≠ ⊤ := by unfold C; finiteness
  let success (t : Fin r → Target T) (u : ProductTrain r n) (x : Fin r → Input) :=
    ((diracRule d (u,x) (obs (u,x) t)).real {lab (u,x) t})
  have hRow (t : Fin r → Target T) (u : ProductTrain r n) :
      AEStronglyMeasurable (success t u) D := by
    have hp := productPrediction_testSection_measurable (n := n) e t u
    have hl : Measurable (fun (x : Fin r → Input) i => targetLabel (t i) (x i)) :=
      measurable_pi_iff.mpr (fun i => (targetLabel_measurable (t i)).comp (measurable_pi_apply i))
    have hEq : success t u = fun x =>
        if productPrediction e (productRecords t u) x = (fun i => targetLabel (t i) (x i))
        then (1:ℝ) else 0 := by
      funext x
      change (Measure.dirac (productPrediction e (productRecords t u) x)).real
        {fun i => targetLabel (t i) (x i)} = _
      have h := dirac_real_singleton (productPrediction e (productRecords t u) x)
        (fun i => targetLabel (t i) (x i))
      by_cases hh : productPrediction e (productRecords t u) x = fun i => targetLabel (t i) (x i)
      · simpa only [if_pos hh] using h
      · simpa only [if_neg hh] using h
    rw [hEq]
    have hag : MeasurableSet {x : Fin r → Input | productPrediction e (productRecords t u) x =
        fun i => targetLabel (t i) (x i)} := by
      have heq : {x : Fin r → Input | productPrediction e (productRecords t u) x =
          fun i => targetLabel (t i) (x i)} =
          ⋂ i, {x : Fin r → Input | productPrediction e (productRecords t u) x i = targetLabel (t i) (x i)} := by
        ext x
        simp [funext_iff]
      rw [heq]
      exact MeasurableSet.iInter (fun i =>
        measurableSet_eq_fun ((measurable_pi_apply i).comp hp) ((measurable_pi_apply i).comp hl))
    exact (Measurable.ite hag measurable_const measurable_const).aestronglyMeasurable
  have hInner (t : Fin r → Target T) (u : ProductTrain r n) :
      (productTestError a e t u).toReal = 1-∫ x, success t u x ∂D := by
    obtain ⟨_,hh⟩ := binaryError_integral D (productPrediction e (productRecords t u))
      (fun x i => targetLabel (t i) (x i)) (hRow t u)
    have hE : productTestError a e t u = ∫⁻ x, binaryError (productPrediction e (productRecords t u) x)
          (fun i => targetLabel (t i) (x i)) ∂D := by
      unfold productTestError
      apply lintegral_congr
      intro x
      unfold binaryError
      split_ifs <;> rfl
    rw [hE]
    exact hh
  have hOuter (t : Fin r → Target T) :
      AEStronglyMeasurable (fun u => ∫ x, success t u x ∂D) μ := by
    have hm := (productTestError_aemeasurable (n := n) a e he t).ennreal_toReal
    have hm' : AEMeasurable (fun u => 1-(productTestError a e t u).toReal) μ :=
      aemeasurable_const.sub hm
    refine hm'.aestronglyMeasurable.congr (ae_of_all _ fun u => ?_)
    change 1-(productTestError a e t u).toReal = ∫ x, success t u x ∂D
    rw [hInner]
    ring
  have hd : IteratedAdmissible μ D obs lab (diracRule d) :=
    ⟨fun _ _ => inferInstance,fun t => ⟨ae_of_all _ (hRow t),hOuter t⟩⟩
  have hAcc (t : Fin r → Target T) : 1-C.toReal ≤ iteratedAccuracy μ D obs lab (diracRule d) t := by
    let E := productTestError (n := n) a e t
    have hE (u) : E u ≤ 1 := by
      unfold E productTestError
      exact (lintegral_mono (g := fun _ => 1) (fun _ => by split <;> simp)).trans_eq (by simp)
    have hu (u) : 0 ≤ ∫ x, success t u x ∂D ∧ (∫ x, success t u x ∂D) ≤ 1 :=
      integral_unit D (success t u) (fun x => ⟨measureReal_nonneg,measureReal_le_one⟩)
    obtain ⟨_,hExact⟩ := outerError_integral μ E (fun u => ∫ x, success t u x ∂D)
      hE hu (hOuter t) (ae_of_all _ (hInner t))
    have hBound := ENNReal.toReal_mono hC (productPrediction_iteratedRisk_upper (n := n) a e he t)
    change (∫⁻ u, E u ∂μ).toReal ≤ C.toReal at hBound
    rw [hExact] at hBound
    change 1-C.toReal ≤ ∫ u, ∫ x, success t u x ∂D ∂μ
    linarith only [hBound]
  have hBdd : BddAbove (deterministicIteratedAchievable μ D obs lab) := by
    refine ⟨1,?_⟩
    rintro b ⟨d',hd',hAcc'⟩
    let t : Fin r → Target T := fun _ => .inr 0
    exact (hAcc' t).trans (iteratedAccuracy_unit μ D hd'.1 t).2
  have hSup := le_csSup hBdd (show 1-C.toReal ∈ deterministicIteratedAchievable μ D obs lab from
    ⟨d,hd,hAcc⟩)
  rw [hReindex]
  change 1-sSup (deterministicIteratedAchievable μ D obs lab) ≤ C.toReal
  linarith only [hSup]

end
end LeanPapers.DirectSums.Risk.StandardCircle
