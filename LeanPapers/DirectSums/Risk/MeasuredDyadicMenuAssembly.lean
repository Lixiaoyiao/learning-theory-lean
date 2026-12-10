import LeanPapers.DirectSums.Risk.FlatMeasuredDyadicTape
import LeanPapers.DirectSums.Risk.MeasuredDyadicMenuBounds
import LeanPapers.DirectSums.Risk.CoalescedMeasurableMenu
import LeanPapers.DirectSums.Risk.MeasuredSetupMenuRisk

/-! Weighted measurable dyadic menus on a flat iid block and a finite seed. -/

open MeasureTheory Set
open scoped Classical BigOperators

noncomputable section
namespace LeanPapers.DirectSums.Risk

abbrev DyadicMenuExperts (d J : ℕ) (j : Fin J) :=
  SubsequenceIndex (menuStageBlockSize (2*d) j.val) (menuCandidateSize (2*d))

abbrev DyadicMenuSlot (d J : ℕ) := WeightedMenuSlot (DyadicMenuExperts d J)

abbrev DyadicMenuSetup (X Y : Type*) (d J : ℕ) := LabeledSample X Y (dyadicDataSize d J) × DyadicRoundSeed d J

def dyadicInverseMomentConstant (a : ℝ) : ℝ :=
  (1/2:ℝ)^(-(1/8:ℝ)) + a*(1/4/64:ℝ)^(-(1/8:ℝ))/(1-(1/8:ℝ)^(-(1/8:ℝ))*(1/2))

def dyadicMenuSeed (d J : ℕ) : Law (DyadicRoundSeed d J) := finiteMeasureSeed (dyadicRoundLaw d J)

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y]

def dyadicMenuLabels {d J : ℕ} (A : Learner X Y (menuCandidateSize (2*d))) (default : Y)
    (r : DyadicMenuSetup X Y d J) (x : X) : DyadicMenuSlot d J → Y :=
  weightedMenuSlotLabels default (measuredDyadicExpertLabels A) (dyadicTapeFromSample d J r,x)

private def dyadicMenuLawOnTape {d J : ℕ} (A : Learner X Y (menuCandidateSize (2*d))) (default : Y)
    (tx : MeasuredDyadicTape X Y d J × X) : Law (DyadicMenuSlot d J) :=
  coalescedMenuLaw none (weightedMenuSlotLabels default (measuredDyadicExpertLabels A) tx)
    (weightedMenuSlotLaw measurableStageShare (fun j => (measurableStageShare_pos j).le)
      (measurableStageShare_sum_le J) (measuredDyadicExpertLabels A) (fun j tx => measuredDyadicNewMenu A tx.1 j tx.2) tx)

def dyadicMenuLaw {d J : ℕ} (A : Learner X Y (menuCandidateSize (2*d))) (default : Y)
    (r : DyadicMenuSetup X Y d J) (x : X) : Law (DyadicMenuSlot d J) :=
  dyadicMenuLawOnTape A default (dyadicTapeFromSample d J r,x)

omit [MeasurableEq Y] in
theorem measurable_dyadicMenuLabels {d J : ℕ} (A : Learner X Y (menuCandidateSize (2*d))) (default : Y)
    (hA : Measurable (fun sx : LabeledSample X Y (menuCandidateSize (2*d)) × X => A sx.1 sx.2))
    (i : DyadicMenuSlot d J) : Measurable (fun q : DyadicMenuSetup X Y d J × X => dyadicMenuLabels A default q.1 q.2 i) :=
  (measurable_weightedMenuSlotLabels default (measuredDyadicExpertLabels A) (measurable_measuredDyadicExpertLabels A hA) i).comp
    (((measurable_dyadicTapeFromSample d J).comp measurable_fst).prodMk measurable_snd)

theorem measurable_dyadicMenuLaw_mass {d J : ℕ} (A : Learner X Y (menuCandidateSize (2*d))) (default : Y)
    (hA : Measurable (fun sx : LabeledSample X Y (menuCandidateSize (2*d)) × X => A sx.1 sx.2))
    (i : DyadicMenuSlot d J) : Measurable (fun q : DyadicMenuSetup X Y d J × X => (dyadicMenuLaw A default q.1 q.2).mass i) := by
  apply (measurable_coalescedMenuLaw_mass none _ _
    (measurable_weightedMenuSlotLabels default (measuredDyadicExpertLabels A) (measurable_measuredDyadicExpertLabels A hA)) ?_ i).comp
      (((measurable_dyadicTapeFromSample d J).comp measurable_fst).prodMk measurable_snd)
  apply measurable_weightedMenuSlotLaw_mass _ _ _ _ _ (measurable_measuredDyadicExpertLabels A hA)
  intro j
  exact (measurableMenuGraph_measuredDyadicNewMenu A hA j).preimage
    ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

omit [MeasurableEq Y] in
theorem dyadicMenuLaw_default_pos {d J : ℕ} (A : Learner X Y (menuCandidateSize (2*d))) (default : Y)
    (r : DyadicMenuSetup X Y d J) (x : X) : 0 < (dyadicMenuLaw A default r x).mass none :=
  (show (0:ℝ) < 1/2 by norm_num).trans_le
    ((weightedMenuSlotLaw_default_lower _ _ _ _ _ _).trans (coalescedMenuLaw_default _ _ _))

omit [MeasurableEq Y] in
theorem dyadicMenuLaw_injOn {d J : ℕ} (A : Learner X Y (menuCandidateSize (2*d))) (default : Y)
    (r : DyadicMenuSetup X Y d J) (x : X) :
    Set.InjOn (dyadicMenuLabels A default r x) {i | 0 < (dyadicMenuLaw A default r x).mass i} :=
  coalescedMenuLaw_injOn _ _ _

set_option maxHeartbeats 800000 in
/-- Transfer both dyadic moment bounds to the actual flat data and seed law.
The duplicate-label normalization preserves both moments exactly. -/
theorem dyadicMenuSetup_moment_bounds {d J : ℕ} (A : Learner X Y (menuCandidateSize (2*d))) (default : Y)
    (hA : Measurable (fun sx : LabeledSample X Y (menuCandidateSize (2*d)) × X => A sx.1 sx.2))
    (D : Measure (X×Y)) [IsProbabilityMeasure D] (h : X → Y) (hh : Measurable h) (a : ℝ) (ha : 0 ≤ a)
    (hDecay : ∀ k ≤ J, (∫ p, residualHit h (stagePrefix (measuredDyadicNewMenu A p.1) k) p.2
      ∂(measuredDyadicTapeLaw d J D).prod D) ≤ a*(1/2:ℝ)^k) :
    let ν := (measuredMenuSetup (dyadicDataSize d J) D (dyadicMenuSeed d J)).prod D
    Integrable (fun p => slotWeightedHit (dyadicMenuLabels A default p.1 p.2.1)
      (dyadicMenuLaw A default p.1 p.2.1) (h p.2.1) p.2.2) ν ∧
    (∫ p, slotOmittedHit (dyadicMenuLabels A default p.1 p.2.1)
      (dyadicMenuLaw A default p.1 p.2.1) (h p.2.1) p.2.2 ∂ν) ≤ a*(1/2:ℝ)^J ∧
    (∫ p, slotWeightedHit (dyadicMenuLabels A default p.1 p.2.1)
      (dyadicMenuLaw A default p.1 p.2.1) (h p.2.1) p.2.2 ∂ν) ≤ dyadicInverseMomentConstant a := by
  let μ := (measuredDyadicTapeLaw d J D).prod D
  let L (tape : MeasuredDyadicTape X Y d J) (j : Fin J) := measuredDyadicNewMenu A tape j
  let w := dyadicMenuLabelMass default (measuredDyadicExpertLabels A) L
  have hMeas (j : Fin J) : MeasurableMenuGraph (fun tape => L tape j) := measurableMenuGraph_measuredDyadicNewMenu A hA j
  obtain ⟨hI,hO,hW⟩ := dyadicWeightedMenu_bounds_of_prefix_decay μ default (measuredDyadicExpertLabels A)
    (measurable_measuredDyadicExpertLabels A hA) L hMeas (fun j q => measuredDyadicNewMenu_subset_labels A q.1 j q.2)
    ha (show (0:ℝ)<64 by norm_num) (measuredDyadicNewMenu_width A) h hh hDecay
  let e := Prod.map (dyadicTapeFromSample (X := X) (Y := Y) d J) (id : X×Y → X×Y)
  have hP : MeasurePreserving e ((measuredMenuSetup (dyadicDataSize d J) D (dyadicMenuSeed d J)).prod D) μ := by
    unfold measuredMenuSetup dyadicMenuSeed
    rw [seedMeasure_finiteMeasureSeed]
    exact (measurePreserving_dyadicTapeFromSample d J D).prod (MeasurePreserving.id D)
  have he (p : DyadicMenuSetup X Y d J × (X×Y)) :
      decodedMenuMass (dyadicMenuLabels A default p.1 p.2.1) (dyadicMenuLaw A default p.1 p.2.1) p.2.2 = w (e p) := by
    change menuLabelMass _ _ _ = _
    unfold dyadicMenuLaw dyadicMenuLawOnTape dyadicMenuLabels
    rw [coalescedMenuLaw_labelMass]
    rfl
  have hWFun : (fun p : DyadicMenuSetup X Y d J × (X×Y) => slotWeightedHit
      (dyadicMenuLabels A default p.1 p.2.1) (dyadicMenuLaw A default p.1 p.2.1) (h p.2.1) p.2.2) =
      menuInverseHit w h ∘ e := by
    funext p
    simp only [Function.comp_apply,slotWeightedHit,menuInverseHit,he]
    rfl
  have hOFun : (fun p : DyadicMenuSetup X Y d J × (X×Y) => slotOmittedHit
      (dyadicMenuLabels A default p.1 p.2.1) (dyadicMenuLaw A default p.1 p.2.1) (h p.2.1) p.2.2) =
      menuOmittedHit w h ∘ e := by
    funext p
    simp only [Function.comp_apply,slotOmittedHit,menuOmittedHit,he]
    rfl
  have hOmeas : Measurable (menuOmittedHit w h) := by
    unfold menuOmittedHit
    let M (j : Fin J) (tx : MeasuredDyadicTape X Y d J × X) := L tx.1 j tx.2
    have hG (j : Fin J) : MeasurableSet {p : (MeasuredDyadicTape X Y d J × X) × Y | p.2 ∈ M j p.1} :=
      (hMeas j).preimage ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have hw : Measurable w :=
      (measurable_menuLabelMass_joint (weightedMenuSlotLabels default (measuredDyadicExpertLabels A))
        (weightedMenuSlotLaw measurableStageShare (fun j => (measurableStageShare_pos j).le)
          (measurableStageShare_sum_le J) (measuredDyadicExpertLabels A) M)
        (measurable_weightedMenuSlotLabels default (measuredDyadicExpertLabels A) (measurable_measuredDyadicExpertLabels A hA))
        (measurable_weightedMenuSlotLaw_mass _ _ _ _ _ (measurable_measuredDyadicExpertLabels A hA) hG)).comp
        ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
    exact Measurable.ite ((measurableSet_eq_fun (hh.comp (measurable_fst.comp measurable_snd))
      (measurable_snd.comp measurable_snd)).inter (measurableSet_eq_fun hw measurable_const))
      measurable_const measurable_const
  let ν := (measuredMenuSetup (dyadicDataSize d J) D (dyadicMenuSeed d J)).prod D
  have hIntegral {F : MeasuredDyadicTape X Y d J × (X×Y) → ℝ} (hF : AEStronglyMeasurable F μ) :
      (∫ p, F (e p) ∂ν) = ∫ p, F p ∂μ := by
    have hm : AEStronglyMeasurable F (Measure.map e ν) := by rw [hP.map_eq]; exact hF
    exact (integral_map hP.measurable.aemeasurable hm).symm.trans (by rw [hP.map_eq])
  dsimp only
  rw [hWFun,hOFun]
  refine ⟨hP.integrable_comp_of_integrable hI,?_,?_⟩
  · change (∫ p, menuOmittedHit w h (e p) ∂ν) ≤ _
    rw [hIntegral hOmeas.aestronglyMeasurable]
    exact hO
  · change (∫ p, menuInverseHit w h (e p) ∂ν) ≤ _
    rw [hIntegral hI.aestronglyMeasurable]
    exact hW

end LeanPapers.DirectSums.Risk
