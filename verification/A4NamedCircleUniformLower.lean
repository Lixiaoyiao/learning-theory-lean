import A4NamedCircleLowerWitnessGates
import A4NamedCircleLowerDyadicCost

/-! Uniform random-model lower bounds from summable conditional failure. -/

open Fol Lattice A4RationalCovers A4SectionRisk A4LearningCuts
open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open MeasureTheory Set
open scoped bSet Flypitch ENNReal Cardinal

noncomputable section

namespace A4MarkedCircle
private abbrev Coordinates : Type := (PSet.card_ex (Cardinal.aleph 2)).Type
private abbrev B := RandomRealProbabilityAlgebra Coordinates
private abbrev T := smallLebesgueCutFamily

/-- The random model forces the existence of a positive constant making
all actual single-task lower cuts true at their scaled thresholds. -/
theorem randomModel_markedCircle_uniformLower : (⊤ : B) ≤ uniformCircleLowerValue T := by
  let V := uniformCircleLowerValue T
  obtain ⟨A,hA,hRep⟩ := (Vᶜ).property
  have he : (ofSet A hA : B) = Vᶜ := Subtype.ext hRep
  let η (k : ℕ) : ℚ := (1/2)^k
  have hη (k : ℕ) : 0 < η k ∧ η k ≤ 1 :=
    ⟨pow_pos (by norm_num) _,pow_le_one₀ (by norm_num) (by norm_num)⟩
  obtain ⟨part,hP,rule,hSub,hCover,hDisj,hRule,hGrid⟩ :=
    markedCircle_lowerFailure_measurable_gates T A hA η hη he.le
  have hNone : (ofSet A hA : B) ≤ ⊥ := randomModel_markedCircle_no_partitioned_summable_named_risks
    A hA part hP hSub hCover hDisj (fun k n => η k * isolatedCircleMass n) rule hRule hGrid
    (fun k => 16 * ((1/2 : ℝ≥0∞)^k)) (fun k n => (namedCircleFailureCost_dyadic k n).le)
    namedCircleFailureCost_dyadic_summable
  have hBot : Vᶜ = ⊥ := bot_unique (he.ge.trans hNone)
  change (⊤ : B) ≤ V
  rw [← compl_compl V,hBot,compl_bot]

/-- Feed the forced uniform lower bound to the same asymptotic sentence
used by the product risk upper bound. A uniform constant may be local. -/
theorem randomModel_markedCircle_asymptotic_of_product {Γ : B} (product : ℕ → RiskCutNames Coordinates)
    (hProduct : ∀ n, Γ ≤ riskUpperValue (product n) (rationalNameTag (2 * prefixProductMassBound n))) :
    let d := sectionLearningRelations product (fun n => markedCircleRiskNames T (n+1)) (fun n => n+1)
    Γ ≤ boolean_realize_bounded_formula (S := V B)
      (DVec.cons d.margin (DVec.cons d.lower (DVec.cons d.upper (DVec.cons d.order
        (DVec.cons d.rationals (DVec.cons d.positiveRationals DVec.nil)))))) learningCutFormula DVec.nil := by
  refine (le_inf le_rfl (le_top.trans randomModel_markedCircle_uniformLower)).trans ?_
  unfold uniformCircleLowerValue
  rw [inf_iSup_eq']
  apply iSup_le
  intro η
  exact markedCircle_asymptotic_of_riskBounds T product η.val η.property.1 η.property.2
    (fun n => inf_le_right.trans (iInf_le _ n)) (fun n => inf_le_left.trans (hProduct n))

#print axioms randomModel_markedCircle_uniformLower
#print axioms randomModel_markedCircle_asymptotic_of_product

end A4MarkedCircle
