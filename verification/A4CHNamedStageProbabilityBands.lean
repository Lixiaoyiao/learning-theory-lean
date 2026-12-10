import A4CHNamedSingleStageProbabilityFormula

/-! Use the literal single and split stage probability specifications
on any Boolean band of an internal natural-number name. -/

open A4Borel A4BooleanReal A4SectionRisk Lattice Fol
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def iidStageProbabilityFieldsEq (d ref : ModelRiskCutNames B) : B :=
  (d.trainNull =ᴮ ref.trainNull) ⊓ ((d.testComplete =ᴮ ref.testComplete) ⊓
    ((d.trainComplete =ᴮ ref.trainComplete) ⊓ ((d.testMeasure =ᴮ ref.testMeasure) ⊓
      (d.trainMeasure =ᴮ ref.trainMeasure))))

private theorem probabilityFormula_on_eq {D : B} {n : ℕ} (f : bounded_formula L_ZFC n) (p q : DVec (bSet B) n)
    (he : ∀ i : Fin n, D ≤ p.nth' i =ᴮ q.nth' i) :
    (D ≤ boolean_realize_bounded_formula (S := V B) p f .nil) ↔
      D ≤ boolean_realize_bounded_formula (S := V B) q f .nil := by
  constructor
  · intro hp
    exact (le_inf (le_iInf he) hp).trans
      (boolean_realize_bounded_formula_congr (inferInstance : Nonempty (V B)) p q f .nil)
  · intro hq
    exact (le_inf (le_iInf fun i => bSet.bv_symm (he i)) hq).trans
      (boolean_realize_bounded_formula_congr (inferInstance : Nonempty (V B)) q p f .nil)

theorem namedSingleStageProbabilityFormula_iff_reference_on_band {G D : B} {X σ g N k : bSet B}
    (base : NamedProbabilityCutReading G X σ g N) (P : NamedIidProductSeries base) (hBase : G ≤ bSet.is_func g)
    (hIn : G ≤ ⨅ x : bSet B, (x ∈ᴮ X) ⟹ (({x} : bSet B) ∈ᴮ σ))
    (hDG : D ≤ G) (n : ℕ) (hk : D ≤ k =ᴮ bSet.of_nat n) (d names : ModelRiskCutNames B) :
    let K := namedIidTrainingRiskLaws_of_series base P hIn n names
    (D ≤ boolean_realize_bounded_formula (S := V B)
      (namedSingleStageProbabilityArguments d k X σ g) namedSingleStageProbabilityFormula .nil) ↔
    D ≤ iidStageProbabilityFieldsEq d K.d := by
  let p := namedSingleStageProbabilityArguments d k X σ g
  let q := namedSingleStageProbabilityArguments d (bSet.of_nat n) X σ g
  have h : ∀ i : Fin 14, D ≤ p.nth' i =ᴮ q.nth' i := by
    intro i
    fin_cases i <;> first | exact hk | exact bSet.bv_refl
  exact (probabilityFormula_on_eq _ p q h).trans
    (namedSingleStageProbabilityFormula_iff_reference_checked base P hBase hIn hDG n d names)

set_option maxHeartbeats 950000 in
/-- The base stage's carriers and probability names may themselves
agree with the chosen global base only on the condition in question. -/
theorem namedSplitStageProbabilityFormula_iff_reference_on_band {G D : B}
    {S X σ τ tg tn xg xn k : bSet B}
    (train : NamedProbabilityCutReading G S σ tg tn) (test : NamedProbabilityCutReading G X τ xg xn)
    (T : NamedIidProductSeries train) (U : NamedIidProductSeries test)
    (hT : G ≤ bSet.is_func tg) (hU : G ≤ bSet.is_func xg) (hDG : D ≤ G) (r : ℕ)
    (hk : D ≤ k =ᴮ bSet.of_nat r) (d base names : ModelRiskCutNames B)
    (hS : D ≤ base.training =ᴮ S) (hX : D ≤ base.testing =ᴮ X)
    (hσ : D ≤ base.trainComplete =ᴮ σ) (hτ : D ≤ base.testComplete =ᴮ τ)
    (htg : D ≤ base.trainMeasure =ᴮ tg) (hxg : D ≤ base.testMeasure =ᴮ xg) :
    let L := namedSplitIidRiskLaws_of_series train test T U r names
    (D ≤ boolean_realize_bounded_formula (S := V B)
      (namedSplitStageProbabilityArguments d k base.training base.testing base.trainComplete
        base.testComplete base.trainMeasure base.testMeasure) namedSplitStageProbabilityFormula .nil) ↔
    D ≤ iidStageProbabilityFieldsEq d L.d := by
  let p := namedSplitStageProbabilityArguments d k base.training base.testing base.trainComplete
    base.testComplete base.trainMeasure base.testMeasure
  let q := namedSplitStageProbabilityArguments d (bSet.of_nat r) S X σ τ tg xg
  have h : ∀ i : Fin 17, D ≤ p.nth' i =ᴮ q.nth' i := by
    intro i
    fin_cases i <;> first | exact hk | exact hS | exact hX | exact hσ | exact hτ | exact htg | exact hxg | exact bSet.bv_refl
  exact (probabilityFormula_on_eq _ p q h).trans
    (namedSplitStageProbabilityFormula_iff_reference_checked train test T U hT hU hDG r d names)

#print axioms namedSingleStageProbabilityFormula_iff_reference_on_band
#print axioms namedSplitStageProbabilityFormula_iff_reference_on_band
end A4CH
