import A4RiskTrainingEventsFromReadings

/-! A completed training event can be moved by a named inverse map
directly from the verified probability lookup conditions. -/

open A4CH Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4SectionRisk

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem TrainingEventsForward.of_preimage_lookups {G : B} {a b : ModelRiskCutNames B}
    (R : TrainingRowLink G a.training b.training) (g : bSet B)
    (hG : G ≤ bSet.is_func g)
    (hPair : ∀ s t : bSet B, R.related s t ≤ bSet.pair t s ∈ᴮ g)
    (law : ∀ (D : B) (E : bSet B), D ≤ G → D ≤ E ∈ᴮ a.trainComplete →
      let F := namedPreimage g b.training E
      (D ≤ F ∈ᴮ b.trainComplete) ∧
      (∀ p : bSet B, D ⊓ (bSet.pair E p ∈ᴮ a.trainMeasure) ≤ bSet.pair F p ∈ᴮ b.trainMeasure) ∧
      (D ⊓ (E ∈ᴮ a.trainNull) ≤ F ∈ᴮ b.trainNull)) :
    TrainingEventsForward a b R := by
  constructor
  intro D E hD hE
  let F := namedPreimage g b.training E
  have e := law D E hD hE
  refine ⟨F,e.1,namedPreimage_subset g b.training E,?_,e.2.1,e.2.2⟩
  intro s t
  let C := (D ⊓ ((s ∈ᴮ a.training) ⊓ (t ∈ᴮ b.training))) ⊓ R.related s t
  have hCG : C ≤ G := inf_le_left.trans (inf_le_left.trans hD)
  have ht : C ≤ t ∈ᴮ b.training := inf_le_left.trans (inf_le_right.trans inf_le_right)
  have hr : C ≤ bSet.pair t s ∈ᴮ g := inf_le_right.trans (hPair s t)
  have he := namedPreimage_value_on (U := E) (hCG.trans hG) ht hr
  exact le_inf (_root_.deduction.mp (he.symm.le.trans inf_le_right))
    (_root_.deduction.mp (he.le.trans inf_le_right))

end A4SectionRisk
