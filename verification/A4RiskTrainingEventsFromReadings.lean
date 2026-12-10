import A4RiskCompletedMeasurePreimage

/-! Follow a completed probability lookup through the actual inverse
record map, including lookup at zero on the entire null ideal. -/

open Lattice A4CH A4Borel
open scoped bSet Flypitch Classical

noncomputable section
namespace A4SectionRisk

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem TrainingEventsForward.of_preimage_mass {G : B} {a b : ModelRiskCutNames B}
    (R : TrainingRowLink G a.training b.training)
    (μ : NamedProbabilityCutReading G a.training a.trainComplete a.trainMeasure a.trainNull)
    (ν : NamedProbabilityCutReading G b.training b.trainComplete b.trainMeasure b.trainNull)
    (hμ : G ≤ bSet.is_func a.trainMeasure) (g : bSet B)
    (hG : G ≤ bSet.is_func g)
    (hPair : ∀ s t : bSet B, R.related s t ≤ bSet.pair t s ∈ᴮ g)
    (hLaw : ∀ (D : B) (E : bSet B), D ≤ G → D ≤ E ∈ᴮ a.trainComplete →
      let F := namedPreimage g b.training E
      (D ≤ F ∈ᴮ b.trainComplete) ∧ (D ≤ μ.mass E =ᴮ ν.mass F)) :
    TrainingEventsForward a b R := by
  constructor
  intro D E hD hE
  let F := namedPreimage g b.training E
  have h := hLaw D E hD hE
  refine ⟨F,h.1,namedPreimage_subset g b.training E,?_,?_,?_⟩
  · intro s t
    let C := (D ⊓ ((s ∈ᴮ a.training) ⊓ (t ∈ᴮ b.training))) ⊓ R.related s t
    have hCG : C ≤ G := inf_le_left.trans (inf_le_left.trans hD)
    have ht : C ≤ t ∈ᴮ b.training := inf_le_left.trans (inf_le_right.trans inf_le_right)
    have hr : C ≤ bSet.pair t s ∈ᴮ g := inf_le_right.trans (hPair s t)
    have e := namedPreimage_value_on (U := E) (hCG.trans hG) ht hr
    exact le_inf (_root_.deduction.mp (e.symm.le.trans inf_le_right))
      (_root_.deduction.mp (e.le.trans inf_le_right))
  · intro p
    let C := D ⊓ (bSet.pair E p ∈ᴮ a.trainMeasure)
    have hAt : C ≤ p =ᴮ μ.mass E :=
      bSet.eq_of_is_func_of_eq (inf_le_left.trans (hD.trans hμ)) bSet.bv_refl inf_le_right
        (inf_le_left.trans ((le_inf hD hE).trans (μ.lookup E)))
    have he := bSet.bv_trans hAt (inf_le_left.trans h.2)
    exact bSet.mem_congr (bSet.pair_congr bSet.bv_refl (bSet.bv_symm he)) bSet.bv_refl
      (inf_le_left.trans ((le_inf hD h.1).trans (ν.lookup F)))
  · have h0 := (le_inf inf_le_left inf_le_right).trans
      (le_bihimp_iff.mp ((le_inf hD hE).trans (μ.null_iff E))).1
    have hF0 := bSet.bv_trans (bSet.bv_symm (inf_le_left.trans h.2)) h0
    exact (le_inf inf_le_left hF0).trans (le_bihimp_iff.mp ((le_inf hD h.1).trans (ν.null_iff F))).2

#print axioms TrainingEventsForward.of_preimage_mass
end A4SectionRisk
