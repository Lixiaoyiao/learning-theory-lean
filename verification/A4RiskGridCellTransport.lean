import A4CHRiskEnumeration
import A4RiskCutRelabeling

/-! Transport the actual finite-grid test by preserving the mass of
each probability cell. The grid trace itself needs no changes. -/

open Lattice A4SectionRisk
open scoped bSet Flypitch Classical

noncomputable section
namespace A4SectionRisk
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

open private ctxInf ctxImp ctxIInf ctxISup from A4CHRiskEnumeration

/-- The names used in the trace after the cell mass has been read. -/
structure GridTraceAgreement (G : B) (a b : ModelRiskCutNames B) : Prop where
  reals : G ≤ a.reals =ᴮ b.reals
  order : G ≤ a.natOrder =ᴮ b.natOrder
  successor : G ≤ a.succ =ᴮ b.succ
  weightedAddition : G ≤ a.addWeight =ᴮ b.addWeight
  natZero : G ≤ a.natZero =ᴮ b.natZero
  realZero : G ≤ a.realZero =ᴮ b.realZero
  margin : G ≤ a.gridLess =ᴮ b.gridLess

private theorem mem_eq_on {G : B} {x C D : bSet B} (h : G ≤ C =ᴮ D) :
    G ⊓ (x ∈ᴮ C) = G ⊓ (x ∈ᴮ D) :=
  le_antisymm (le_inf inf_le_left (bSet.mem_congr bSet.bv_refl (inf_le_left.trans h) inf_le_right))
    (le_inf inf_le_left (bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans h)) inf_le_right))

private theorem pair_mem_eq_on {G : B} {x y t w C : bSet B} (h : G ≤ x =ᴮ y) (h' : G ≤ t =ᴮ w) :
    G ⊓ (bSet.pair x t ∈ᴮ C) = G ⊓ (bSet.pair y w ∈ᴮ C) :=
  le_antisymm (le_inf inf_le_left (bSet.mem_congr
    (bSet.pair_congr (inf_le_left.trans h) (inf_le_left.trans h')) bSet.bv_refl inf_le_right))
    (le_inf inf_le_left (bSet.mem_congr
    (bSet.bv_symm (bSet.pair_congr (inf_le_left.trans h) (inf_le_left.trans h'))) bSet.bv_refl inf_le_right))

/-- The graph read for the mass of an exact success-probability cell. -/
def ruleCellMass (a : ModelRiskCutNames B) (f t m j p : bSet B) : B :=
  gridCellProbabilityValue f a.obsGraph a.labelGraph a.obsCarrier a.labelCarrier t a.training a.testing
    a.testMeasure a.reals a.floor m j a.trainMeasure p

private def ruleGridRecurrence (a : ModelRiskCutNames B) (f t m trace : bSet B) : B :=
  gridRecurrenceValue f a.obsGraph a.labelGraph a.obsCarrier a.labelCarrier t a.training a.testing
    a.testMeasure a.reals a.floor m a.trainMeasure a.natOrder a.succ a.addWeight trace

private theorem ruleGridRecurrence_eq_on {G : B} {a b : ModelRiskCutNames B}
    (arith : GridTraceAgreement G a b) (f g t u m trace : bSet B)
    (cells : ∀ j p : bSet B, G ⊓ ruleCellMass a f t m j p = G ⊓ ruleCellMass b g u m j p) :
    G ⊓ ruleGridRecurrence a f t m trace = G ⊓ ruleGridRecurrence b g u m trace := by
  unfold ruleGridRecurrence gridRecurrenceValue
  apply ctxIInf
  intro j
  apply ctxImp rfl
  apply ctxImp (mem_eq_on arith.order)
  apply ctxISup
  intro k
  apply ctxInf rfl
  apply ctxISup
  intro p
  apply ctxInf (mem_eq_on arith.reals)
  apply ctxISup
  intro v
  apply ctxInf (mem_eq_on arith.reals)
  apply ctxISup
  intro w
  apply ctxInf (mem_eq_on arith.reals)
  exact ctxInf (ctxInf (mem_eq_on arith.successor) rfl)
    (ctxInf (cells j p) (mem_eq_on arith.weightedAddition))

private def ruleProbabilityGrid (a : ModelRiskCutNames B) (f t m sum : bSet B) : B :=
  probabilityGridValue f a.obsGraph a.labelGraph a.obsCarrier a.labelCarrier t a.training a.testing
    a.testMeasure a.reals a.floor m a.trainMeasure a.natOrder a.succ a.addWeight a.natZero a.realZero sum

private theorem ruleProbabilityGrid_eq_on {G : B} {a b : ModelRiskCutNames B}
    (arith : GridTraceAgreement G a b) (f g t u m sum : bSet B)
    (cells : ∀ j p : bSet B, G ⊓ ruleCellMass a f t m j p = G ⊓ ruleCellMass b g u m j p) :
    G ⊓ ruleProbabilityGrid a f t m sum = G ⊓ ruleProbabilityGrid b g u m sum := by
  unfold ruleProbabilityGrid probabilityGridValue
  apply ctxISup
  intro trace
  apply ctxISup
  intro k
  apply ctxInf rfl
  exact ctxInf (ctxInf rfl (pair_mem_eq_on arith.natZero arith.realZero))
    (ctxInf (ctxInf (mem_eq_on arith.successor) rfl)
      (ruleGridRecurrence_eq_on arith f g t u m trace cells))

theorem gridBelow_eq_on_of_cell_masses {G : B} {a b : ModelRiskCutNames B}
    (arith : GridTraceAgreement G a b) (f g t u m q : bSet B)
    (cells : ∀ j p : bSet B, G ⊓ ruleCellMass a f t m j p = G ⊓ ruleCellMass b g u m j p) :
    G ⊓ a.below f t m q = G ⊓ b.below g u m q := by
  unfold ModelRiskCutNames.below gridBelowValue
  apply ctxISup
  intro sum
  exact ctxInf (mem_eq_on arith.reals)
    (ctxInf (ruleProbabilityGrid_eq_on arith f g t u m sum cells) (mem_eq_on arith.margin))

#print axioms gridBelow_eq_on_of_cell_masses
end A4SectionRisk
