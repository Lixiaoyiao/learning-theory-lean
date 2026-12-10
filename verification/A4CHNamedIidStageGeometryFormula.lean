import A4CHNamedSplitReadoutFormula
import A4SectionRiskCuts

/-! First-order constraints on all seven geometric fields of the
single-stage and split-product learning experiments. -/

open Fol Lattice A4SectionRisk
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev Tm (n : ℕ) := bounded_term L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : Tm n := bd_var i

/-- The seven geometric fields, in the same order as the first seven
arguments of the risk formula. -/
def iidStageGeometryFields (d : ModelRiskCutNames B) : DVec (bSet B) 7 :=
  .cons d.obsGraph (.cons d.labelGraph (.cons d.obsCarrier (.cons d.labelCarrier
    (.cons d.targets (.cons d.training (.cons d.testing .nil))))))

private theorem andOn {Γ a b a' b' : B}
    (ha : Γ ⊓ a = Γ ⊓ a') (hb : Γ ⊓ b = Γ ⊓ b') :
    Γ ⊓ (a ⊓ b) = Γ ⊓ (a' ⊓ b') := by
  have fact (u w : B) : Γ ⊓ (u ⊓ w) = (Γ ⊓ u) ⊓ (Γ ⊓ w) :=
    le_antisymm (le_inf (le_inf inf_le_left (inf_le_right.trans inf_le_left))
      (le_inf inf_le_left (inf_le_right.trans inf_le_right)))
      (le_inf (inf_le_left.trans inf_le_left)
        (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)))
  rw [fact a b, fact a' b',ha,hb]

private def singleReadout {n : ℕ} (training : Bool) (g m H X Y : Tm n) : F n :=
  PaperFormula.instantiate (iidStageReadoutFormula training)
    (.cons g (.cons m (.cons H (.cons X (.cons Y .nil)))))

private def finiteRecords {n : ℕ} (S m X : Tm n) : F n :=
  PaperFormula.instantiate finiteRecordSpaceFormula (.cons S (.cons m (.cons X .nil)))

/-- Seven geometric fields followed by the sample size, the input
carrier, the label carrier, and the target class. -/
def iidSingleStageGeometryFormula : F 11 :=
  bd_and (mem' (v 7) ω')
    (bd_and (singleReadout true (v 0) (v 7) (v 10) (v 8) (v 9))
      (bd_and (singleReadout false (v 1) (v 7) (v 10) (v 8) (v 9))
        (bd_and (finiteRecords (v 2) (v 7) (v 9))
          (bd_and (bd_equal (v 3) (v 9))
            (bd_and (bd_equal (v 4) (v 10))
              (bd_and (finiteRecords (v 5) (v 7) (v 8)) (bd_equal (v 6) (v 8))))))))

def iidSingleStageGeometryArguments (d : ModelRiskCutNames B) (n X Y H : bSet B) :
    DVec (bSet B) 11 :=
  (iidStageGeometryFields d).append (.cons n (.cons X (.cons Y (.cons H .nil))))

def iidSingleStageGeometryValue (d : ModelRiskCutNames B) (n : ℕ) (X Y H : bSet B) : B :=
  (d.obsGraph =ᴮ namedJointObservationGraph n H X Y) ⊓
    ((d.labelGraph =ᴮ namedJointLabelGraph H (namedIidTrainingTuple X n) X Y) ⊓
      ((d.obsCarrier =ᴮ namedIidTrainingTuple Y n) ⊓ ((d.labelCarrier =ᴮ Y) ⊓
        ((d.targets =ᴮ H) ⊓ ((d.training =ᴮ namedIidTrainingTuple X n) ⊓ (d.testing =ᴮ X))))))

theorem iidSingleStageGeometryFormula_realize_checked {Γ : B} (d : ModelRiskCutNames B)
    (n : ℕ) (X Y H : bSet B) (hH : Γ ≤ H ⊆ᴮ bSet.functions X Y) :
    Γ ⊓ boolean_realize_bounded_formula (S := V B)
      (iidSingleStageGeometryArguments d (bSet.of_nat n) X Y H) iidSingleStageGeometryFormula .nil =
      Γ ⊓ iidSingleStageGeometryValue d n X Y H := by
  simp only [iidSingleStageGeometryArguments,iidStageGeometryFields,DVec.append,iidSingleStageGeometryFormula,
    singleReadout,finiteRecords,PaperFormula.realize_instantiate,DVec.map,finiteRecordSpaceFormula_realize_checked,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',boolean_realize_bounded_term_omega',
    boolean_realize_bounded_term,boolean_realize_bounded_formula,DVec.nth,V_eq,top_inf_eq,
    top_le_iff.mp (bSet.of_nat_mem_omega (Γ := (⊤ : B))),iidSingleStageGeometryValue]
  exact andOn (iidStageReadoutFormula_realize_checked true n d.obsGraph H X Y hH)
    (andOn (iidStageReadoutFormula_realize_checked false n d.labelGraph H X Y hH) rfl)

private def splitReadout {n : ℕ} (G m H S X Y g : Tm n) : F n :=
  PaperFormula.instantiate splitIidReadoutFormula
    (.cons G (.cons m (.cons H (.cons S (.cons X (.cons Y (.cons g .nil)))))))

private def nestedRecords {n : ℕ} (S m X : Tm n) : F n :=
  PaperFormula.instantiate iidNestedCarrierFormula (.cons S (.cons m (.cons X .nil)))

/-- Product fields, base fields, then the number of independent tasks. -/
def iidSplitStageGeometryFormula : F 15 :=
  bd_and (mem' (v 14) ω')
    (bd_and (splitReadout (v 0) (v 14) (v 11) (v 12) (v 13) (v 9) (v 7))
      (bd_and (splitReadout (v 1) (v 14) (v 11) (v 12) (v 13) (v 10) (v 8))
        (bd_and (nestedRecords (v 2) (v 14) (v 9))
          (bd_and (nestedRecords (v 3) (v 14) (v 10))
            (bd_and (nestedRecords (v 4) (v 14) (v 11))
              (bd_and (nestedRecords (v 5) (v 14) (v 12))
                (nestedRecords (v 6) (v 14) (v 13))))))))

def iidSplitStageGeometryArguments (d base : ModelRiskCutNames B) (r : bSet B) :
    DVec (bSet B) 15 :=
  (iidStageGeometryFields d).append ((iidStageGeometryFields base).concat r)

def iidSplitStageGeometryValue (d base : ModelRiskCutNames B) (r : ℕ) : B :=
  (d.obsGraph =ᴮ namedSplitProductReadoutGraph r base.targets base.training base.testing base.obsCarrier base.obsGraph) ⊓
    ((d.labelGraph =ᴮ namedSplitProductReadoutGraph r base.targets base.training base.testing base.labelCarrier base.labelGraph) ⊓
      ((d.obsCarrier =ᴮ namedIidCarrier r base.obsCarrier) ⊓ ((d.labelCarrier =ᴮ namedIidCarrier r base.labelCarrier) ⊓
        ((d.targets =ᴮ namedIidCarrier r base.targets) ⊓
          ((d.training =ᴮ namedIidCarrier r base.training) ⊓ (d.testing =ᴮ namedIidCarrier r base.testing))))))

theorem iidSplitStageGeometryFormula_realize_checked {Γ : B} (d base : ModelRiskCutNames B) (r : ℕ)
    (hObs : Γ ≤ bSet.is_function (bSet.prod base.targets (bSet.prod base.training base.testing))
      base.obsCarrier base.obsGraph)
    (hLab : Γ ≤ bSet.is_function (bSet.prod base.targets (bSet.prod base.training base.testing))
      base.labelCarrier base.labelGraph) :
    Γ ⊓ boolean_realize_bounded_formula (S := V B)
      (iidSplitStageGeometryArguments d base (bSet.of_nat r)) iidSplitStageGeometryFormula .nil =
      Γ ⊓ iidSplitStageGeometryValue d base r := by
  simp only [iidSplitStageGeometryArguments,iidStageGeometryFields,DVec.append,DVec.concat,iidSplitStageGeometryFormula,
    splitReadout,nestedRecords,PaperFormula.realize_instantiate,DVec.map,iidNestedCarrierFormula_realize_checked,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',boolean_realize_bounded_term_omega',
    boolean_realize_bounded_term,DVec.nth,top_inf_eq,top_le_iff.mp (bSet.of_nat_mem_omega (Γ := (⊤ : B))),
    iidSplitStageGeometryValue]
  exact andOn (splitIidReadoutFormula_realize_checked r d.obsGraph base.targets base.training base.testing
      base.obsCarrier base.obsGraph hObs)
    (andOn (splitIidReadoutFormula_realize_checked r d.labelGraph base.targets base.training base.testing
      base.labelCarrier base.labelGraph hLab) rfl)

#print axioms iidSingleStageGeometryFormula_realize_checked
#print axioms iidSplitStageGeometryFormula_realize_checked

end A4CH

