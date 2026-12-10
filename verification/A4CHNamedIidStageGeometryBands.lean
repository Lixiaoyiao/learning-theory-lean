import A4CHNamedIidStageGeometryFormula

/-! Evaluation of the geometric stage formulas at arbitrary internal
natural names, expressed on the bands of their checked values. -/

open Fol Lattice A4SectionRisk
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev Tm (n : ℕ) := bounded_term L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : Tm n := bd_var i

private theorem geometryNatBands {P : bSet B → B} (Γ : B) (N : bSet B)
    (hExt : bSet.B_ext P) (hP : P N ≤ N ∈ᴮ bSet.omega) :
    Γ ⊓ P N = ⨆ n : ℕ, (N =ᴮ bSet.of_nat n) ⊓ (Γ ⊓ P (bSet.of_nat n)) := by
  apply le_antisymm
  · calc
      Γ ⊓ P N = (N ∈ᴮ bSet.omega) ⊓ (Γ ⊓ P N) := (inf_eq_right.mpr (inf_le_right.trans hP)).symm
      _ ≤ _ := by
        rw [bSet.mem_unfold,iSup_inf_eq']
        simp only [bSet.omega_bval,bSet.omega_func,top_inf_eq]
        apply iSup_le
        intro i
        refine le_iSup_of_le i.down (le_inf inf_le_left (le_inf (inf_le_right.trans inf_le_left) ?_))
        exact (le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans (hExt N (bSet.of_nat i.down))
  · apply iSup_le
    intro n
    exact le_inf (inf_le_right.trans inf_le_left)
      ((le_inf (bSet.bv_symm inf_le_left) (inf_le_right.trans inf_le_right)).trans (hExt (bSet.of_nat n) N))

private def singleStageNameFirst : F 11 :=
  PaperFormula.instantiate iidSingleStageGeometryFormula
    (.cons (v 1) (.cons (v 2) (.cons (v 3) (.cons (v 4) (.cons (v 5) (.cons (v 6) (.cons (v 7)
      (.cons (v 0) (.cons (v 8) (.cons (v 9) (.cons (v 10) .nil)))))))))))

private def splitStageNameFirst : F 15 :=
  PaperFormula.instantiate iidSplitStageGeometryFormula
    (.cons (v 1) (.cons (v 2) (.cons (v 3) (.cons (v 4) (.cons (v 5) (.cons (v 6) (.cons (v 7)
      (.cons (v 8) (.cons (v 9) (.cons (v 10) (.cons (v 11) (.cons (v 12) (.cons (v 13)
      (.cons (v 14) (.cons (v 0) .nil)))))))))))))))

/-- Exact truth value for mixed sample names. The Boolean value is
zero off the natural-stage bands. -/
theorem iidSingleStageGeometryFormula_realize {Γ : B} (d : ModelRiskCutNames B)
    (N X Y H : bSet B) (hH : Γ ≤ H ⊆ᴮ bSet.functions X Y) :
    Γ ⊓ boolean_realize_bounded_formula (S := V B)
      (iidSingleStageGeometryArguments d N X Y H) iidSingleStageGeometryFormula .nil =
      ⨆ n : ℕ, (N =ᴮ bSet.of_nat n) ⊓ (Γ ⊓ iidSingleStageGeometryValue d n X Y H) := by
  let P (k : bSet B) := boolean_realize_bounded_formula (S := V B)
    (iidSingleStageGeometryArguments d k X Y H) iidSingleStageGeometryFormula .nil
  have hExt : bSet.B_ext P := by
    intro a b
    simpa only [singleStageNameFirst,PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_term,
      DVec.nth,DVec.append,iidStageGeometryFields,iidSingleStageGeometryArguments,P] using
      (B_ext_left_realize_bounded_formula singleStageNameFirst
        ((iidStageGeometryFields d).append (.cons X (.cons Y (.cons H .nil)))) a b)
  have hP : P N ≤ N ∈ᴮ bSet.omega := by
    unfold P
    rw [iidSingleStageGeometryFormula,boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',
      boolean_realize_bounded_term_omega']
    exact inf_le_left
  change Γ ⊓ P N = _
  rw [geometryNatBands Γ N hExt hP]
  apply iSup_congr
  intro n
  exact congrArg ((N =ᴮ bSet.of_nat n) ⊓ ·) (iidSingleStageGeometryFormula_realize_checked d n X Y H hH)

/-- Exact truth value for mixed task-count names, with the same typed
base readouts as the checked realization theorem. -/
theorem iidSplitStageGeometryFormula_realize {Γ : B} (d base : ModelRiskCutNames B) (R : bSet B)
    (hObs : Γ ≤ bSet.is_function (bSet.prod base.targets (bSet.prod base.training base.testing))
      base.obsCarrier base.obsGraph)
    (hLab : Γ ≤ bSet.is_function (bSet.prod base.targets (bSet.prod base.training base.testing))
      base.labelCarrier base.labelGraph) :
    Γ ⊓ boolean_realize_bounded_formula (S := V B)
      (iidSplitStageGeometryArguments d base R) iidSplitStageGeometryFormula .nil =
      ⨆ r : ℕ, (R =ᴮ bSet.of_nat r) ⊓ (Γ ⊓ iidSplitStageGeometryValue d base r) := by
  let P (k : bSet B) := boolean_realize_bounded_formula (S := V B)
    (iidSplitStageGeometryArguments d base k) iidSplitStageGeometryFormula .nil
  have hExt : bSet.B_ext P := by
    intro a b
    simpa only [splitStageNameFirst,PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_term,
      DVec.nth,DVec.append,DVec.concat,iidStageGeometryFields,iidSplitStageGeometryArguments,P] using
      (B_ext_left_realize_bounded_formula splitStageNameFirst
        ((iidStageGeometryFields d).append (iidStageGeometryFields base)) a b)
  have hP : P R ≤ R ∈ᴮ bSet.omega := by
    unfold P
    rw [iidSplitStageGeometryFormula,boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',
      boolean_realize_bounded_term_omega']
    exact inf_le_left
  change Γ ⊓ P R = _
  rw [geometryNatBands Γ R hExt hP]
  apply iSup_congr
  intro n
  exact congrArg ((R =ᴮ bSet.of_nat n) ⊓ ·) (iidSplitStageGeometryFormula_realize_checked d base n hObs hLab)

#print axioms iidSingleStageGeometryFormula_realize
#print axioms iidSplitStageGeometryFormula_realize

end A4CH

