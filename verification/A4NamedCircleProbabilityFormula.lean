import A4NamedCircleProbability

/-! First-order realization of the marked-circle pullback law, with its named
decoder and the completed binary probability graph as parameters. -/

open LeanPapers.DirectSums.Risk A4Probability A4RationalCovers Fol
open scoped bSet Flypitch Classical

noncomputable section

namespace A4MarkedCircle

private abbrev Algebra (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I
private abbrev v {n : ℕ} (i : Fin n) : bounded_term L_ZFC n := bd_var i

/-- Free variables are the decoding graph, its binary source, the circle
event and its proposed preimage. -/
def markedCirclePreimageFormula : bounded_formula L_ZFC 4 :=
  bd_all (bd_biimp (mem' (v 0) (v 4)) (bd_and (mem' (v 0) (v 2))
    (bd_ex (bd_and (mem' (v 0) (v 4)) (mem' (pair' (v 1) (v 0)) (v 2))))))

theorem markedCirclePreimageFormula_realize {I : Type} (S T : Name I) :
    boolean_realize_bounded_formula (S := V (Algebra I))
      (DVec.cons (markedCircleDecodeGraph I) (DVec.cons (binaryCarrier I) (DVec.cons S (DVec.cons T DVec.nil))))
      markedCirclePreimageFormula DVec.nil = (T =ᴮ markedCirclePreimage S) := by
  simp only [markedCirclePreimageFormula,boolean_realize_bounded_formula_biimp,boolean_realize_bounded_formula_and,
    boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_mem',boolean_realize_bounded_formula,
    boolean_realize_bounded_term_pair',boolean_realize_bounded_term,DVec.nth,V_forall,V_exists,
    ← markedCirclePreimage_mem,bSet.bv_eq_unfold']
  simp only [bihimp,himp_eq,_root_.imp,sup_comm]
  apply le_antisymm
  · exact le_inf (le_iInf fun x => (iInf_le _ x).trans inf_le_right)
      (le_iInf fun x => (iInf_le _ x).trans inf_le_left)
  · exact le_iInf (fun x => le_inf (inf_le_right.trans (iInf_le _ x)) (inf_le_left.trans (iInf_le _ x)))

/-- Free variables are the decoding graph, its binary source, the completed
binary probability graph, the circle event and its proposed probability. -/
def markedCircleProbabilityFormula : bounded_formula L_ZFC 5 :=
  bd_ex (bd_and (PaperFormula.instantiate markedCirclePreimageFormula
    (DVec.cons (v 1) (DVec.cons (v 2) (DVec.cons (v 4) (DVec.cons (v 0) DVec.nil)))))
    (mem' (pair' (v 0) (v 5)) (v 3)))

theorem markedCircleProbabilityFormula_realize {I : Type} (S p : Name I) :
    boolean_realize_bounded_formula (S := V (Algebra I))
      (DVec.cons (markedCircleDecodeGraph I) (DVec.cons (binaryCarrier I)
        (DVec.cons (completedBinaryProbabilityGraph I) (DVec.cons S (DVec.cons p DVec.nil)))))
      markedCircleProbabilityFormula DVec.nil =
      (bSet.pair (markedCirclePreimage S) p ∈ᴮ completedBinaryProbabilityGraph I) := by
  simp only [markedCircleProbabilityFormula,boolean_realize_bounded_formula_ex,
    boolean_realize_bounded_formula_and,PaperFormula.realize_instantiate,DVec.map,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_term_pair',
    boolean_realize_bounded_term,DVec.nth,V_exists,markedCirclePreimageFormula_realize]
  apply le_antisymm
  · apply iSup_le
    intro T
    exact bSet.bv_rw'' (ϕ := fun U => bSet.pair U p ∈ᴮ completedBinaryProbabilityGraph I)
      inf_le_left inf_le_right bSet.B_ext_pair_mem_left
  · exact le_iSup_of_le (markedCirclePreimage S) (le_inf bSet.bv_refl le_rfl)

#print axioms markedCirclePreimageFormula_realize
#print axioms markedCircleProbabilityFormula_realize

end A4MarkedCircle
