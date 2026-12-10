import A4FirstOrderDedekindProduct
import A4FirstOrderBoundRoundedCutCarrier

/-! The project probability multiplication graph is the graph of the
internal nonnegative Dedekind product on rounded-cut inputs. -/

open Fol Lattice A4BooleanReal
open scoped bSet Flypitch

noncomputable section
namespace A4NaturalFormula

open private forall_iff_mem_eq from A4FirstOrderNaturalArithmetic

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : bounded_term L_ZFC n := bd_var i

private def probabilityCutProductEntryFormula : F 2 :=
  let equalKey : F 5 := bd_equal (v 3) (pair' (pair' (v 2) (v 1)) (v 0))
  let equalValue : F 5 := PaperFormula.instantiate nonnegativeDedekindProductFormula
    (.cons (v 2) (.cons (v 1) (.cons (v 0) .nil)))
  bd_ex (bd_and (mem' (v 0) (v 2))
    (bd_ex (bd_and (mem' (v 0) (v 3)) (bd_ex (bd_and equalKey equalValue)))))

private theorem probabilityCutProductEntryFormula_realize (z : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons z (.cons (roundedCutCarrier B) .nil))
      probabilityCutProductEntryFormula DVec.nil = (z ∈ᴮ A4CH.namedProbabilityCutProductGraph B) := by
  simp only [probabilityCutProductEntryFormula,boolean_realize_bounded_formula_ex,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',PaperFormula.realize_instantiate,
    DVec.map,boolean_realize_bounded_formula,boolean_realize_bounded_term_pair',
    boolean_realize_bounded_term,DVec.nth,V_eq,V_exists,nonnegativeDedekindProductFormula_realize]
  let R := roundedCutCarrier B
  let G := A4CH.namedProbabilityCutProductGraph B
  change (⨆ C : bSet B, (C ∈ᴮ R) ⊓ ⨆ D : bSet B, (D ∈ᴮ R) ⊓ ⨆ E : bSet B,
      (z =ᴮ bSet.pair (bSet.pair C D) E) ⊓ (E =ᴮ A4CH.nonnegativeMulCut C D)) = (z ∈ᴮ G)
  apply le_antisymm
  · simp only [inf_iSup_eq']
    apply iSup_le
    intro C
    apply iSup_le
    intro D
    apply iSup_le
    intro E
    let row := bSet.pair (bSet.pair C D) E
    let Γ := (C ∈ᴮ R) ⊓ ((D ∈ᴮ R) ⊓ ((z =ᴮ row) ⊓ (E =ᴮ A4CH.nonnegativeMulCut C D)))
    have hC : Γ ≤ C ∈ᴮ R := inf_le_left
    have hD : Γ ≤ D ∈ᴮ R := inf_le_right.trans inf_le_left
    have hz : Γ ≤ z =ᴮ row := inf_le_right.trans (inf_le_right.trans inf_le_left)
    have hv : Γ ≤ E =ᴮ A4CH.nonnegativeMulCut C D :=
      inf_le_right.trans (inf_le_right.trans inf_le_right)
    have hg : Γ ≤ row ∈ᴮ G :=
      (A4CH.namedProbabilityCutProductGraph_table (B := B) ⊤).complete Γ C D E le_top hC hD (bSet.bv_symm hv)
    exact bSet.mem_congr (bSet.bv_symm hz) bSet.bv_refl hg
  · rw [bSet.mem_unfold]
    apply iSup_le
    intro i
    let C := R.func i.1
    let D := R.func i.2
    let E := A4CH.nonnegativeMulCut C D
    let Δ := (R.bval i.1 ⊓ R.bval i.2) ⊓ (z =ᴮ bSet.pair (bSet.pair C D) E)
    have hC : Δ ≤ C ∈ᴮ R :=
      bSet.mem_mk'' (x := R) (a := i.1) (inf_le_left.trans inf_le_left)
    have hD : Δ ≤ D ∈ᴮ R :=
      bSet.mem_mk'' (x := R) (a := i.2) (inf_le_left.trans inf_le_right)
    have hz : Δ ≤ z =ᴮ bSet.pair (bSet.pair C D) E := inf_le_right
    exact le_iSup_of_le C (le_inf hC (le_iSup_of_le D (le_inf hD (le_iSup_of_le E
      (le_inf hz (le_top.trans bSet.bv_refl))))))

/-- The probability multiplication graph. The second argument is the
carrier of real cuts, which is characterized independently. -/
def probabilityCutProductGraphWithRealsFormula : F 2 :=
  bd_all (bd_biimp (mem' (v 0) (v 1))
    (PaperFormula.instantiate probabilityCutProductEntryFormula
      (.cons (v 0) (.cons (v 2) .nil))))

theorem probabilityCutProductGraphWithRealsFormula_realize (G : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons G (.cons (roundedCutCarrier B) .nil))
      probabilityCutProductGraphWithRealsFormula DVec.nil = (G =ᴮ A4CH.namedProbabilityCutProductGraph B) := by
  simp only [probabilityCutProductGraphWithRealsFormula,bd_biimp,PaperFormula.realize_instantiate,DVec.map,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',boolean_realize_bounded_formula,
    boolean_realize_bounded_term,DVec.nth,V_forall,probabilityCutProductEntryFormula_realize]
  exact forall_iff_mem_eq _ _

private def realsFirstProbabilityCutProductGraph : F 2 :=
  PaperFormula.instantiate probabilityCutProductGraphWithRealsFormula
    (.cons (v 1) (.cons (v 0) .nil))

/-- The unique probability-cut multiplication graph, with the
rounded-cut carrier and all arithmetic witnesses bound. -/
def probabilityCutProductGraphFormula : F 1 :=
  bd_ex (bd_and
    (PaperFormula.instantiate boundRoundedCutCarrierFormula (.cons (v 0) .nil))
    realsFirstProbabilityCutProductGraph)

theorem probabilityCutProductGraphFormula_realize (G : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons G .nil)
      probabilityCutProductGraphFormula DVec.nil = (G =ᴮ A4CH.namedProbabilityCutProductGraph B) := by
  let R := roundedCutCarrier B
  have he := B_ext_left_realize_bounded_formula realsFirstProbabilityCutProductGraph (DVec.cons G DVec.nil)
  have hc : boolean_realize_bounded_formula (S := V B) (.cons R (.cons G .nil))
      realsFirstProbabilityCutProductGraph DVec.nil = (G =ᴮ A4CH.namedProbabilityCutProductGraph B) := by
    simp only [realsFirstProbabilityCutProductGraph,PaperFormula.realize_instantiate,DVec.map,
      boolean_realize_bounded_term,DVec.nth,R,probabilityCutProductGraphWithRealsFormula_realize]
  simp only [probabilityCutProductGraphFormula,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_and,
    PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_term,DVec.nth,
    boundRoundedCutCarrierFormula_realize,V_exists]
  rw [← hc]
  exact le_antisymm (iSup_le fun S => he S R)
    (le_iSup_of_le R (le_inf (le_top.trans bSet.bv_refl) le_rfl))

#print axioms probabilityCutProductGraphWithRealsFormula_realize
#print axioms probabilityCutProductGraphFormula_realize

end A4NaturalFormula
