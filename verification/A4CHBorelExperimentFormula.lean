import A4CHBinarySubspaceBorelFormula

/-! First-order validity of a pair of binary Borel spaces, a nonempty
concept class and two internal schedules. -/

open Fol Lattice A4Borel
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev T (n : ℕ) := bounded_term L_ZFC n
private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : T n := bd_var i

/-- The free variables are the proposed graph, codomain, and domain.
Totality, uniqueness, and the restriction on graph elements are all required. -/
def typedFunctionFormula : F 3 :=
  bd_and is_func'_f (bd_all (bd_imp (mem' (v 0) (v 1))
    (bd_ex (bd_and (mem' (v 0) (v 4))
      (bd_ex (bd_and (mem' (v 0) (v 4)) (bd_equal (v 2) (pair' (v 1) (v 0)))))))))

theorem typedFunctionFormula_realize (f Y X : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons f (.cons Y (.cons X .nil)))
      typedFunctionFormula .nil = bSet.is_function X Y f := by
  simp only [typedFunctionFormula,boolean_realize_bounded_formula_and,realize_is_func'_f,
    boolean_realize_bounded_formula,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_term_pair',boolean_realize_bounded_term,DVec.nth,V_exists,V_forall,V_eq]
  congr 1
  rw [bSet.subset_unfold']
  apply iInf_congr
  intro z
  congr 1
  apply le_antisymm
  · apply iSup_le
    intro x
    rw [inf_iSup_eq']
    apply iSup_le
    intro y
    exact bSet.mem_congr (bSet.bv_symm (inf_le_right.trans inf_le_right)) bSet.bv_refl
      (bSet.prod_mem inf_le_left (inf_le_right.trans inf_le_left))
  · obtain ⟨x,hx,y,hy,he⟩ := bSet.mem_prod_iff₂.mp
      (le_rfl : (z ∈ᴮ bSet.prod X Y) ≤ _)
    exact le_iSup_of_le x (le_inf hx (le_iSup_of_le y (le_inf hy he)))

/-- The free variables are H, X, Y, and their two Borel families. -/
def borelConceptClassFormula : F 5 :=
  bd_and (bd_ex (mem' (v 0) (v 1)))
    (bd_all (bd_imp (mem' (v 0) (v 1)) (bd_and
      (PaperFormula.instantiate typedFunctionFormula (.cons (v 0) (.cons (v 3) (.cons (v 2) .nil))))
      (PaperFormula.instantiate conceptMeasurableFormula
        (.cons (v 0) (.cons (v 2) (.cons (v 4) (.cons (v 5) .nil))))))))

def borelConceptClassValue (H X Y σ τ : bSet B) : B :=
  bSet.exists_mem H ⊓ ⨅ h : bSet B, (h ∈ᴮ H) ⟹
    (bSet.is_function X Y h ⊓ conceptMeasurableValue h X σ τ)

theorem borelConceptClassFormula_realize (H X Y σ τ : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (.cons H (.cons X (.cons Y (.cons σ (.cons τ .nil))))) borelConceptClassFormula .nil =
      borelConceptClassValue H X Y σ τ := by
  simp only [borelConceptClassFormula,borelConceptClassValue,bSet.exists_mem,
    PaperFormula.realize_instantiate,DVec.map,typedFunctionFormula_realize,conceptMeasurableFormula_realize,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_formula,boolean_realize_bounded_term,DVec.nth,V_exists,V_forall]

theorem borelConceptClassValue_binary (H X Y : bSet B) :
    borelConceptClassValue H X Y (namedBinarySubspaceBorel X) (namedBinarySubspaceBorel Y) =
      bSet.exists_mem H ⊓ (H ⊆ᴮ namedBorelConcepts X Y
        (namedBinarySubspaceGenerators X) (namedBinarySubspaceGenerators Y)) := by
  simp only [borelConceptClassValue,bSet.subset_unfold',namedBorelConcepts_mem_function,namedBinarySubspaceBorel]

/-- The free variables are the two actual functions prescribing sample
size and repeat count at a stage. Both map naturals to naturals, and the
repeat count is positive. -/
def iidScheduleFormula : F 2 :=
  bd_and (bd_and
    (PaperFormula.instantiate typedFunctionFormula (.cons (v 0) (.cons ω' (.cons ω' .nil))))
    (PaperFormula.instantiate typedFunctionFormula (.cons (v 1) (.cons ω' (.cons ω' .nil)))))
    (bd_all (bd_imp (mem' (v 0) ω') (bd_not (mem' (pair' (v 0) ∅') (v 2)))))

theorem iidScheduleFormula_realize (samples repeats : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons samples (.cons repeats .nil)) iidScheduleFormula .nil =
      (bSet.is_function bSet.omega bSet.omega samples ⊓
        bSet.is_function bSet.omega bSet.omega repeats) ⊓
      (⨅ i : bSet B, (i ∈ᴮ bSet.omega) ⟹ (bSet.pair i (bSet.of_nat 0) ∈ᴮ repeats)ᶜ) := by
  simp only [iidScheduleFormula,PaperFormula.realize_instantiate,DVec.map,typedFunctionFormula_realize,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_not,boolean_realize_bounded_formula,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_term_pair',
    boolean_realize_bounded_term_omega',boolean_realize_bounded_term_emptyset',
    boolean_realize_bounded_term,DVec.nth,V_forall]
  have hz : (bSet.empty : bSet B) = bSet.of_nat 0 :=
    (bSet.check_empty_eq_empty (𝔹 := B)).symm
  rw [hz]

#print axioms typedFunctionFormula_realize
#print axioms borelConceptClassValue_binary
#print axioms iidScheduleFormula_realize
end A4CH
