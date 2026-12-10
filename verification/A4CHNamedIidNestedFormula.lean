import A4CHNamedIidStageFormula

/-! A uniform first-order definition of the separate right-nested
finite product carrier used by named IID laws. -/

open Fol Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev Tm (n : ℕ) := bounded_term L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : Tm n := bd_var i

private def singletonEmptyFormula : F 1 :=
  bd_all (bd_biimp (mem' (v 0) (v 1)) (bd_equal (v 0) ∅'))

private theorem singletonEmptyFormula_realize (U : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons U .nil) singletonEmptyFormula .nil =
      (U =ᴮ ({∅} : bSet B)) := by
  simp only [singletonEmptyFormula,bd_biimp,boolean_realize_bounded_formula_and,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_term_emptyset',
    boolean_realize_bounded_formula,boolean_realize_bounded_term,DVec.nth,V_eq,V_forall]
  have hm (z : bSet B) : (z =ᴮ (∅ : bSet B)) = (z ∈ᴮ ({∅} : bSet B)) :=
    le_antisymm (bSet.mem_singleton_of_eq (bSet.bv_symm le_rfl)) (bSet.eq_mem_singleton le_rfl)
  rw [← iidStage_membership_iff_eq U ({∅} : bSet B)]
  apply iInf_congr
  intro z
  rw [← hm z]
  rfl

private def recursionBaseFormula : F 1 :=
  bd_all (bd_imp (PaperFormula.instantiate singletonEmptyFormula (.cons (v 0) .nil))
    (mem' (pair' ∅' (v 0)) (v 1)))

private def recursionStepAtFormula : F 3 :=
  bd_all (bd_all (bd_all
    (bd_imp
      (bd_and (mem' (pair' (v 3) (v 1)) (v 4))
        (bd_and (PaperFormula.instantiate A4NaturalFormula.natSuccFormula (.cons (v 3) (.cons (v 2) .nil)))
          (PaperFormula.instantiate productSpaceFormula (.cons (v 0) (.cons (v 5) (.cons (v 1) .nil))))))
      (mem' (pair' (v 2) (v 0)) (v 4)))))

private def recursionStepFormula : F 2 :=
  bd_all (bd_imp (mem' (v 0) ω') recursionStepAtFormula)

/-- Arguments are the right-nested product carrier, the stage, and the
one-coordinate carrier. A function graph satisfying the initial value
and the product step uniquely determines the required output. -/
def iidNestedCarrierFormula : F 3 :=
  bd_and (mem' (v 1) ω') (bd_ex
    (bd_and (PaperFormula.instantiate is_func_f (.cons (v 0) .nil))
      (bd_and (PaperFormula.instantiate recursionBaseFormula (.cons (v 0) .nil))
        (bd_and (PaperFormula.instantiate recursionStepFormula (.cons (v 0) (.cons (v 3) .nil)))
          (mem' (pair' (v 2) (v 1)) (v 0))))))

private def recursionBase (G : bSet B) : B :=
  ⨅ u : bSet B, (u =ᴮ ({∅} : bSet B)) ⟹ (bSet.pair (bSet.of_nat 0) u ∈ᴮ G)

private def recursionStep (G X : bSet B) : B :=
  ⨅ i : ℕ, ⨅ j : bSet B, ⨅ u : bSet B, ⨅ w : bSet B,
    ((bSet.pair (bSet.of_nat i) u ∈ᴮ G) ⊓
      ((j =ᴮ bSet.of_nat (i+1)) ⊓ (w =ᴮ bSet.prod X u))) ⟹ (bSet.pair j w ∈ᴮ G)

private theorem recursionBaseFormula_realize (G : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons G .nil) recursionBaseFormula .nil = recursionBase G := by
  have h0 : (bSet.empty : bSet B) = bSet.of_nat 0 := bSet.check_empty_eq_empty.symm
  simp only [recursionBaseFormula,recursionBase,PaperFormula.realize_instantiate,DVec.map,
    singletonEmptyFormula_realize,boolean_realize_bounded_formula,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_term_pair',
    boolean_realize_bounded_term_emptyset',boolean_realize_bounded_term,DVec.nth,V_forall,h0]

private theorem recursionStepFormula_realize (G X : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons G (.cons X .nil))
      recursionStepFormula .nil = recursionStep G X := by
  unfold recursionStepFormula
  simp only [boolean_realize_bounded_formula,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_term_omega',boolean_realize_bounded_term,DVec.nth,V_forall]
  rw [omega_indexed_forall _ (B_ext_left_realize_bounded_formula recursionStepAtFormula (.cons G (.cons X .nil)))]
  have hs (m : ℕ) : bSet.succ (bSet.of_nat m : bSet B) = bSet.of_nat (m+1) :=
    bSet.check_succ_eq_succ_check.symm
  simp only [recursionStepAtFormula,recursionStep,PaperFormula.realize_instantiate,DVec.map,
    A4NaturalFormula.natSuccFormula_realize,productSpaceFormula_realize,boolean_realize_bounded_formula_and,
    boolean_realize_bounded_formula,boolean_realize_bounded_formula_mem',boolean_realize_bounded_term_pair',
    boolean_realize_bounded_term,DVec.nth,V_forall,hs]

private theorem iidNestedCarrierFormula_value (P N X : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons P (.cons N (.cons X .nil))) iidNestedCarrierFormula .nil =
      (N ∈ᴮ bSet.omega) ⊓
        ⨆ G : bSet B, bSet.is_func G ⊓ (recursionBase G ⊓ (recursionStep G X ⊓ (bSet.pair N P ∈ᴮ G))) := by
  simp only [iidNestedCarrierFormula,PaperFormula.realize_instantiate,DVec.map,realize_is_func_f,
    recursionBaseFormula_realize,recursionStepFormula_realize,boolean_realize_bounded_formula_and,
    boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_mem',boolean_realize_bounded_term_omega',
    boolean_realize_bounded_term_pair',boolean_realize_bounded_term,DVec.nth,V_exists]

private theorem closedRecursion_rows {Γ : B} {G X : bSet B}
    (h0 : Γ ≤ recursionBase G) (hs : Γ ≤ recursionStep G X) :
    ∀ n : ℕ, Γ ≤ bSet.pair (bSet.of_nat n) (namedIidCarrier n X) ∈ᴮ G := by
  intro n
  induction n with
  | zero => exact (le_inf (h0.trans (iInf_le _ ({∅} : bSet B))) bSet.bv_refl).trans bv_imp_elim
  | succ n ih =>
    exact (le_inf (hs.trans (iInf_le_of_le n (iInf_le_of_le (bSet.of_nat (n+1))
      (iInf_le_of_le (namedIidCarrier n X) (iInf_le _ (namedIidCarrier (n+1) X))))))
      (le_inf ih (le_inf bSet.bv_refl bSet.bv_refl))).trans bv_imp_elim

private def iidCarrierRecursionGraph (X : bSet B) : bSet B :=
  bSet.check'' fun i : ℕ => bSet.pair (bSet.of_nat i) (namedIidCarrier i X)

private theorem iidCarrierRecursionGraph_functional (X : bSet B) :
    (⊤ : B) ≤ bSet.is_func (iidCarrierRecursionGraph X) := by
  apply namedGraph_functional
  intro i j
  by_cases h : i = j
  · subst j
    exact le_top.trans bSet.bv_refl
  · rw [bSet.of_nat_inj' h]
    exact bot_le

private theorem iidCarrierRecursionGraph_row {Γ : B} (X : bSet B) (n : ℕ) :
    Γ ≤ bSet.pair (bSet.of_nat n) (namedIidCarrier n X) ∈ᴮ iidCarrierRecursionGraph X := by
  rw [bSet.mem_unfold]
  exact le_iSup_of_le n (le_inf le_top bSet.bv_refl)

private theorem iidCarrierRecursionGraph_base (X : bSet B) :
    (⊤ : B) ≤ recursionBase (iidCarrierRecursionGraph X) := by
  apply le_iInf
  intro u
  rw [← _root_.deduction]
  exact bSet.mem_congr (bSet.pair_congr bSet.bv_refl (bSet.bv_symm inf_le_right))
    bSet.bv_refl (iidCarrierRecursionGraph_row X 0)

private theorem iidCarrierRecursionGraph_step (X : bSet B) :
    (⊤ : B) ≤ recursionStep (iidCarrierRecursionGraph X) X := by
  apply le_iInf
  intro i
  apply le_iInf
  intro j
  apply le_iInf
  intro u
  apply le_iInf
  intro w
  rw [← _root_.deduction]
  let G := iidCarrierRecursionGraph X
  let D := (⊤ : B) ⊓ ((bSet.pair (bSet.of_nat i) u ∈ᴮ G) ⊓
    ((j =ᴮ bSet.of_nat (i+1)) ⊓ (w =ᴮ bSet.prod X u)))
  have hu : D ≤ u =ᴮ namedIidCarrier i X :=
    bSet.eq_of_is_func_of_eq (le_top.trans (iidCarrierRecursionGraph_functional X))
      bSet.bv_refl (inf_le_right.trans inf_le_left) (iidCarrierRecursionGraph_row X i)
  have hw : D ≤ w =ᴮ namedIidCarrier (i+1) X :=
    bSet.bv_trans (inf_le_right.trans (inf_le_right.trans inf_le_right)) (bSet.prod_congr bSet.bv_refl hu)
  exact bSet.mem_congr (bSet.bv_symm (bSet.pair_congr (inf_le_right.trans (inf_le_right.trans inf_le_left)) hw))
    bSet.bv_refl (iidCarrierRecursionGraph_row X (i+1))

/-- The uniform first-order product carrier denotes precisely the actual
nested IID carrier on every checked stage, including stage zero. -/
theorem iidNestedCarrierFormula_realize_checked (P X : bSet B) (n : ℕ) :
    boolean_realize_bounded_formula (S := V B) (.cons P (.cons (bSet.of_nat n) (.cons X .nil)))
      iidNestedCarrierFormula .nil = (P =ᴮ namedIidCarrier n X) := by
  rw [iidNestedCarrierFormula_value, top_le_iff.mp (bSet.of_nat_mem_omega (Γ := (⊤ : B))), top_inf_eq]
  apply le_antisymm
  · apply iSup_le
    intro G
    have h := closedRecursion_rows
      (inf_le_right.trans inf_le_left : bSet.is_func G ⊓ (recursionBase G ⊓
        (recursionStep G X ⊓ (bSet.pair (bSet.of_nat n) P ∈ᴮ G))) ≤ recursionBase G)
      (inf_le_right.trans (inf_le_right.trans inf_le_left))
    exact bSet.eq_of_is_func_of_eq inf_le_left bSet.bv_refl
      (inf_le_right.trans (inf_le_right.trans inf_le_right)) (h n)
  · apply le_iSup_of_le (iidCarrierRecursionGraph X)
    refine le_inf (le_top.trans (iidCarrierRecursionGraph_functional X))
      (le_inf (le_top.trans (iidCarrierRecursionGraph_base X)) (le_inf (le_top.trans (iidCarrierRecursionGraph_step X)) ?_))
    exact bSet.mem_congr (bSet.pair_congr bSet.bv_refl (bSet.bv_symm le_rfl))
      bSet.bv_refl (iidCarrierRecursionGraph_row X n)

/-- The same denotation on arbitrary stage names, without assuming
that the stage is checked. The supremum is over its natural-value bands. -/
theorem iidNestedCarrierFormula_realize (P N X : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons P (.cons N (.cons X .nil))) iidNestedCarrierFormula .nil =
      ⨆ n : ℕ, (N =ᴮ bSet.of_nat n) ⊓ (P =ᴮ namedIidCarrier n X) := by
  let val (j : bSet B) := boolean_realize_bounded_formula (S := V B)
    (.cons P (.cons j (.cons X .nil))) iidNestedCarrierFormula .nil
  have hExt : bSet.B_ext val := by
    have hh := B_ext_left_realize_bounded_formula
      (PaperFormula.instantiate iidNestedCarrierFormula
        (.cons (v 1) (.cons (v 0) (.cons (v 2) .nil)))) (.cons P (.cons X .nil))
    simpa only [PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_term,DVec.nth,val] using hh
  have hBand : val N ≤ N ∈ᴮ bSet.omega := (iidNestedCarrierFormula_value P N X).le.trans inf_le_left
  change val N = _
  apply le_antisymm
  · calc
      val N = (N ∈ᴮ bSet.omega) ⊓ val N := (inf_eq_right.mpr hBand).symm
      _ ≤ _ := by
        rw [bSet.mem_unfold,iSup_inf_eq']
        apply iSup_le
        intro i
        let n : ℕ := (bSet.check_cast (x := PSet.omega) i).down
        have hIndex : bSet.omega.func i = (bSet.of_nat n : bSet B) := bSet.check_func
        rw [hIndex]
        refine le_iSup_of_le n (le_inf (inf_le_left.trans inf_le_right) ?_)
        rw [← iidNestedCarrierFormula_realize_checked P X n]
        exact (le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans (hExt N (bSet.of_nat n))
  · apply iSup_le
    intro n
    rw [← iidNestedCarrierFormula_realize_checked P X n]
    exact (le_inf (bSet.bv_symm inf_le_left) inf_le_right).trans (hExt (bSet.of_nat n) N)

#print axioms iidNestedCarrierFormula_realize_checked
#print axioms iidNestedCarrierFormula_realize

end A4CH

