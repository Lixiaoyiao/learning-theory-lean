import A4CHNamedTrainingObservation
import A4FirstOrderNaturalArithmetic
import A4CHBorelExperimentFormula

/-! First-order definitions of finite training records and the associated
test-first input layout, and their semantics on arbitrary Boolean names. -/

open Fol Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev Tm (n : ℕ) := bounded_term L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : Tm n := bd_var i

theorem iidStage_memOfProduct (X Y z : bSet B) :
    (z ∈ᴮ bSet.prod X Y) =
      ⨆ x : bSet B, ⨆ y : bSet B, ((x ∈ᴮ X) ⊓ (y ∈ᴮ Y)) ⊓ (z =ᴮ bSet.pair x y) := by
  apply le_antisymm
  · obtain ⟨x,hx,y,hy,he⟩ := bSet.mem_prod_iff₂.mp (le_rfl : (z ∈ᴮ bSet.prod X Y) ≤ _)
    exact le_iSup_of_le x (le_iSup_of_le y (le_inf (le_inf hx hy) he))
  · exact iSup_le fun x => iSup_le fun y => bSet.mem_prod_iff₂.mpr
      ⟨x,inf_le_left.trans inf_le_left,y,inf_le_left.trans inf_le_right,inf_le_right⟩

theorem iidStage_membership_iff_eq (U V : bSet B) :
    (⨅ z : bSet B, biimp (z ∈ᴮ U) (z ∈ᴮ V)) = (U =ᴮ V) := by
  apply le_antisymm
  · apply bSet.subset_ext
    · rw [bSet.subset_unfold']
      exact le_iInf (fun z => (iInf_le _ z).trans inf_le_left)
    · rw [bSet.subset_unfold']
      exact le_iInf (fun z => (iInf_le _ z).trans inf_le_right)
  · apply le_iInf
    intro z
    exact le_inf (_root_.deduction.mp (bSet.B_ext_mem_right U V))
      (_root_.deduction.mp ((le_inf (bSet.bv_symm inf_le_left) inf_le_right).trans (bSet.B_ext_mem_right V U)))

/-- Arguments are the candidate row and the two factors. -/
def productRowFormula : F 3 :=
  bd_ex (bd_ex (bd_and (bd_and (mem' (v 1) (v 3)) (mem' (v 0) (v 4)))
    (bd_equal (v 2) (pair' (v 1) (v 0)))))

theorem productRowFormula_realize (z X Y : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons z (.cons X (.cons Y .nil)))
      productRowFormula .nil = (z ∈ᴮ bSet.prod X Y) := by
  simp only [productRowFormula,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_and,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_formula,boolean_realize_bounded_term_pair',
    boolean_realize_bounded_term,DVec.nth,V_eq,V_exists,iidStage_memOfProduct]

/-- Arguments are the candidate product and the two factors. -/
def productSpaceFormula : F 3 :=
  bd_all (bd_biimp (mem' (v 0) (v 1))
    (PaperFormula.instantiate productRowFormula (.cons (v 0) (.cons (v 2) (.cons (v 3) .nil)))))

theorem productSpaceFormula_realize (P X Y : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons P (.cons X (.cons Y .nil)))
      productSpaceFormula .nil = (P =ᴮ bSet.prod X Y) := by
  simp only [productSpaceFormula,PaperFormula.realize_instantiate,DVec.map,productRowFormula_realize,
    bd_biimp,boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_term,boolean_realize_bounded_formula,DVec.nth,V_forall,iidStage_membership_iff_eq]

/-- Arguments are the candidate function, its domain, and its codomain. -/
def iidStageTypedFunctionFormula : F 3 :=
  PaperFormula.instantiate typedFunctionFormula (.cons (v 0) (.cons (v 2) (.cons (v 1) .nil)))

theorem iidStageTypedFunctionFormula_realize (f D Y : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons f (.cons D (.cons Y .nil)))
      iidStageTypedFunctionFormula .nil = bSet.is_function D Y f := by
  simp only [iidStageTypedFunctionFormula,PaperFormula.realize_instantiate,DVec.map,
    boolean_realize_bounded_term,DVec.nth,typedFunctionFormula_realize]

/-- Arguments are the space of records, its index set, and its entry type. -/
def finiteRecordSpaceFormula : F 3 :=
  bd_all (bd_biimp (mem' (v 0) (v 1))
    (PaperFormula.instantiate iidStageTypedFunctionFormula (.cons (v 0) (.cons (v 2) (.cons (v 3) .nil)))))

theorem iidStage_memOfFunctions (D X f : bSet B) :
    (f ∈ᴮ bSet.functions D X) = bSet.is_function D X f :=
  le_antisymm (bSet.mem_functions_iff.mp le_rfl) (bSet.mem_functions_iff.mpr le_rfl)

theorem finiteRecordSpaceFormula_realize (S N X : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons S (.cons N (.cons X .nil)))
      finiteRecordSpaceFormula .nil = (S =ᴮ bSet.functions N X) := by
  simp only [finiteRecordSpaceFormula,PaperFormula.realize_instantiate,DVec.map,iidStageTypedFunctionFormula_realize,
    bd_biimp,boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_term,boolean_realize_bounded_formula,DVec.nth,V_forall,
    ← iidStage_memOfFunctions,iidStage_membership_iff_eq]

/-- The checked index set used by the executable array is the finite ordinal. -/
theorem checkedFin_eq_checkedNat {Γ : B} (n : ℕ) :
    Γ ≤ (bSet.check'' (fun j : Fin n => bSet.of_nat j.val) : bSet B) =ᴮ bSet.of_nat n := by
  apply bSet.subset_ext
  · rw [bSet.subset_unfold]
    exact le_iInf fun j => _root_.deduction.mp
      (le_top.trans (bSet.check_mem (PSet.ofNat_mem_of_lt j.isLt)))
  · rw [bSet.subset_unfold]
    apply le_iInf
    intro i
    apply _root_.deduction.mp
    let k := bSet.check_cast (x := PSet.ofNat n) i
    let w := (PSet.ofNat n).Func k
    have hw : w ∈ PSet.ofNat n := ⟨k,PSet.Equiv.refl _⟩
    obtain ⟨j,he⟩ := PSet.ofNat_of_mem_ofNat hw
    have hj := PSet.lt_of_ofNat_mem ((PSet.Mem.congr_left he).mp hw)
    rw [bSet.mem_unfold]
    apply le_iSup_of_le (⟨j,hj⟩ : Fin n)
    apply le_inf le_top
    rw [show (bSet.of_nat n : bSet B).func i = bSet.check w from bSet.check_func]
    exact bSet.check_bv_eq he

theorem namedIidTrainingTuple_eq_functions_nat {Γ : B} (X : bSet B) (n : ℕ) :
    Γ ≤ namedIidTrainingTuple X n =ᴮ bSet.functions (bSet.of_nat n) X := by
  unfold namedIidTrainingTuple
  let N : bSet B := bSet.check'' (fun j : Fin n => bSet.of_nat j.val)
  have he : Γ ≤ N =ᴮ bSet.of_nat n := checkedFin_eq_checkedNat n
  have step {A A' : bSet B} (h : Γ ≤ A =ᴮ A') :
      Γ ≤ bSet.functions A X ⊆ᴮ bSet.functions A' X := by
    rw [bSet.subset_unfold']
    apply le_iInf
    intro f
    rw [← _root_.deduction,iidStage_memOfFunctions,iidStage_memOfFunctions]
    exact (le_inf (inf_le_left.trans h) inf_le_right).trans (bSet.B_ext_is_function_left A A')
  exact bSet.subset_ext (step he) (step (bSet.bv_symm he))

theorem finiteRecordSpaceFormula_realize_checked (S X : bSet B) (n : ℕ) :
    boolean_realize_bounded_formula (S := V B) (.cons S (.cons (bSet.of_nat n) (.cons X .nil)))
      finiteRecordSpaceFormula .nil = (S =ᴮ namedIidTrainingTuple X n) := by
  rw [finiteRecordSpaceFormula_realize]
  exact le_antisymm (bSet.bv_trans le_rfl (bSet.bv_symm (namedIidTrainingTuple_eq_functions_nat X n)))
    (bSet.bv_trans le_rfl (namedIidTrainingTuple_eq_functions_nat X n))

/-- Arguments are the joint input, training input, test input, stage, and
the single-example carrier.  The finite-stage variable is an ordinary
internal natural, so it can also be a mixed Boolean name. -/
def iidStageInputFormula : F 5 :=
  bd_and (mem' (v 3) ω')
    (bd_and (PaperFormula.instantiate finiteRecordSpaceFormula (.cons (v 1) (.cons (v 3) (.cons (v 4) .nil))))
      (bd_and (bd_equal (v 2) (v 4))
        (PaperFormula.instantiate productSpaceFormula (.cons (v 0) (.cons (v 1) (.cons (v 2) .nil))))))

theorem iidStageInputFormula_realize (Z S U N X : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons Z (.cons S (.cons U (.cons N (.cons X .nil)))))
      iidStageInputFormula .nil =
      (N ∈ᴮ bSet.omega) ⊓ ((S =ᴮ bSet.functions N X) ⊓ ((U =ᴮ X) ⊓ (Z =ᴮ bSet.prod S U))) := by
  simp only [iidStageInputFormula,PaperFormula.realize_instantiate,DVec.map,finiteRecordSpaceFormula_realize,
    productSpaceFormula_realize,boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_term_omega',boolean_realize_bounded_term,boolean_realize_bounded_formula,DVec.nth,V_eq]

/-- Exact equality with the single-stage training, testing, and joint
carriers used by the existing readout, under an arbitrary checked-size band. -/
theorem iidStageInputFormula_realize_checked (Z S U X : bSet B) (n : ℕ) :
    boolean_realize_bounded_formula (S := V B)
      (.cons Z (.cons S (.cons U (.cons (bSet.of_nat n) (.cons X .nil))))) iidStageInputFormula .nil =
      (S =ᴮ namedIidTrainingTuple X n) ⊓ ((U =ᴮ X) ⊓ (Z =ᴮ bSet.prod (namedIidTrainingTuple X n) X)) := by
  rw [iidStageInputFormula_realize, (top_le_iff.mp (bSet.of_nat_mem_omega (Γ := (⊤ : B)))), top_inf_eq,
    ← finiteRecordSpaceFormula_realize, finiteRecordSpaceFormula_realize_checked]
  exact le_antisymm
    (le_inf inf_le_left (le_inf (inf_le_right.trans inf_le_left)
      (bSet.bv_trans (inf_le_right.trans inf_le_right)
        (bSet.prod_congr inf_le_left (inf_le_right.trans inf_le_left)))))
    (le_inf inf_le_left (le_inf (inf_le_right.trans inf_le_left)
      (bSet.bv_trans (inf_le_right.trans inf_le_right)
        (bSet.prod_congr (bSet.bv_symm inf_le_left) (bSet.bv_symm (inf_le_right.trans inf_le_left))))))

#print axioms finiteRecordSpaceFormula_realize_checked
#print axioms iidStageInputFormula_realize_checked

end A4CH

