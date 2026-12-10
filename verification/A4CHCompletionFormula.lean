import A4CHNamedCompletedReferenceLaw
import A4FormulaSubstitution

/-! First-order recognition of the outer-null ideal and of the
completion of a named Borel probability. -/

open Fol A4BooleanReal A4Borel Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : bounded_term L_ZFC n := bd_var i

/-- P and Q agree outside E. -/
def agreesOffFormula : F 3 :=
  bd_all (bd_imp (bd_not (mem' (v 0) (v 3))) (bd_biimp (mem' (v 0) (v 1)) (mem' (v 0) (v 2))))

theorem agreesOffFormula_realize (P Q E : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons P (.cons Q (.cons E .nil))) agreesOffFormula .nil =
      namedAgreesOff P Q E := by
  simp only [agreesOffFormula,namedAgreesOff,bd_biimp,boolean_realize_bounded_formula,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_not,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_term,DVec.nth,V_forall]

/-- The arguments are the event, carrier, Borel algebra and null ideal. -/
def completionMembershipFormula : F 4 :=
  bd_and (mem' (v 0) (Powerset (v 1))) (bd_ex (bd_and (mem' (v 0) (v 3))
    (bd_ex (bd_and (mem' (v 0) (v 5)) (PaperFormula.instantiate agreesOffFormula
      (.cons (v 2) (.cons (v 1) (.cons (v 0) .nil))))))))

theorem completionMembershipFormula_realize (P X sBorel N : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons P (.cons X (.cons sBorel (.cons N .nil))))
      completionMembershipFormula .nil = (P ∈ᴮ namedCompletedFamily X sBorel N) := by
  rw [namedCompletedFamily_mem]
  simp only [completionMembershipFormula,boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_ex,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_term_Powerset',boolean_realize_bounded_term,
    DVec.nth,PaperFormula.realize_instantiate,DVec.map,agreesOffFormula_realize,V_exists]

/-- The supplied family consists of all the events in the completion. -/
def completionFamilyFormula : F 4 :=
  bd_all (bd_biimp (mem' (v 0) (v 1)) (PaperFormula.instantiate completionMembershipFormula
    (.cons (v 0) (.cons (v 2) (.cons (v 3) (.cons (v 4) .nil))))))

theorem completionFamilyFormula_realize (S X sBorel N : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons S (.cons X (.cons sBorel (.cons N .nil))))
      completionFamilyFormula .nil = (S =ᴮ namedCompletedFamily X sBorel N) := by
  simp only [completionFamilyFormula,bd_biimp,boolean_realize_bounded_formula,boolean_realize_bounded_formula_and,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_term,DVec.nth,
    PaperFormula.realize_instantiate,DVec.map,completionMembershipFormula_realize,V_forall]
  rw [bSet.eq_iff_subset_subset,bSet.subset_unfold',bSet.subset_unfold',iInf_inf_eq]

/-- The event is contained in a Borel event of mass zero under the
actual graph. Free arguments in order: event, carrier, Borel algebra, graph, zero. -/
def outerNullMembershipFormula : F 5 :=
  bd_and (mem' (v 0) (Powerset (v 1))) (bd_ex (bd_and
    (bd_and (mem' (v 0) (v 3)) (mem' (pair' (v 0) (v 5)) (v 4)))
    (subset'' (v 1) (v 0))))

def outerNullMembershipValue (P X sBorel g zero : bSet B) : B :=
  (P ∈ᴮ bSet.bv_powerset X) ⊓ ⨆ Q : bSet B,
    ((Q ∈ᴮ sBorel) ⊓ (bSet.pair Q zero ∈ᴮ g)) ⊓ (P ⊆ᴮ Q)

theorem outerNullMembershipFormula_realize (P X sBorel g zero : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (.cons P (.cons X (.cons sBorel (.cons g (.cons zero .nil))))) outerNullMembershipFormula .nil =
      outerNullMembershipValue P X sBorel g zero := by
  simp only [outerNullMembershipFormula,outerNullMembershipValue,boolean_realize_bounded_formula_and,
    boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_mem',boolean_realize_bounded_formula_subset',
    boolean_realize_bounded_term_Powerset',boolean_realize_bounded_term_pair',
    boolean_realize_bounded_term,DVec.nth,V_exists]

private theorem massZero_iff_graphZero_on {G : B} {X sBorel g n : bSet B}
    (μ : NamedProbabilityCutReading G X sBorel g n) (hf : G ≤ bSet.is_func g) (Q : bSet B) :
    G ⊓ (Q ∈ᴮ sBorel) ≤ biimp (bSet.pair Q (checkedCut 0) ∈ᴮ g) (μ.mass Q =ᴮ checkedCut 0) := by
  apply le_inf
  · apply _root_.deduction.mp
    exact bSet.eq_of_is_func_of_eq (inf_le_left.trans (inf_le_left.trans hf))
      bSet.bv_refl (inf_le_left.trans (μ.lookup Q)) inf_le_right
  · apply _root_.deduction.mp
    exact bSet.mem_congr (bSet.pair_congr bSet.bv_refl inf_le_right)
      bSet.bv_refl (inf_le_left.trans (μ.lookup Q))

theorem outerNullMembership_on {G : B} {X sBorel g n : bSet B}
    (μ : NamedProbabilityCutReading G X sBorel g n) (hf : G ≤ bSet.is_func g) (P : bSet B) :
    G ⊓ outerNullMembershipValue P X sBorel g (checkedCut 0) = G ⊓ (P ∈ᴮ namedBorelOuterNull X sBorel μ.mass) := by
  rw [outerNullMembershipValue,namedBorelOuterNull_mem,← inf_assoc,← inf_assoc,inf_iSup_eq',inf_iSup_eq']
  apply iSup_congr
  intro Q
  have hp : (G ⊓ (P ∈ᴮ bSet.bv_powerset X)) ⊓ (((Q ∈ᴮ sBorel) ⊓ (bSet.pair Q (checkedCut 0) ∈ᴮ g)) ⊓ (P ⊆ᴮ Q)) ≤
      μ.mass Q =ᴮ checkedCut 0 := by
    refine (le_inf (?_ : _ ≤ ((bSet.pair Q (checkedCut 0) ∈ᴮ g) ⟹ (μ.mass Q =ᴮ checkedCut 0))) ?_).trans bv_imp_elim
    · exact (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans (inf_le_left.trans inf_le_left))).trans
        ((massZero_iff_graphZero_on μ hf Q).trans biimp_mp)
    · exact inf_le_right.trans (inf_le_left.trans inf_le_right)
  have hq : (G ⊓ (P ∈ᴮ bSet.bv_powerset X)) ⊓ (((Q ∈ᴮ sBorel) ⊓ (μ.mass Q =ᴮ checkedCut 0)) ⊓ (P ⊆ᴮ Q)) ≤
      bSet.pair Q (checkedCut 0) ∈ᴮ g := by
    refine (le_inf (?_ : _ ≤ ((μ.mass Q =ᴮ checkedCut 0) ⟹ (bSet.pair Q (checkedCut 0) ∈ᴮ g))) ?_).trans bv_imp_elim
    · exact (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans (inf_le_left.trans inf_le_left))).trans
        ((massZero_iff_graphZero_on μ hf Q).trans biimp_mpr)
    · exact inf_le_right.trans (inf_le_left.trans inf_le_right)
  exact le_antisymm
    (le_inf inf_le_left (le_inf (le_inf (inf_le_right.trans (inf_le_left.trans inf_le_left)) hp)
      (inf_le_right.trans inf_le_right)))
    (le_inf inf_le_left (le_inf (le_inf (inf_le_right.trans (inf_le_left.trans inf_le_left)) hq)
      (inf_le_right.trans inf_le_right)))

def outerNullFamilyFormula : F 5 :=
  bd_all (bd_biimp (mem' (v 0) (v 1)) (PaperFormula.instantiate outerNullMembershipFormula
    (.cons (v 0) (.cons (v 2) (.cons (v 3) (.cons (v 4) (.cons (v 5) .nil)))))))

theorem outerNullFamilyFormula_iff_on {G : B} {X sBorel g n : bSet B}
    (μ : NamedProbabilityCutReading G X sBorel g n) (hf : G ≤ bSet.is_func g) (N : bSet B) :
    G ≤ boolean_realize_bounded_formula (S := V B)
      (.cons N (.cons X (.cons sBorel (.cons g (.cons (checkedCut 0) .nil))))) outerNullFamilyFormula .nil ↔
      G ≤ N =ᴮ namedBorelOuterNull X sBorel μ.mass := by
  simp only [outerNullFamilyFormula,bd_biimp,boolean_realize_bounded_formula,boolean_realize_bounded_formula_and,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_term,DVec.nth,
    PaperFormula.realize_instantiate,DVec.map,outerNullMembershipFormula_realize,V_forall]
  rw [bSet.eq_iff_subset_subset,bSet.subset_unfold',bSet.subset_unfold',← iInf_inf_eq]
  simp only [le_iInf_iff,le_inf_iff]
  apply forall_congr'
  intro U
  have h := outerNullMembership_on μ hf U
  constructor
  · rintro ⟨f,r⟩
    refine ⟨_root_.deduction.mp ?_,_root_.deduction.mp ?_⟩
    · have hh := le_inf inf_le_left ((le_inf (inf_le_left.trans f) inf_le_right).trans bv_imp_elim)
      exact (hh.trans_eq h).trans inf_le_right
    · have hh := (le_inf inf_le_left inf_le_right).trans_eq h.symm
      exact (le_inf (inf_le_left.trans r) (hh.trans inf_le_right)).trans bv_imp_elim
  · rintro ⟨f,r⟩
    refine ⟨_root_.deduction.mp ?_,_root_.deduction.mp ?_⟩
    · have hh := le_inf inf_le_left ((le_inf (inf_le_left.trans f) inf_le_right).trans bv_imp_elim)
      exact (hh.trans_eq h.symm).trans inf_le_right
    · have hh := (le_inf inf_le_left inf_le_right).trans_eq h
      exact (le_inf (inf_le_left.trans r) (hh.trans inf_le_right)).trans bv_imp_elim

#print axioms completionFamilyFormula_realize
#print axioms outerNullFamilyFormula_iff_on
end A4CH
