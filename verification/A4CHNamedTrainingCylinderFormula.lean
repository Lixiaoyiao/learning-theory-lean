import A4CHNamedIidReadoutFormula
import A4CHNamedTrainingGraphProbability

/-! Uniform first-order descriptions of the finite observable cylinders
in a named training function space. -/

open Fol Lattice A4Borel
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev Tm (n : ℕ) := bounded_term L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : Tm n := bd_var i

private def coordinateCylinderEntryFormula : F 3 :=
  bd_ex (bd_ex (bd_and
    (bd_and (mem' (pair' (v 2) (v 1)) (v 3)) (mem' (pair' (v 2) (v 0)) (v 4)))
    (mem' (v 1) (v 0))))

private def coordinateCylinderEntriesFormula : F 3 :=
  bd_all (bd_imp (mem' (v 0) (v 1))
    (PaperFormula.instantiate coordinateCylinderEntryFormula
      (.cons (v 0) (.cons (v 2) (.cons (v 3) .nil)))))

private def coordinateCylinderEntries (n : ℕ) (s p : bSet B) : B :=
  ⨅ i : Fin n, ⨆ x : bSet B, ⨆ A : bSet B,
    ((bSet.pair (bSet.of_nat i.val) x ∈ᴮ s) ⊓ (bSet.pair (bSet.of_nat i.val) A ∈ᴮ p)) ⊓ (x ∈ᴮ A)

private theorem checkedFiniteOrdinal_forall (n : ℕ) (P : bSet B → B) (hP : bSet.B_ext P) :
    (⨅ i : bSet B, (i ∈ᴮ bSet.of_nat n) ⟹ P i) = ⨅ j : Fin n, P (bSet.of_nat j.val) := by
  let K := bSet.check'' (fun j : Fin n => (bSet.of_nat j.val : bSet B))
  have hK (i : bSet B) : (i ∈ᴮ bSet.of_nat n) = (i ∈ᴮ K) := le_antisymm
    (bSet.mem_congr bSet.bv_refl (bSet.bv_symm (checkedFin_eq_checkedNat n)) le_rfl)
    (bSet.mem_congr bSet.bv_refl (checkedFin_eq_checkedNat n) le_rfl)
  simp only [hK]
  rw [← bSet.bounded_forall (v := K) (ϕ := P) (h_congr := hP)]
  simp only [K,bSet.check''_bval,bSet.check''_func,top_imp]
  rfl

private theorem coordinateCylinderEntriesFormula_realize (n : ℕ) (s p : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (.cons (bSet.of_nat n) (.cons s (.cons p .nil))) coordinateCylinderEntriesFormula .nil =
      coordinateCylinderEntries n s p := by
  simp only [coordinateCylinderEntriesFormula,PaperFormula.realize_instantiate,DVec.map,
    boolean_realize_bounded_formula,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_term,DVec.nth,V_forall]
  rw [checkedFiniteOrdinal_forall n _ (B_ext_left_realize_bounded_formula coordinateCylinderEntryFormula
    (.cons s (.cons p .nil)))]
  simp only [coordinateCylinderEntryFormula,coordinateCylinderEntries,boolean_realize_bounded_formula_ex,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',boolean_realize_bounded_term_pair',
    boolean_realize_bounded_term,DVec.nth,V_exists]

/-- Arguments are the cylinder, training carrier, stage, and the
function of coordinate events. -/
def namedTrainingCylinderFormula : F 4 :=
  bd_all (bd_biimp (mem' (v 0) (v 1))
    (bd_and (mem' (v 0) (v 2)) (PaperFormula.instantiate coordinateCylinderEntriesFormula
      (.cons (v 3) (.cons (v 0) (.cons (v 4) .nil))))))

private def namedTrainingCylinderValue (n : ℕ) (s : bSet B) (E : Fin n → bSet B) : B :=
  ⨅ i : Fin n, ⨆ x : bSet B, (bSet.pair (bSet.of_nat i.val) x ∈ᴮ s) ⊓ (x ∈ᴮ E i)

private theorem namedTrainingCylinderValue_ext (n : ℕ) (E : Fin n → bSet B) :
    bSet.B_ext (fun s => namedTrainingCylinderValue n s E) :=
  bSet.B_ext_iInf (h := fun _ => bSet.B_ext_iSup (h := fun _ =>
    bSet.B_ext_inf bSet.B_ext_mem_right bSet.B_ext_const))

def namedTrainingCoordinateCylinder (n : ℕ) (X : bSet B) (E : Fin n → bSet B) : bSet B :=
  let S := namedIidTrainingTuple X n
  bSet.subset.mk (u := S) (fun i => namedTrainingCylinderValue n (S.func i) E)

theorem namedTrainingCoordinateCylinder_mem (n : ℕ) (X s : bSet B) (E : Fin n → bSet B) :
    (s ∈ᴮ namedTrainingCoordinateCylinder n X E) =
      (s ∈ᴮ namedIidTrainingTuple X n) ⊓ namedTrainingCylinderValue n s E :=
  comprehension_mem_value _ _ (namedTrainingCylinderValue_ext n E) s

theorem namedTrainingCoordinateCylinder_array (n : ℕ) (X : bSet B) (u E : Fin n → bSet B) :
    (namedTrainingArrayGraph u ∈ᴮ namedTrainingCoordinateCylinder n X E) =
      ((namedTrainingArrayGraph u ∈ᴮ namedIidTrainingTuple X n) ⊓ ⨅ i, u i ∈ᴮ E i) := by
  rw [namedTrainingCoordinateCylinder_mem]
  congr 1
  apply iInf_congr
  intro i
  simp only [namedTrainingArrayGraph_mem_pair]
  exact le_antisymm (iSup_le (fun x => bSet.mem_congr inf_le_left bSet.bv_refl inf_le_right))
    (le_iSup_of_le (u i) (le_inf bSet.bv_refl le_rfl))

private theorem coordinateCylinderEntries_congr {Γ : B} (n : ℕ) (s p : bSet B) (E : Fin n → bSet B)
    (hp : Γ ≤ p =ᴮ namedTrainingArrayGraph E) :
    Γ ⊓ coordinateCylinderEntries n s p = Γ ⊓ namedTrainingCylinderValue n s E := by
  apply le_antisymm
  · refine le_inf inf_le_left (le_iInf fun i => ?_)
    refine (le_inf inf_le_left (inf_le_right.trans (iInf_le _ i))).trans ?_
    simp only [inf_iSup_eq']
    apply iSup_le
    intro x
    apply iSup_le
    intro A
    apply le_iSup_of_le x
    let D := Γ ⊓ (((bSet.pair (bSet.of_nat i.val) x ∈ᴮ s) ⊓
      (bSet.pair (bSet.of_nat i.val) A ∈ᴮ p)) ⊓ (x ∈ᴮ A))
    have he : D ≤ A =ᴮ E i := by
      rw [← namedTrainingArrayGraph_mem_pair E i]
      exact bSet.mem_congr bSet.bv_refl (inf_le_left.trans hp)
        (inf_le_right.trans (inf_le_left.trans inf_le_right))
    exact le_inf (inf_le_right.trans (inf_le_left.trans inf_le_left))
      (bSet.mem_congr bSet.bv_refl he (inf_le_right.trans inf_le_right))
  · refine le_inf inf_le_left (le_iInf fun i => ?_)
    refine (le_inf inf_le_left (inf_le_right.trans (iInf_le _ i))).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro x
    apply le_iSup_of_le x
    apply le_iSup_of_le (E i)
    refine le_inf (le_inf (inf_le_right.trans inf_le_left) ?_) (inf_le_right.trans inf_le_right)
    exact bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans hp))
      (bSet.bv_refl.trans_eq (namedTrainingArrayGraph_mem_pair E i (E i)).symm)

private theorem localBiimpFamily_congr (Γ : B) (G : bSet B) (l r : bSet B → B)
    (h : ∀ z, Γ ⊓ l z = Γ ⊓ r z) :
    Γ ⊓ (⨅ z : bSet B, biimp (z ∈ᴮ G) (l z)) =
      Γ ⊓ (⨅ z : bSet B, biimp (z ∈ᴮ G) (r z)) := by
  have step (a b : bSet B → B) (ha : ∀ z, Γ ⊓ a z = Γ ⊓ b z) :
      Γ ⊓ (⨅ z : bSet B, biimp (z ∈ᴮ G) (a z)) ≤
        Γ ⊓ (⨅ z : bSet B, biimp (z ∈ᴮ G) (b z)) := by
    refine le_inf inf_le_left (le_iInf fun z => ?_)
    have he : Γ ⊓ (⨅ z : bSet B, biimp (z ∈ᴮ G) (a z)) ≤ biimp (z ∈ᴮ G) (a z) :=
      inf_le_right.trans (iInf_le (fun z => biimp (z ∈ᴮ G) (a z)) z)
    refine le_inf (_root_.deduction.mp ?_) (_root_.deduction.mp ?_)
    · exact ((le_inf (inf_le_left.trans inf_le_left)
        ((le_inf (inf_le_left.trans (he.trans inf_le_left)) inf_le_right).trans bv_imp_elim)).trans_eq
          (ha z)).trans inf_le_right
    · exact (le_inf (inf_le_left.trans (he.trans inf_le_right))
        (((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans_eq (ha z).symm).trans inf_le_right)).trans bv_imp_elim
  exact le_antisymm (step l r h) (step r l (fun z => (h z).symm))

/-- The first-order cylinder predicate gives an exact equality of arbitrary
cylinder names, even if its array of coordinate sets is a mixed name. -/
theorem namedTrainingCylinderFormula_realize_checked {Γ : B} (n : ℕ) (C X p : bSet B)
    (E : Fin n → bSet B) (hp : Γ ≤ p =ᴮ namedTrainingArrayGraph E) :
    Γ ⊓ boolean_realize_bounded_formula (S := V B)
      (.cons C (.cons (namedIidTrainingTuple X n) (.cons (bSet.of_nat n) (.cons p .nil))))
      namedTrainingCylinderFormula .nil = Γ ⊓ (C =ᴮ namedTrainingCoordinateCylinder n X E) := by
  simp only [namedTrainingCylinderFormula,PaperFormula.realize_instantiate,DVec.map,
    coordinateCylinderEntriesFormula_realize,bd_biimp,boolean_realize_bounded_formula_and,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_term,boolean_realize_bounded_formula,DVec.nth,V_forall]
  rw [← iidStage_membership_iff_eq]
  apply localBiimpFamily_congr
  intro z
  rw [namedTrainingCoordinateCylinder_mem,inf_left_comm Γ,inf_left_comm Γ,coordinateCylinderEntries_congr n z p E hp]

/-- Arguments are the cylinder, training carrier, stage, and the
one-coordinate Borel family. -/
def namedTrainingBorelGeneratorFormula : F 4 :=
  bd_ex (bd_and
    (PaperFormula.instantiate iidStageTypedFunctionFormula (.cons (v 0) (.cons (v 3) (.cons (v 4) .nil))))
    (PaperFormula.instantiate namedTrainingCylinderFormula
      (.cons (v 1) (.cons (v 2) (.cons (v 3) (.cons (v 0) .nil))))))

def namedTrainingBorelGeneratorValue (n : ℕ) (X σ C : bSet B) : B :=
  ⨆ E : Fin n → bSet B, (⨅ i, E i ∈ᴮ σ) ⊓ (C =ᴮ namedTrainingCoordinateCylinder n X E)

theorem namedTrainingBorelGeneratorFormula_realize_checked (n : ℕ) (C X σ : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (.cons C (.cons (namedIidTrainingTuple X n) (.cons (bSet.of_nat n) (.cons σ .nil))))
      namedTrainingBorelGeneratorFormula .nil = namedTrainingBorelGeneratorValue n X σ C := by
  let f (p : bSet B) := boolean_realize_bounded_formula (S := V B)
    (.cons C (.cons (namedIidTrainingTuple X n) (.cons (bSet.of_nat n) (.cons p .nil))))
    namedTrainingCylinderFormula .nil
  have hTyped (p : bSet B) : bSet.is_function (bSet.of_nat n) σ p = (p ∈ᴮ namedIidTrainingTuple σ n) := by
    rw [← iidStage_memOfFunctions]
    exact le_antisymm
      (bSet.mem_congr bSet.bv_refl (bSet.bv_symm (namedIidTrainingTuple_eq_functions_nat σ n)) le_rfl)
      (bSet.mem_congr bSet.bv_refl (namedIidTrainingTuple_eq_functions_nat σ n) le_rfl)
  simp only [namedTrainingBorelGeneratorFormula,PaperFormula.realize_instantiate,DVec.map,
    iidStageTypedFunctionFormula_realize,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_and,
    boolean_realize_bounded_term,DVec.nth,V_exists,hTyped]
  change (⨆ p : bSet B, (p ∈ᴮ namedIidTrainingTuple σ n) ⊓ f p) = _
  apply le_antisymm
  · apply iSup_le
    intro p
    let D := p ∈ᴮ namedIidTrainingTuple σ n
    obtain ⟨E,hE,he⟩ := namedTrainingArrayGraph_exists (show D ≤ _ from le_rfl)
    exact le_iSup_of_le E (le_inf (inf_le_left.trans (le_iInf hE))
      ((namedTrainingCylinderFormula_realize_checked n C X p E he).le.trans inf_le_right))
  · apply iSup_le
    intro E
    let D := ⨅ i : Fin n, E i ∈ᴮ σ
    have hP : D ≤ namedTrainingArrayGraph E ∈ᴮ namedIidTrainingTuple σ n :=
      namedTrainingArrayGraph_typed E (fun i => iInf_le _ i)
    have h := namedTrainingCylinderFormula_realize_checked n C X (namedTrainingArrayGraph E) E
      (bSet.bv_refl (Γ := D))
    exact le_iSup_of_le (namedTrainingArrayGraph E) (le_inf (inf_le_left.trans hP) (h.ge.trans inf_le_right))

#print axioms namedTrainingCylinderFormula_realize_checked
#print axioms namedTrainingBorelGeneratorFormula_realize_checked

end A4CH

