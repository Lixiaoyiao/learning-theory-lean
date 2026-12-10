import A4CHDerivationIndexed
import A4CHUpperGridArithmetic

/-! Parameter-free first-order natural order and successor. Their graph
specifications determine the canonical arithmetic tables on every Boolean condition. -/

open Fol Lattice
open scoped bSet Flypitch

noncomputable section
namespace A4NaturalFormula

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : bounded_term L_ZFC n := bd_var i

/-- Natural zero is the empty set. -/
def natZeroFormula : F 1 := bd_equal (v 0) ∅'

theorem natZeroFormula_realize (x : bSet B) :
    boolean_realize_bounded_formula (S := V B) (DVec.cons x DVec.nil) natZeroFormula DVec.nil =
      (x =ᴮ bSet.of_nat 0) := by
  change (x =ᴮ (∅ : bSet B)) = (x =ᴮ bSet.check (∅ : PSet))
  rw [bSet.check_empty_eq_empty]

/-- Inclusive order on the finite ordinals. -/
def natLEFormula : F 2 :=
  bd_or (bd_equal (v 0) (v 1)) (mem' (v 0) (v 1))

/-- The next finite ordinal contains the preceding ordinal and all its members. -/
def natSuccFormula : F 2 :=
  bd_all (bd_biimp (mem' (v 0) (v 2))
    (bd_or (bd_equal (v 0) (v 1)) (mem' (v 0) (v 1))))

private theorem forall_iff_mem_eq (U W : bSet B) :
    (⨅ z : bSet B, (((z ∈ᴮ U) ⟹ (z ∈ᴮ W)) ⊓ ((z ∈ᴮ W) ⟹ (z ∈ᴮ U)))) = (U =ᴮ W) := by
  rw [bSet.eq_iff_subset_subset,bSet.subset_unfold',bSet.subset_unfold',iInf_inf_eq]

theorem natLEFormula_realize (x y : bSet B) :
    boolean_realize_bounded_formula (S := V B) (DVec.cons x (DVec.cons y DVec.nil))
      natLEFormula DVec.nil = (x =ᴮ y) ⊔ (x ∈ᴮ y) := by
  simp only [natLEFormula,boolean_realize_bounded_formula_or,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_formula,boolean_realize_bounded_term,DVec.nth,V_eq]

theorem natSuccFormula_realize (x y : bSet B) :
    boolean_realize_bounded_formula (S := V B) (DVec.cons x (DVec.cons y DVec.nil))
      natSuccFormula DVec.nil = (y =ᴮ bSet.succ x) := by
  simp only [natSuccFormula,bd_biimp,boolean_realize_bounded_formula_or,boolean_realize_bounded_formula_and,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_formula,boolean_realize_bounded_term,DVec.nth,V_eq,V_forall]
  rw [← forall_iff_mem_eq]
  exact iInf_congr (fun z => by rw [show (z ∈ᴮ bSet.succ x) = (z =ᴮ x) ⊔ (z ∈ᴮ x) from bSet.mem_insert1])

theorem natLEFormula_checked (a b : ℕ) :
    boolean_realize_bounded_formula (S := V B) (DVec.cons (bSet.of_nat a) (DVec.cons (bSet.of_nat b) DVec.nil))
      natLEFormula DVec.nil = if a ≤ b then ⊤ else ⊥ := by
  rw [natLEFormula_realize]
  by_cases he : a = b
  · subst b
    rw [if_pos le_rfl]
    exact le_antisymm le_top (bSet.bv_refl.trans le_sup_left)
  · rw [bSet.of_nat_inj' he,bot_sup_eq]
    by_cases ha : a < b
    · rw [if_pos ha.le]
      exact le_antisymm le_top (bSet.of_nat_mem_of_lt' ha)
    · rw [if_neg (fun h => ha (lt_of_le_of_ne h he))]
      exact bSet.not_check_mem_iff.mp (fun h => ha (PSet.lt_of_ofNat_mem h))

theorem natSuccFormula_checked (a b : ℕ) :
    boolean_realize_bounded_formula (S := V B) (DVec.cons (bSet.of_nat a) (DVec.cons (bSet.of_nat b) DVec.nil))
      natSuccFormula DVec.nil = if b = a+1 then ⊤ else ⊥ := by
  rw [natSuccFormula_realize,← bSet.check_succ_eq_succ_check (n := a)]
  by_cases h : b = a+1
  · rw [if_pos h,h]
    exact le_antisymm le_top bSet.bv_refl
  · rw [if_neg h,bSet.of_nat_inj' h]

private def relationPairFormula (f : F 2) : F 1 :=
  bd_ex (bd_and (mem' (v 0) ω') (bd_ex (bd_and (mem' (v 0) ω')
    (bd_and (bd_equal (v 2) (pair' (v 1) (v 0)))
      (PaperFormula.instantiate f (DVec.cons (v 1) (DVec.cons (v 0) DVec.nil)))))))

private theorem relationPairFormula_realize (f : F 2) (z : bSet B) :
    boolean_realize_bounded_formula (S := V B) (DVec.cons z DVec.nil) (relationPairFormula f) DVec.nil =
      ⨆ (x : bSet B), (x ∈ᴮ bSet.omega) ⊓ ⨆ (y : bSet B), (y ∈ᴮ bSet.omega) ⊓
        ((z =ᴮ bSet.pair x y) ⊓
          boolean_realize_bounded_formula (S := V B) (DVec.cons x (DVec.cons y DVec.nil)) f DVec.nil) := by
  simp only [relationPairFormula,PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_formula_ex,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',boolean_realize_bounded_formula,
    boolean_realize_bounded_term_omega',boolean_realize_bounded_term_pair',boolean_realize_bounded_term,DVec.nth,V_eq,V_exists]

private theorem relationPair_mem (f : F 2) (R : ℕ → ℕ → Prop) [DecidableRel R] (z : bSet B)
    (hLeft : ∀ y : bSet B, bSet.B_ext (fun x =>
      boolean_realize_bounded_formula (S := V B) (DVec.cons x (DVec.cons y DVec.nil)) f DVec.nil))
    (hRight : ∀ x : bSet B, bSet.B_ext (fun y =>
      boolean_realize_bounded_formula (S := V B) (DVec.cons x (DVec.cons y DVec.nil)) f DVec.nil))
    (hChecked : ∀ a b : ℕ,
      boolean_realize_bounded_formula (S := V B) (DVec.cons (bSet.of_nat a) (DVec.cons (bSet.of_nat b) DVec.nil))
        f DVec.nil = if R a b then ⊤ else ⊥) :
    boolean_realize_bounded_formula (S := V B) (DVec.cons z DVec.nil) (relationPairFormula f) DVec.nil =
      (z ∈ᴮ bSet.check'' fun p : {p : ℕ × ℕ // R p.1 p.2} => bSet.pair (bSet.of_nat p.val.1) (bSet.of_nat p.val.2)) := by
  let P (x y : bSet B) := boolean_realize_bounded_formula (S := V B) (DVec.cons x (DVec.cons y DVec.nil)) f DVec.nil
  have hPL (y : bSet B) : bSet.B_ext (fun x => (z =ᴮ bSet.pair x y) ⊓ P x y) :=
    bSet.B_ext_inf (bSet.B_ext_term _ _ bSet.B_ext_bv_eq_right (fun h => bSet.pair_congr h bSet.bv_refl)) (hLeft y)
  have hPR (x : bSet B) : bSet.B_ext (fun y => (z =ᴮ bSet.pair x y) ⊓ P x y) :=
    bSet.B_ext_inf (bSet.B_ext_term _ _ bSet.B_ext_bv_eq_right (fun h => bSet.pair_congr bSet.bv_refl h)) (hRight x)
  rw [relationPairFormula_realize]
  change (⨆ (x : bSet B), (x ∈ᴮ bSet.omega) ⊓ ⨆ (y : bSet B), (y ∈ᴮ bSet.omega) ⊓
    ((z =ᴮ bSet.pair x y) ⊓ P x y)) = _
  rw [A4CH.omega_indexed_exists _ (bSet.B_ext_iSup (h := fun y => bSet.B_ext_inf bSet.B_ext_const (hPL y)))]
  have hInner (a : ℕ) := A4CH.omega_indexed_exists _ (hPR (bSet.of_nat a))
  calc
    _ = (⨆ (a : ℕ) (b : ℕ), (z =ᴮ bSet.pair (bSet.of_nat a) (bSet.of_nat b)) ⊓
        P (bSet.of_nat a) (bSet.of_nat b)) := iSup_congr hInner
    _ = _ := by
      simp only [P,hChecked,bSet.mem_unfold]
      apply le_antisymm
      · apply iSup_le
        intro a
        apply iSup_le
        intro b
        by_cases h : R a b
        · rw [if_pos h,inf_top_eq]
          exact le_iSup_of_le ⟨(a,b),h⟩ (by
            change _ ≤ (⊤ : B) ⊓ (z =ᴮ bSet.pair (bSet.of_nat a) (bSet.of_nat b))
            exact le_inf le_top le_rfl)
        · rw [if_neg h,inf_bot_eq]
          exact bot_le
      · apply iSup_le
        rintro ⟨⟨a,b⟩,h⟩
        exact le_iSup_of_le a (le_iSup_of_le b (by
          rw [if_pos h,inf_top_eq]
          exact inf_le_right))

theorem natLEPair_mem (z : bSet B) :
    boolean_realize_bounded_formula (S := V B) (DVec.cons z DVec.nil) (relationPairFormula natLEFormula) DVec.nil =
      (z ∈ᴮ A4CH.modelNatLEGraph B) := by
  apply relationPair_mem natLEFormula (· ≤ ·) z
  · intro y
    simp only [natLEFormula_realize]
    exact bSet.B_ext_sup (h₁ := bSet.B_ext_bv_eq_left) (h₂ := bSet.B_ext_mem_left)
  · intro x
    simp only [natLEFormula_realize]
    exact bSet.B_ext_sup (h₁ := bSet.B_ext_bv_eq_right) (h₂ := bSet.B_ext_mem_right)
  · exact natLEFormula_checked

theorem natSuccPair_mem (z : bSet B) :
    boolean_realize_bounded_formula (S := V B) (DVec.cons z DVec.nil) (relationPairFormula natSuccFormula) DVec.nil =
      (z ∈ᴮ A4CH.modelNatSuccGraph B) := by
  have h := relationPair_mem natSuccFormula (fun a b => b = a+1) z
    (fun y => by
      simp only [natSuccFormula_realize]
      exact bSet.B_ext_term _ _ bSet.B_ext_bv_eq_right bSet.B_congr_succ)
    (fun x => by simp only [natSuccFormula_realize]; exact bSet.B_ext_bv_eq_left)
    natSuccFormula_checked
  rw [h,bSet.mem_unfold,bSet.mem_unfold]
  change (⨆ p : {p : ℕ × ℕ // p.2 = p.1+1},
    (⊤ : B) ⊓ (z =ᴮ bSet.pair (bSet.of_nat p.val.1) (bSet.of_nat p.val.2))) =
      ⨆ a : ℕ, (⊤ : B) ⊓ (z =ᴮ bSet.pair (bSet.of_nat a) (bSet.of_nat (a+1)))
  apply le_antisymm
  · apply iSup_le
    rintro ⟨⟨a,b⟩,h⟩
    change b = a+1 at h
    subst b
    exact le_iSup (fun a : ℕ => (⊤ : B) ⊓ (z =ᴮ bSet.pair (bSet.of_nat a) (bSet.of_nat (a+1)))) a
  · apply iSup_le
    intro a
    exact le_iSup (fun p : {p : ℕ × ℕ // p.2 = p.1+1} =>
      (⊤ : B) ⊓ (z =ᴮ bSet.pair (bSet.of_nat p.val.1) (bSet.of_nat p.val.2))) ⟨(a,a+1),rfl⟩

private def relationGraphFormula (f : F 2) : F 1 :=
  bd_all (bd_biimp (mem' (v 0) (v 1))
    (PaperFormula.instantiate (relationPairFormula f) (DVec.cons (v 0) DVec.nil)))

/-- The set argument is the unique inclusive natural-order graph. -/
def natLEGraphFormula : F 1 := relationGraphFormula natLEFormula

/-- The set argument is the unique natural successor graph. -/
def natSuccGraphFormula : F 1 := relationGraphFormula natSuccFormula

private theorem relationGraphFormula_realize (f : F 2) (G H : bSet B)
    (h : ∀ z : bSet B, boolean_realize_bounded_formula (S := V B) (DVec.cons z DVec.nil)
      (relationPairFormula f) DVec.nil = (z ∈ᴮ H)) :
    boolean_realize_bounded_formula (S := V B) (DVec.cons G DVec.nil) (relationGraphFormula f) DVec.nil =
      (G =ᴮ H) := by
  simp only [relationGraphFormula,bd_biimp,PaperFormula.realize_instantiate,DVec.map,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',boolean_realize_bounded_formula,
    boolean_realize_bounded_term,DVec.nth,V_forall,h]
  exact forall_iff_mem_eq G H

theorem natLEGraphFormula_realize (G : bSet B) :
    boolean_realize_bounded_formula (S := V B) (DVec.cons G DVec.nil) natLEGraphFormula DVec.nil =
      (G =ᴮ A4CH.modelNatLEGraph B) :=
  relationGraphFormula_realize natLEFormula _ _ natLEPair_mem

theorem natSuccGraphFormula_realize (G : bSet B) :
    boolean_realize_bounded_formula (S := V B) (DVec.cons G DVec.nil) natSuccGraphFormula DVec.nil =
      (G =ᴮ A4CH.modelNatSuccGraph B) :=
  relationGraphFormula_realize natSuccFormula _ _ natSuccPair_mem

#print axioms natLEGraphFormula_realize
#print axioms natSuccGraphFormula_realize

end A4NaturalFormula
