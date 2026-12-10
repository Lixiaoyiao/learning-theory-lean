import A4CHBorelExperimentFormula
import A4CHNamedGraphOfValues

/-! Internally countable Borel generators, point separation, and exact
readings of a presentation along the checked naturals. -/

open Fol Lattice A4Borel
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : bounded_term L_ZFC n := bd_var i

/-- The free arguments are the family and its enumerating graph. -/
def generatorRangeFormula : F 2 :=
  bd_all (bd_biimp (mem' (v 0) (v 1))
    (bd_ex (bd_and (mem' (v 0) ω') (mem' (pair' (v 0) (v 1)) (v 3)))))

def generatorRangeValue (C g : bSet B) : B :=
  ⨅ U : bSet B, biimp (U ∈ᴮ C) (⨆ n : bSet B, (n ∈ᴮ bSet.omega) ⊓ (bSet.pair n U ∈ᴮ g))

theorem generatorRangeFormula_realize (C g : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons C (.cons g .nil)) generatorRangeFormula .nil =
      generatorRangeValue C g := by
  simp only [generatorRangeFormula,generatorRangeValue,bd_biimp,boolean_realize_bounded_formula,
    boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_term,boolean_realize_bounded_term_pair',boolean_realize_bounded_term_omega',
    DVec.nth,V_forall,V_exists]

/-- The free arguments are the set of tests and the carrier. -/
def separatesPointsFormula : F 2 :=
  bd_all (bd_imp (mem' (v 0) (v 2)) (bd_all (bd_imp (mem' (v 0) (v 3))
    (bd_imp (bd_all (bd_imp (mem' (v 0) (v 3))
      (bd_biimp (mem' (v 2) (v 0)) (mem' (v 1) (v 0))))) (bd_equal (v 1) (v 0))))))

def separatesPointsValue (C X : bSet B) : B :=
  ⨅ x : bSet B, (x ∈ᴮ X) ⟹ ⨅ y : bSet B, (y ∈ᴮ X) ⟹
    ((⨅ U : bSet B, (U ∈ᴮ C) ⟹ biimp (x ∈ᴮ U) (y ∈ᴮ U)) ⟹ (x =ᴮ y))

theorem separatesPointsFormula_realize (C X : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons C (.cons X .nil)) separatesPointsFormula .nil =
      separatesPointsValue C X := by
  simp only [separatesPointsFormula,separatesPointsValue,bd_biimp,boolean_realize_bounded_formula,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_term,DVec.nth,V_forall,V_eq]

/-- The free arguments are the Borel algebra, carrier, generator family
and enumerating graph. The enumeration covers the whole generator family. -/
def countableBorelPresentationFormula : F 4 :=
  bd_and (bd_and
    (PaperFormula.instantiate typedFunctionFormula (.cons (v 3) (.cons (Powerset (v 1)) (.cons ω' .nil))))
    (PaperFormula.instantiate generatorRangeFormula (.cons (v 2) (.cons (v 3) .nil))))
    (bd_and
      (PaperFormula.instantiate generatedBorelFamilyFormula (.cons (v 0) (.cons (v 1) (.cons (v 2) .nil))))
      (PaperFormula.instantiate separatesPointsFormula (.cons (v 2) (.cons (v 1) .nil))))

theorem countableBorelPresentationFormula_realize (σ X C g : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (.cons σ (.cons X (.cons C (.cons g .nil)))) countableBorelPresentationFormula .nil =
      (bSet.is_function bSet.omega (bSet.bv_powerset X) g ⊓ generatorRangeValue C g) ⊓
        ((σ =ᴮ generatedBorelName X C) ⊓ separatesPointsValue C X) := by
  simp only [countableBorelPresentationFormula,PaperFormula.realize_instantiate,DVec.map,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_term,boolean_realize_bounded_term_Powerset',
    boolean_realize_bounded_term_omega',DVec.nth,typedFunctionFormula_realize,generatorRangeFormula_realize,
    realize_generatedBorelFamilyFormula,generatedBorelFamilyValue_eq,separatesPointsFormula_realize]

theorem generatorRange_image_subset {G : B} {X C g : bSet B}
    (hf : G ≤ bSet.is_function bSet.omega (bSet.bv_powerset X) g)
    (hR : G ≤ generatorRangeValue C g) :
    G ≤ C ⊆ᴮ bSet.image bSet.omega (bSet.bv_powerset X) g := by
  apply namedEvent_subset_of_mem
  intro U
  let D := G ⊓ (U ∈ᴮ C)
  have h : D ≤ ⨆ n : bSet B, (n ∈ᴮ bSet.omega) ⊓ (bSet.pair n U ∈ᴮ g) :=
    (le_inf (inf_le_left.trans (hR.trans (iInf_le _ U) |>.trans biimp_mp)) inf_le_right).trans bv_imp_elim
  apply le_trans (le_inf le_rfl h)
  rw [inf_iSup_eq']
  apply iSup_le
  intro n
  apply bSet.mem_image_iff.mpr
  have hm := inf_le_right.trans inf_le_right
    (a := D ⊓ ((n ∈ᴮ bSet.omega) ⊓ (bSet.pair n U ∈ᴮ g)))
  exact ⟨bSet.mem_right_of_prod_mem
    (bSet.mem_of_mem_subset (inf_le_left.trans (inf_le_left.trans (hf.trans inf_le_right))) hm),
    le_iSup_of_le n inf_le_right⟩

theorem exists_generator_readings {G : B} {X C g : bSet B}
    (hf : G ≤ bSet.is_function bSet.omega (bSet.bv_powerset X) g)
    (hR : G ≤ generatorRangeValue C g) (hs : G ≤ separatesPointsValue C X) :
    ∃ E : ℕ → bSet B, (∀ n, G ≤ E n ∈ᴮ generatedBorelName X C) ∧
      ∀ x y : bSet B, ((G ⊓ (x ∈ᴮ X)) ⊓ (y ∈ᴮ X)) ⊓
        (⨅ i : ℕ, biimp (x ∈ᴮ E i) (y ∈ᴮ E i)) ≤ x =ᴮ y := by
  have he (n : ℕ) := namedFunction_value_exists hf
    (le_top.trans (bSet.of_nat_mem_omega (n := n)))
  choose E hE hGraph using he
  have hGen : G ≤ C ⊆ᴮ bSet.bv_powerset X :=
    bSet.subset_trans' (generatorRange_image_subset hf hR) bSet.image_subset
  refine ⟨E,fun n => bSet.mem_of_mem_subset (generatedBorelName_contains hGen) ?_,?_⟩
  · exact (le_inf (hR.trans ((iInf_le _ (E n)).trans biimp_mpr))
      (le_iSup_of_le (bSet.of_nat n) (le_inf (le_top.trans bSet.of_nat_mem_omega) (hGraph n)))).trans bv_imp_elim
  intro x y
  let D := ((G ⊓ (x ∈ᴮ X)) ⊓ (y ∈ᴮ X)) ⊓ (⨅ i : ℕ, biimp (x ∈ᴮ E i) (y ∈ᴮ E i))
  have hD : D ≤ G := inf_le_left.trans (inf_le_left.trans inf_le_left)
  have hx : D ≤ x ∈ᴮ X := inf_le_left.trans (inf_le_left.trans inf_le_right)
  have hy : D ≤ y ∈ᴮ X := inf_le_left.trans inf_le_right
  refine (le_inf ((le_inf ((le_inf (hD.trans (hs.trans (iInf_le _ x))) hx).trans bv_imp_elim |>.trans
    (iInf_le _ y)) hy).trans bv_imp_elim) ?_).trans bv_imp_elim
  apply le_iInf
  intro U
  rw [← _root_.deduction]
  have hU : D ⊓ (U ∈ᴮ C) ≤ ⨆ n : ℕ, bSet.pair (bSet.of_nat n) U ∈ᴮ g := by
    apply le_trans _ (omega_indexed_exists (fun n => bSet.pair n U ∈ᴮ g) bSet.B_ext_pair_mem_left).le
    exact (le_inf (inf_le_left.trans (hD.trans (hR.trans ((iInf_le _ U).trans biimp_mp))))
      inf_le_right).trans bv_imp_elim
  refine (le_inf le_rfl hU).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro n
  let A := (D ⊓ (U ∈ᴮ C)) ⊓ (bSet.pair (bSet.of_nat n) U ∈ᴮ g)
  have hA : A ≤ D := inf_le_left.trans inf_le_left
  have heq : A ≤ U =ᴮ E n :=
    bSet.eq_of_is_func_of_eq (hA.trans (hD.trans (hf.trans (inf_le_left.trans inf_le_left))))
      bSet.bv_refl inf_le_right (hA.trans (hD.trans (hGraph n)))
  have hb := hA.trans ((show D ≤ ⨅ i : ℕ, biimp (x ∈ᴮ E i) (y ∈ᴮ E i) from inf_le_right).trans (iInf_le _ n))
  apply le_inf
  · apply _root_.deduction.mp
    have hm := bSet.mem_congr bSet.bv_refl (inf_le_left.trans heq) (show A ⊓ (x ∈ᴮ U) ≤ x ∈ᴮ U from inf_le_right)
    exact bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans heq))
      ((le_inf (inf_le_left.trans (hb.trans biimp_mp)) hm).trans bv_imp_elim)
  · apply _root_.deduction.mp
    have hm := bSet.mem_congr bSet.bv_refl (inf_le_left.trans heq) (show A ⊓ (y ∈ᴮ U) ≤ y ∈ᴮ U from inf_le_right)
    exact bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans heq))
      ((le_inf (inf_le_left.trans (hb.trans biimp_mpr)) hm).trans bv_imp_elim)

#print axioms countableBorelPresentationFormula_realize
#print axioms exists_generator_readings
end A4CH
