import A4CHNamedIidNestedFormula
import A4CHNamedProductProbabilityFormula

/-! An internal recursive sequence of finite iid probability graphs.
Four natural-indexed functions carry the record space, Borel algebra,
probability graph and null family at each stage. -/

open A4Borel A4BooleanReal Lattice Fol
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]
private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev T (n : ℕ) := bounded_term L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : T n := bd_var i
private def look {n : ℕ} (g x y : T n) : F n := mem' (pair' x y) g
private def allNat {n : ℕ} (f : F (n+1)) : F n := bd_all (bd_imp (mem' (v 0) ω') f)

private theorem allNat_realize {k : ℕ} (p : DVec (bSet B) k) (f : F (k+1)) :
    boolean_realize_bounded_formula (S := V B) p (allNat f) .nil =
      ⨅ n : ℕ, boolean_realize_bounded_formula (S := V B) (.cons (bSet.of_nat n) p) f .nil := by
  simp only [allNat,boolean_realize_bounded_formula,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_term,boolean_realize_bounded_term_omega',V_forall]
  exact omega_indexed_forall _ (B_ext_left_realize_bounded_formula f p)

structure NamedIidProbabilitySeriesNames (B : Type) [NontrivialCompleteBooleanAlgebra B] where
  carriers : bSet B
  families : bSet B
  graphs : bSet B
  nulls : bSet B
  input : bSet B
  inputBorel : bSet B
  inputMeasure : bSet B
  mul : bSet B
  reals : bSet B
  zero : bSet B
  one : bSet B
  add : bSet B

def NamedIidProbabilitySeriesNames.arguments (d : NamedIidProbabilitySeriesNames B) : DVec (bSet B) 12 :=
  .cons d.carriers (.cons d.families (.cons d.graphs (.cons d.nulls (.cons d.input (.cons d.inputBorel
    (.cons d.inputMeasure (.cons d.mul (.cons d.reals (.cons d.zero (.cons d.one (.cons d.add .nil)))))))))))

def namedNatTotalGraphValue (g : bSet B) : B :=
  bSet.is_func g ⊓ ⨅ n : ℕ, ⨆ y : bSet B, bSet.pair (bSet.of_nat n) y ∈ᴮ g

def namedNatTotalGraphFormula : F 1 :=
  bd_and is_func_f (allNat (bd_ex (look (v 2) (v 1) (v 0))))

theorem namedNatTotalGraphFormula_realize (g : bSet B) :
    boolean_realize_bounded_formula (S := V B) (.cons g .nil) namedNatTotalGraphFormula .nil =
      namedNatTotalGraphValue g := by
  simp only [namedNatTotalGraphFormula,namedNatTotalGraphValue,boolean_realize_bounded_formula_and,
    realize_is_func_f,allNat_realize,look,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_term_pair',boolean_realize_bounded_term,DVec.nth,V_exists]

private def threeRows {n : ℕ} (k z σ g Zs Ss Gs : T n) : F n :=
  bd_and (bd_and (look Zs k z) (look Ss k σ)) (look Gs k g)

def namedIidSeriesRowValue (k z σ g Zs Ss Gs : bSet B) : B :=
  ((bSet.pair k z ∈ᴮ Zs) ⊓ (bSet.pair k σ ∈ᴮ Ss)) ⊓ (bSet.pair k g ∈ᴮ Gs)

private def legalAtFormula : F 13 :=
  bd_all (bd_all (bd_all (bd_all (bd_imp
    (bd_and (threeRows (v 4) (v 3) (v 2) (v 1) (v 5) (v 6) (v 7)) (look (v 8) (v 4) (v 0)))
    (bd_and (bd_and
      (PaperFormula.instantiate iidNestedCarrierFormula (.cons (v 3) (.cons (v 4) (.cons (v 9) .nil))))
      (bd_imp (PaperFormula.instantiate A4NaturalFormula.natZeroFormula (.cons (v 4) .nil))
        (bd_equal (v 2) (Powerset (v 3)))))
      (PaperFormula.instantiate namedProbabilityLawFormula
        (.cons (v 1) (.cons (v 2) (.cons (v 3) (.cons (v 13) (.cons (v 14) (.cons (v 15)
          (.cons (v 0) (.cons (v 16) .nil))))))))))))))

def namedIidSeriesLegalAtValue (d : NamedIidProbabilitySeriesNames B) (n : ℕ) : B :=
  ⨅ Z : bSet B, ⨅ σ : bSet B, ⨅ g : bSet B, ⨅ N : bSet B,
    (namedIidSeriesRowValue (bSet.of_nat n) Z σ g d.carriers d.families d.graphs ⊓
      (bSet.pair (bSet.of_nat n) N ∈ᴮ d.nulls)) ⟹
      (((Z =ᴮ namedIidCarrier n d.input) ⊓ ((bSet.of_nat n : bSet B) =ᴮ bSet.of_nat 0 ⟹
        (σ =ᴮ bSet.bv_powerset Z))) ⊓
        boolean_realize_bounded_formula (S := V B)
          (namedProbabilityLawArguments Z σ g d.reals d.zero d.one N d.add) namedProbabilityLawFormula .nil)

set_option maxHeartbeats 1200000 in
private theorem legalAtFormula_realize (d : NamedIidProbabilitySeriesNames B) (n : ℕ) :
    boolean_realize_bounded_formula (S := V B) (.cons (bSet.of_nat n) d.arguments) legalAtFormula .nil =
      namedIidSeriesLegalAtValue d n := by
  simp only [legalAtFormula,namedIidSeriesLegalAtValue,threeRows,namedIidSeriesRowValue,look,
    NamedIidProbabilitySeriesNames.arguments,namedProbabilityLawArguments,
    PaperFormula.realize_instantiate,DVec.map,iidNestedCarrierFormula_realize_checked,
    A4NaturalFormula.natZeroFormula_realize,boolean_realize_bounded_formula_and,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_term_Powerset',
    boolean_realize_bounded_term_pair',boolean_realize_bounded_formula,boolean_realize_bounded_term,DVec.nth,V_eq,V_forall]
  rfl

private def stepAtFormula : F 8 :=
  bd_all (bd_all (bd_all (bd_all (bd_all (bd_all (bd_all (bd_imp
    (bd_and (bd_and
      (PaperFormula.instantiate A4NaturalFormula.natSuccFormula (.cons (v 7) (.cons (v 6) .nil)))
      (threeRows (v 7) (v 5) (v 4) (v 3) (v 8) (v 9) (v 10)))
      (threeRows (v 6) (v 2) (v 1) (v 0) (v 8) (v 9) (v 10)))
    (bd_and
      (PaperFormula.instantiate productSpaceFormula (.cons (v 2) (.cons (v 11) (.cons (v 5) .nil))))
      (PaperFormula.instantiate namedProductProbabilityFormula
        (.cons (v 1) (.cons (v 11) (.cons (v 5) (.cons (v 12) (.cons (v 4) (.cons (v 0)
          (.cons (v 13) (.cons (v 3) (.cons (v 14) .nil))))))))))))))))))

def namedIidSeriesStepAtValue (d : NamedIidProbabilitySeriesNames B) (n : ℕ) : B :=
  ⨅ m : bSet B, ⨅ Z : bSet B, ⨅ σ : bSet B, ⨅ g : bSet B,
    ⨅ W : bSet B, ⨅ τ : bSet B, ⨅ h : bSet B,
      (((m =ᴮ bSet.of_nat (n+1)) ⊓ namedIidSeriesRowValue (bSet.of_nat n) Z σ g d.carriers d.families d.graphs) ⊓
        namedIidSeriesRowValue m W τ h d.carriers d.families d.graphs) ⟹
        ((W =ᴮ bSet.prod d.input Z) ⊓
          boolean_realize_bounded_formula (S := V B)
            (namedProductProbabilityArguments d.input Z d.inputBorel σ τ d.inputMeasure g h d.mul)
            namedProductProbabilityFormula .nil)

private def NamedIidProbabilitySeriesNames.stepArguments (d : NamedIidProbabilitySeriesNames B) : DVec (bSet B) 7 :=
  .cons d.carriers (.cons d.families (.cons d.graphs (.cons d.input (.cons d.inputBorel (.cons d.inputMeasure
    (.cons d.mul .nil))))))

set_option maxHeartbeats 1350000 in
private theorem stepAtFormula_realize (d : NamedIidProbabilitySeriesNames B) (n : ℕ) :
    boolean_realize_bounded_formula (S := V B) (.cons (bSet.of_nat n) d.stepArguments) stepAtFormula .nil =
      namedIidSeriesStepAtValue d n := by
  have hs : bSet.succ (bSet.of_nat n : bSet B) = bSet.of_nat (n+1) := bSet.check_succ_eq_succ_check.symm
  simp only [stepAtFormula,namedIidSeriesStepAtValue,threeRows,namedIidSeriesRowValue,look,
    NamedIidProbabilitySeriesNames.stepArguments,namedProductProbabilityArguments,
    PaperFormula.realize_instantiate,DVec.map,A4NaturalFormula.natSuccFormula_realize,productSpaceFormula_realize,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_term_pair',boolean_realize_bounded_formula,boolean_realize_bounded_term,DVec.nth,V_forall,hs]
  rfl

/-- Free variables are the four series graphs, input carrier, input sigma
algebra, input measure, and the multiplication, real, zero, unit and addition names. -/
def namedIidProbabilitySeriesFormula : F 12 :=
  bd_and (bd_and (bd_and
    (bd_and (PaperFormula.instantiate namedNatTotalGraphFormula (.cons (v 0) .nil))
      (PaperFormula.instantiate namedNatTotalGraphFormula (.cons (v 1) .nil)))
    (bd_and (PaperFormula.instantiate namedNatTotalGraphFormula (.cons (v 2) .nil))
      (PaperFormula.instantiate namedNatTotalGraphFormula (.cons (v 3) .nil))))
    (allNat legalAtFormula))
    (PaperFormula.instantiate (allNat stepAtFormula) (.cons (v 0) (.cons (v 1) (.cons (v 2)
      (.cons (v 4) (.cons (v 5) (.cons (v 6) (.cons (v 7) .nil))))))))

def namedIidProbabilitySeriesValue (d : NamedIidProbabilitySeriesNames B) : B :=
  (((namedNatTotalGraphValue d.carriers ⊓ namedNatTotalGraphValue d.families) ⊓
      (namedNatTotalGraphValue d.graphs ⊓ namedNatTotalGraphValue d.nulls)) ⊓
    (⨅ n : ℕ, namedIidSeriesLegalAtValue d n)) ⊓ (⨅ n : ℕ, namedIidSeriesStepAtValue d n)

set_option maxHeartbeats 1200000 in
theorem namedIidProbabilitySeriesFormula_realize (d : NamedIidProbabilitySeriesNames B) :
    boolean_realize_bounded_formula (S := V B) d.arguments namedIidProbabilitySeriesFormula .nil =
      namedIidProbabilitySeriesValue d := by
  simp only [namedIidProbabilitySeriesFormula,namedIidProbabilitySeriesValue,
    boolean_realize_bounded_formula_and,PaperFormula.realize_instantiate,DVec.map,
    namedNatTotalGraphFormula_realize,allNat_realize,
    NamedIidProbabilitySeriesNames.arguments,boolean_realize_bounded_term,DVec.nth]
  have hLegal := iInf_congr (legalAtFormula_realize d)
  have hStep := iInf_congr (stepAtFormula_realize d)
  exact congrArg₂ (· ⊓ ·) (congrArg (fun x =>
    ((namedNatTotalGraphValue d.carriers ⊓ namedNatTotalGraphValue d.families) ⊓
      (namedNatTotalGraphValue d.graphs ⊓ namedNatTotalGraphValue d.nulls)) ⊓ x) hLegal) hStep

#print axioms namedIidProbabilitySeriesFormula_realize
end A4CH
