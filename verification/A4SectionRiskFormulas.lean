import A4FormulaSubstitution
import A4CheckedRationals

/-! The first-order rule, successful section and admissibility components
used by the test-first probability risk cuts. -/

open Fol Lattice bSet
open LeanPapers.DirectSums.Risk
open scoped Flypitch bSet Classical

noncomputable section

namespace A4SectionRisk

abbrev Algebra (J : Type) := RandomRealProbabilityAlgebra J
abbrev Name (J : Type) := bSet (Algebra J)

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]
private abbrev T (n : ℕ) := bounded_term L_ZFC n
private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : T n := bd_var i

private def look {n : ℕ} (g k a : T n) : F n := mem' (pair' k a) g
private def allIn {n : ℕ} (a : T (n+1)) (f : F (n+1)) : F n := bd_all (bd_imp (mem' (v 0) a) f)
private def exIn {n : ℕ} (a : T (n+1)) (f : F (n+1)) : F n := bd_ex (bd_and (mem' (v 0) a) f)
private def iffF {n : ℕ} (p q : F n) : F n := bd_and (bd_imp p q) (bd_imp q p)
private def iffV (p q : B) : B := (p ⟹ q) ⊓ (q ⟹ p)

/-- A graph is functional and total on the typed decision domain. Its
ordered key is the training record and test point paired with an observation. -/
def ruleGraphFormula : F 5 :=
  bd_and (is_func_f.cast (by decide))
    (allIn (v 2) (allIn (v 4) (allIn (v 6) (exIn (v 8)
      (look (v 4) (pair' (pair' (v 3) (v 2)) (v 1)) (v 0))))))

def ruleGraphValue (rule train test obs labels : bSet B) : B :=
  is_func rule ⊓ ⨅ s : bSet B, (s ∈ᴮ train) ⟹
    ⨅ x : bSet B, (x ∈ᴮ test) ⟹ ⨅ a : bSet B, (a ∈ᴮ obs) ⟹
      ⨆ y : bSet B, (y ∈ᴮ labels) ⊓ (bSet.pair (bSet.pair (bSet.pair s x) a) y ∈ᴮ rule)

theorem ruleGraphFormula_realize (rule train test obs labels : bSet B) :
    boolean_realize_bounded_formula (S := V (B))
      (DVec.cons rule (DVec.cons train (DVec.cons test (DVec.cons obs (DVec.cons labels DVec.nil)))))
      ruleGraphFormula DVec.nil = ruleGraphValue rule train test obs labels := by
  simp only [ruleGraphFormula,ruleGraphValue,allIn,exIn,look,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_ex,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_formula,boolean_realize_bounded_term_pair',
    boolean_realize_bounded_term,boolean_realize_cast_bounded_formula,realize_is_func_f,DVec.trunc,
    DVec.nth,V_forall,V_exists]

/-- Free variables are rule graph, observation graph, label graph,
observation and label carriers, target, training record, test point. -/
def successAtFormula : F 8 :=
  exIn (v 4) (exIn (v 6)
    (bd_and (bd_and
      (look (v 3) (pair' (v 7) (pair' (v 8) (v 9))) (v 1))
      (look (v 4) (pair' (v 7) (pair' (v 8) (v 9))) (v 0)))
      (look (v 2) (pair' (pair' (v 8) (v 9)) (v 1)) (v 0))))

def successAtValue (rule observations labels obsCarrier labelCarrier t s x : bSet B) : B :=
  let key := bSet.pair t (bSet.pair s x)
  ⨆ a : bSet B, (a ∈ᴮ obsCarrier) ⊓ ⨆ y : bSet B, (y ∈ᴮ labelCarrier) ⊓
    (((bSet.pair key a ∈ᴮ observations) ⊓ (bSet.pair key y ∈ᴮ labels)) ⊓
      (bSet.pair (bSet.pair (bSet.pair s x) a) y ∈ᴮ rule))

theorem successAtFormula_realize (rule observations labels obsCarrier labelCarrier t s x : bSet B) :
    boolean_realize_bounded_formula (S := V (B))
      (DVec.cons rule (DVec.cons observations (DVec.cons labels (DVec.cons obsCarrier (DVec.cons labelCarrier
        (DVec.cons t (DVec.cons s (DVec.cons x DVec.nil))))))))
      successAtFormula DVec.nil = successAtValue rule observations labels obsCarrier labelCarrier t s x := by
  simp only [successAtFormula,successAtValue,exIn,look,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_ex,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_term_pair',
    boolean_realize_bounded_term,DVec.nth,V_exists]

private def atFormula {n : ℕ} (rule obs lab A Y t s x : T n) : F n :=
  PaperFormula.instantiate successAtFormula
    (DVec.cons rule (DVec.cons obs (DVec.cons lab (DVec.cons A (DVec.cons Y
      (DVec.cons t (DVec.cons s (DVec.cons x DVec.nil))))))))

/-- Given a rule, target and training record, a set is exactly the
successful section on the test carrier. The last two inputs are the test
carrier and the proposed section. -/
def successSectionFormula : F 9 :=
  bd_all (iffF (mem' (v 0) (v 9))
    (bd_and (mem' (v 0) (v 8)) (atFormula (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 0))))

def successSectionValue (rule obs lab A Y t s X event : bSet B) : B :=
  ⨅ x : bSet B, iffV (x ∈ᴮ event) ((x ∈ᴮ X) ⊓ successAtValue rule obs lab A Y t s x)

theorem successSectionFormula_realize (rule obs lab A Y t s X event : bSet B) :
    boolean_realize_bounded_formula (S := V (B))
      (DVec.cons rule (DVec.cons obs (DVec.cons lab (DVec.cons A (DVec.cons Y
        (DVec.cons t (DVec.cons s (DVec.cons X (DVec.cons event DVec.nil)))))))))
      successSectionFormula DVec.nil = successSectionValue rule obs lab A Y t s X event := by
  simp only [successSectionFormula,successSectionValue,iffF,iffV,atFormula,
    PaperFormula.realize_instantiate,DVec.map,successAtFormula_realize,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_formula,boolean_realize_bounded_term,DVec.nth,V_forall]

private def sectionFormula {n : ℕ} (rule obs lab A Y t s X event : T n) : F n :=
  PaperFormula.instantiate successSectionFormula
    (DVec.cons rule (DVec.cons obs (DVec.cons lab (DVec.cons A (DVec.cons Y
      (DVec.cons t (DVec.cons s (DVec.cons X (DVec.cons event DVec.nil)))))))))

/-- Look up the test measure of the actual successful section. The last
two inputs are the test-measure evaluation graph and the value to verify. -/
def sectionProbabilityFormula : F 10 :=
  bd_ex (bd_and (sectionFormula (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 0))
    (look (v 9) (v 0) (v 10)))

def sectionProbabilityValue (rule obs lab A Y t s X measure value : bSet B) : B :=
  ⨆ event : bSet B, successSectionValue rule obs lab A Y t s X event ⊓
    (bSet.pair event value ∈ᴮ measure)

theorem sectionProbabilityFormula_realize (rule obs lab A Y t s X measure value : bSet B) :
    boolean_realize_bounded_formula (S := V (B))
      (DVec.cons rule (DVec.cons obs (DVec.cons lab (DVec.cons A (DVec.cons Y
        (DVec.cons t (DVec.cons s (DVec.cons X (DVec.cons measure (DVec.cons value DVec.nil))))))))))
      sectionProbabilityFormula DVec.nil = sectionProbabilityValue rule obs lab A Y t s X measure value := by
  simp only [sectionProbabilityFormula,sectionProbabilityValue,sectionFormula,look,
    PaperFormula.realize_instantiate,DVec.map,successSectionFormula_realize,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_ex,
    boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_term_pair',boolean_realize_bounded_term,DVec.nth,V_exists]

def sectionProbabilityApply {n : ℕ} (rule obs lab A Y t s X measure value : T n) : F n :=
  PaperFormula.instantiate sectionProbabilityFormula
    (DVec.cons rule (DVec.cons obs (DVec.cons lab (DVec.cons A (DVec.cons Y
      (DVec.cons t (DVec.cons s (DVec.cons X (DVec.cons measure (DVec.cons value DVec.nil))))))))))

/-- The successful test section is completed measurable outside one null
set of training records. The last two inputs are the training null family
and the completed test family. -/
def sectionAdmissibilityFormula : F 10 :=
  exIn (v 9) (allIn (v 8) (bd_imp (bd_not (mem' (v 0) (v 1)))
    (exIn (v 12) (sectionFormula (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 1) (v 10) (v 0)))))

def sectionAdmissibilityValue (rule obs lab A Y t S X nullTrain completedTest : bSet B) : B :=
  ⨆ excluded : bSet B, (excluded ∈ᴮ nullTrain) ⊓ (⨅ s : bSet B, (s ∈ᴮ S) ⟹
    (((s ∈ᴮ excluded)ᶜ) ⟹ (⨆ event : bSet B, (event ∈ᴮ completedTest) ⊓
      successSectionValue rule obs lab A Y t s X event)))

theorem sectionAdmissibilityFormula_realize (rule obs lab A Y t S X nullTrain completedTest : bSet B) :
    boolean_realize_bounded_formula (S := V (B))
      (DVec.cons rule (DVec.cons obs (DVec.cons lab (DVec.cons A (DVec.cons Y
        (DVec.cons t (DVec.cons S (DVec.cons X (DVec.cons nullTrain (DVec.cons completedTest DVec.nil))))))))))
      sectionAdmissibilityFormula DVec.nil = sectionAdmissibilityValue rule obs lab A Y t S X nullTrain completedTest := by
  simp only [sectionAdmissibilityFormula,sectionAdmissibilityValue,sectionFormula,allIn,exIn,
    PaperFormula.realize_instantiate,DVec.map,successSectionFormula_realize,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_not,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_formula,
    boolean_realize_bounded_term,DVec.nth,V_forall,V_exists]

/-- The section-probability function is completed measurable. For every
rational its strict sublevel set on training records belongs to the
completed training family. -/
def probabilityAdmissibilityFormula : F 13 :=
  allIn (v 11) (exIn (v 10) (bd_all (iffF (mem' (v 0) (v 1))
    (bd_and (mem' (v 0) (v 9)) (exIn (v 15)
      (bd_and (sectionProbabilityApply (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 1) (v 11) (v 13) (v 0))
        (look (v 16) (v 0) (v 3))))))))

def probabilityAdmissibilityValue
    (rule obs lab A Y t S X trainComplete measure rational real strict : bSet B) : B :=
  ⨅ q : bSet B, (q ∈ᴮ rational) ⟹ ⨆ sublevel : bSet B, (sublevel ∈ᴮ trainComplete) ⊓
    ⨅ s : bSet B, iffV (s ∈ᴮ sublevel) ((s ∈ᴮ S) ⊓ ⨆ p : bSet B, (p ∈ᴮ real) ⊓
      (sectionProbabilityValue rule obs lab A Y t s X measure p ⊓ (bSet.pair p q ∈ᴮ strict)))

theorem probabilityAdmissibilityFormula_realize
    (rule obs lab A Y t S X trainComplete measure rational real strict : bSet B) :
    boolean_realize_bounded_formula (S := V (B))
      (DVec.cons rule (DVec.cons obs (DVec.cons lab (DVec.cons A (DVec.cons Y
        (DVec.cons t (DVec.cons S (DVec.cons X (DVec.cons trainComplete (DVec.cons measure
          (DVec.cons rational (DVec.cons real (DVec.cons strict DVec.nil)))))))))))))
      probabilityAdmissibilityFormula DVec.nil =
      probabilityAdmissibilityValue rule obs lab A Y t S X trainComplete measure rational real strict := by
  simp only [probabilityAdmissibilityFormula,probabilityAdmissibilityValue,sectionProbabilityApply,allIn,exIn,iffF,iffV,
    look,PaperFormula.realize_instantiate,DVec.map,sectionProbabilityFormula_realize,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_formula,boolean_realize_bounded_term_pair',boolean_realize_bounded_term,DVec.nth,V_forall,V_exists]

/-- Free variables are the rule, both data graphs, both output carriers,
the target carrier, the training and test carriers, training null sets,
completed test sets, completed training sets, the test measure graph,
rational and real carriers and the strict real-to-rational order graph. -/
def admissibleRuleFormula : F 15 :=
  bd_and (PaperFormula.instantiate ruleGraphFormula
    (DVec.cons (v 0) (DVec.cons (v 6) (DVec.cons (v 7) (DVec.cons (v 3) (DVec.cons (v 4) DVec.nil))))))
    (allIn (v 6) (bd_and
      (PaperFormula.instantiate sectionAdmissibilityFormula
        (DVec.cons (v 1) (DVec.cons (v 2) (DVec.cons (v 3) (DVec.cons (v 4) (DVec.cons (v 5)
          (DVec.cons (v 0) (DVec.cons (v 7) (DVec.cons (v 8) (DVec.cons (v 9) (DVec.cons (v 10) DVec.nil)))))))))))
      (PaperFormula.instantiate probabilityAdmissibilityFormula
        (DVec.cons (v 1) (DVec.cons (v 2) (DVec.cons (v 3) (DVec.cons (v 4) (DVec.cons (v 5)
          (DVec.cons (v 0) (DVec.cons (v 7) (DVec.cons (v 8) (DVec.cons (v 11) (DVec.cons (v 12)
            (DVec.cons (v 13) (DVec.cons (v 14) (DVec.cons (v 15) DVec.nil))))))))))))))))

def admissibleRuleValue
    (rule obs lab A Y targets S X trainNull testComplete trainComplete measure rational real strict : bSet B) : B :=
  ruleGraphValue rule S X A Y ⊓ ⨅ t : bSet B, (t ∈ᴮ targets) ⟹
    sectionAdmissibilityValue rule obs lab A Y t S X trainNull testComplete ⊓
      probabilityAdmissibilityValue rule obs lab A Y t S X trainComplete measure rational real strict

theorem admissibleRuleFormula_realize
    (rule obs lab A Y targets S X trainNull testComplete trainComplete measure rational real strict : bSet B) :
    boolean_realize_bounded_formula (S := V (B))
      (DVec.cons rule (DVec.cons obs (DVec.cons lab (DVec.cons A (DVec.cons Y
        (DVec.cons targets (DVec.cons S (DVec.cons X (DVec.cons trainNull (DVec.cons testComplete
          (DVec.cons trainComplete (DVec.cons measure (DVec.cons rational (DVec.cons real
            (DVec.cons strict DVec.nil)))))))))))))))
      admissibleRuleFormula DVec.nil =
      admissibleRuleValue rule obs lab A Y targets S X trainNull testComplete trainComplete measure rational real strict := by
  simp only [admissibleRuleFormula,admissibleRuleValue,allIn,
    PaperFormula.realize_instantiate,DVec.map,ruleGraphFormula_realize,
    sectionAdmissibilityFormula_realize,probabilityAdmissibilityFormula_realize,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_formula,boolean_realize_bounded_term,DVec.nth,V_forall]

end A4SectionRisk

