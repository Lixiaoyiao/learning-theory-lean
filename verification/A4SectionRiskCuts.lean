import A4ProbabilityGridFormulas

/-! First-order per-rule and per-target probability risk cuts. -/

open Fol Lattice bSet
open LeanPapers.DirectSums.Risk.FinitePrior
open MeasureTheory
open scoped Flypitch bSet Classical

noncomputable section

namespace A4SectionRisk

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev T (n : ℕ) := bounded_term L_ZFC n
private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : T n := bd_var i
private def look {n : ℕ} (g k a : T n) : F n := mem' (pair' k a) g
private def allIn {n : ℕ} (a : T (n+1)) (f : F (n+1)) : F n := bd_all (bd_imp (mem' (v 0) a) f)
private def exIn {n : ℕ} (a : T (n+1)) (f : F (n+1)) : F n := bd_ex (bd_and (mem' (v 0) a) f)

/-- The strict arithmetic comparator maps the pair of the mesh and its
computed sum to bounds `q` satisfying `sum+1/m < 1-q`. -/
def gridBelowFormula : F 20 :=
  exIn (v 10) (bd_and
    (PaperFormula.instantiate probabilityGridFormula
      (DVec.cons (v 1) (DVec.cons (v 2) (DVec.cons (v 3) (DVec.cons (v 4)
        (DVec.cons (v 5) (DVec.cons (v 6) (DVec.cons (v 7) (DVec.cons (v 8)
        (DVec.cons (v 9) (DVec.cons (v 10) (DVec.cons (v 11) (DVec.cons (v 12)
        (DVec.cons (v 13) (DVec.cons (v 14) (DVec.cons (v 15) (DVec.cons (v 16)
        (DVec.cons (v 17) (DVec.cons (v 18) (DVec.cons (v 0) DVec.nil))))))))))))))))))))
    (look (v 19) (pair' (v 12) (v 0)) (v 20)))

def gridBelowValue (rule obs lab A Y t S X D real floor m μ order succ addWeight zN zR strict q : bSet B) :
    B :=
  ⨆ total : bSet B, (total ∈ᴮ real) ⊓
    (probabilityGridValue rule obs lab A Y t S X D real floor m μ order succ addWeight zN zR total ⊓
      (bSet.pair (bSet.pair m total) q ∈ᴮ strict))

theorem gridBelowFormula_realize (rule obs lab A Y t S X D real floor m μ order succ addWeight zN zR strict q : bSet B) :
    boolean_realize_bounded_formula (S := V (B))
      (DVec.cons rule (DVec.cons obs (DVec.cons lab (DVec.cons A
        (DVec.cons Y (DVec.cons t (DVec.cons S (DVec.cons X
        (DVec.cons D (DVec.cons real (DVec.cons floor (DVec.cons m
        (DVec.cons μ (DVec.cons order (DVec.cons succ (DVec.cons addWeight
        (DVec.cons zN (DVec.cons zR (DVec.cons strict (DVec.cons q DVec.nil))))))))))))))))))))
      gridBelowFormula DVec.nil = gridBelowValue rule obs lab A Y t S X D real floor m μ order succ addWeight zN zR strict q := by
  simp only [gridBelowFormula,gridBelowValue,exIn,look,
    PaperFormula.realize_instantiate,DVec.map,probabilityGridFormula_realize,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_term_pair',boolean_realize_bounded_term,DVec.nth,V_exists]

/-- Parameters for both cuts. The graph ports are elementary measure
evaluation, the floor, natural and rational order, successor, an individual
summation step, and the scalar mesh-margin comparison. -/
structure ModelRiskCutNames (B : Type) [NontrivialCompleteBooleanAlgebra B] where
  obsGraph : bSet B
  labelGraph : bSet B
  obsCarrier : bSet B
  labelCarrier : bSet B
  targets : bSet B
  training : bSet B
  testing : bSet B
  trainNull : bSet B
  testComplete : bSet B
  trainComplete : bSet B
  testMeasure : bSet B
  rationals : bSet B
  reals : bSet B
  realRatLess : bSet B
  trainMeasure : bSet B
  floor : bSet B
  natOrder : bSet B
  succ : bSet B
  addWeight : bSet B
  natZero : bSet B
  realZero : bSet B
  ratLess : bSet B
  gridLess : bSet B

def ModelRiskCutNames.arguments (d : ModelRiskCutNames B) (threshold : bSet B) : DVec (bSet B) 24 :=
  (DVec.cons d.obsGraph (DVec.cons d.labelGraph (DVec.cons d.obsCarrier (DVec.cons d.labelCarrier
    (DVec.cons d.targets (DVec.cons d.training (DVec.cons d.testing (DVec.cons d.trainNull
    (DVec.cons d.testComplete (DVec.cons d.trainComplete (DVec.cons d.testMeasure (DVec.cons d.rationals
    (DVec.cons d.reals (DVec.cons d.realRatLess (DVec.cons d.trainMeasure (DVec.cons d.floor
    (DVec.cons d.natOrder (DVec.cons d.succ (DVec.cons d.addWeight (DVec.cons d.natZero
    (DVec.cons d.realZero (DVec.cons d.ratLess (DVec.cons d.gridLess (DVec.cons threshold DVec.nil))))))))))))))))))))))))

def ModelRiskCutNames.admissible (d : ModelRiskCutNames B) (rule : bSet B) : B :=
  admissibleRuleValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier d.targets
    d.training d.testing d.trainNull d.testComplete d.trainComplete d.testMeasure d.rationals d.reals d.realRatLess

def ModelRiskCutNames.below (d : ModelRiskCutNames B) (rule target mesh q : bSet B) : B :=
  gridBelowValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier target d.training d.testing
    d.testMeasure d.reals d.floor mesh d.trainMeasure d.natOrder d.succ d.addWeight d.natZero d.realZero d.gridLess q

/-- Uniform upper cut: one admissible rule, and no target or positive
mesh violating its strict rational risk witness. -/
def riskUpperFormula : F 24 :=
  exIn (v 12) (bd_and (look (v 22) (v 0) (v 24))
    (bd_ex (bd_and (PaperFormula.instantiate admissibleRuleFormula
      (DVec.cons (v 0) (DVec.cons (v 2) (DVec.cons (v 3) (DVec.cons (v 4)
        (DVec.cons (v 5) (DVec.cons (v 6) (DVec.cons (v 7) (DVec.cons (v 8)
        (DVec.cons (v 9) (DVec.cons (v 10) (DVec.cons (v 11) (DVec.cons (v 12)
        (DVec.cons (v 13) (DVec.cons (v 14) (DVec.cons (v 15) DVec.nil))))))))))))))))
      (allIn (v 7) (allIn ω' (bd_imp (bd_not (bd_equal (v 0) (v 23)))
        (bd_not (PaperFormula.instantiate gridBelowFormula
          (DVec.cons (v 2) (DVec.cons (v 4) (DVec.cons (v 5) (DVec.cons (v 6)
            (DVec.cons (v 7) (DVec.cons (v 1) (DVec.cons (v 9) (DVec.cons (v 10)
            (DVec.cons (v 14) (DVec.cons (v 16) (DVec.cons (v 19) (DVec.cons (v 0)
            (DVec.cons (v 18) (DVec.cons (v 20) (DVec.cons (v 21) (DVec.cons (v 22)
            (DVec.cons (v 23) (DVec.cons (v 24) (DVec.cons (v 26) (DVec.cons (v 3) DVec.nil))))))))))))))))))))))))))))

/-- Uniform lower cut: every admissible rule has a target and a positive
mesh witnessing excess risk. -/
def riskLowerFormula : F 24 :=
  exIn (v 12) (bd_and (look (v 22) (v 24) (v 0))
    (bd_all (bd_imp (PaperFormula.instantiate admissibleRuleFormula
      (DVec.cons (v 0) (DVec.cons (v 2) (DVec.cons (v 3) (DVec.cons (v 4)
        (DVec.cons (v 5) (DVec.cons (v 6) (DVec.cons (v 7) (DVec.cons (v 8)
        (DVec.cons (v 9) (DVec.cons (v 10) (DVec.cons (v 11) (DVec.cons (v 12)
        (DVec.cons (v 13) (DVec.cons (v 14) (DVec.cons (v 15) DVec.nil))))))))))))))))
      (exIn (v 7) (exIn ω' (bd_and (bd_not (bd_equal (v 0) (v 23)))
        (PaperFormula.instantiate gridBelowFormula
          (DVec.cons (v 2) (DVec.cons (v 4) (DVec.cons (v 5) (DVec.cons (v 6)
            (DVec.cons (v 7) (DVec.cons (v 1) (DVec.cons (v 9) (DVec.cons (v 10)
            (DVec.cons (v 14) (DVec.cons (v 16) (DVec.cons (v 19) (DVec.cons (v 0)
            (DVec.cons (v 18) (DVec.cons (v 20) (DVec.cons (v 21) (DVec.cons (v 22)
            (DVec.cons (v 23) (DVec.cons (v 24) (DVec.cons (v 26) (DVec.cons (v 3) DVec.nil)))))))))))))))))))))))))))

def riskUpperValue (d : ModelRiskCutNames B) (threshold : bSet B) : B :=
  ⨆ q : bSet B, (q ∈ᴮ d.rationals) ⊓ ((bSet.pair q threshold ∈ᴮ d.ratLess) ⊓
    ⨆ rule : bSet B, d.admissible rule ⊓ (⨅ target : bSet B, (target ∈ᴮ d.targets) ⟹
      (⨅ mesh : bSet B, (mesh ∈ᴮ bSet.omega) ⟹ (((mesh =ᴮ d.natZero)ᶜ) ⟹ (d.below rule target mesh q)ᶜ))))

def riskLowerValue (d : ModelRiskCutNames B) (threshold : bSet B) : B :=
  ⨆ q : bSet B, (q ∈ᴮ d.rationals) ⊓ ((bSet.pair threshold q ∈ᴮ d.ratLess) ⊓
    (⨅ rule : bSet B, d.admissible rule ⟹ (⨆ target : bSet B, (target ∈ᴮ d.targets) ⊓
      (⨆ mesh : bSet B, (mesh ∈ᴮ bSet.omega) ⊓ (((mesh =ᴮ d.natZero)ᶜ) ⊓ d.below rule target mesh q)))))

theorem riskUpperFormula_realize (d : ModelRiskCutNames B) (threshold : bSet B) :
    boolean_realize_bounded_formula (S := V (B)) (d.arguments threshold)
      riskUpperFormula DVec.nil = riskUpperValue d threshold := by
  simp only [riskUpperFormula,riskUpperValue,ModelRiskCutNames.arguments,ModelRiskCutNames.admissible,ModelRiskCutNames.below,
    exIn,allIn,look,PaperFormula.realize_instantiate,DVec.map,admissibleRuleFormula_realize,gridBelowFormula_realize,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_not,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_formula,boolean_realize_bounded_term_pair',
    boolean_realize_bounded_term_omega',boolean_realize_bounded_term,DVec.nth,V_exists,V_forall]
  rfl

theorem riskLowerFormula_realize (d : ModelRiskCutNames B) (threshold : bSet B) :
    boolean_realize_bounded_formula (S := V (B)) (d.arguments threshold)
      riskLowerFormula DVec.nil = riskLowerValue d threshold := by
  simp only [riskLowerFormula,riskLowerValue,ModelRiskCutNames.arguments,ModelRiskCutNames.admissible,ModelRiskCutNames.below,
    exIn,look,PaperFormula.realize_instantiate,DVec.map,admissibleRuleFormula_realize,gridBelowFormula_realize,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_not,
    boolean_realize_bounded_formula_mem',boolean_realize_bounded_formula,boolean_realize_bounded_term_pair',
    boolean_realize_bounded_term_omega',boolean_realize_bounded_term,DVec.nth,V_exists,V_forall]
  rfl

/-- The specialization used by the random-real model. -/
abbrev RiskCutNames (J : Type) := ModelRiskCutNames (Algebra J)

abbrev RiskCutNames.arguments {J : Type} (d : RiskCutNames J) (threshold : Name J) : DVec (Name J) 24 :=
  ModelRiskCutNames.arguments d threshold

abbrev RiskCutNames.admissible {J : Type} (d : RiskCutNames J) (rule : Name J) : Algebra J :=
  ModelRiskCutNames.admissible d rule

abbrev RiskCutNames.below {J : Type} (d : RiskCutNames J) (rule target mesh q : Name J) : Algebra J :=
  ModelRiskCutNames.below d rule target mesh q

section NativeRisk

variable {S X I A Y : Type*} [MeasurableSpace S] [MeasurableSpace X]

def nativeGridTraceBelow (μ : Measure S) (D : Measure X)
    (obs : S × X → I → A) (label : S × X → I → Y) (rule : S × X → A → Y)
    (t : I) (m : ℕ) (q : ℚ) : Prop :=
  ∃ a : ℝ, (∃ trace : ℕ → ℝ, trace 0 = 0 ∧ trace (m+1) = a ∧
    ∀ j ≤ m, trace (j+1) = trace j + ((j:ℝ)/(m:ℝ)) *
      μ.real {s | ⌊(m:ℝ)*D.real (decisionSuccessSection obs label rule t s)⌋₊ = j}) ∧
    a + 1/(m:ℝ) < 1-(q:ℝ)

theorem nativeGridTraceBelow_iff (μ : Measure S) (D : Measure X)
    (obs : S × X → I → A) (label : S × X → I → Y) (rule : S × X → A → Y)
    (t : I) (m : ℕ) (q : ℚ) :
    nativeGridTraceBelow μ D obs label rule t m q ↔
      probabilityGridSum μ (fun s => D.real (decisionSuccessSection obs label rule t s)) m + 1/(m:ℝ) < 1-(q:ℝ) := by
  let f s := D.real (decisionSuccessSection obs label rule t s)
  constructor
  · rintro ⟨a,ha,h⟩
    rw [← (finiteGridTrace_iff μ f m a).mp ha]
    exact h
  · intro h
    exact ⟨_,(finiteGridTrace_iff μ f m _).mpr rfl,h⟩

def completedRiskGraphAdmissible (μ : Measure S) (D : Measure X)
    (obs : S × X → I → A) (label : S × X → I → Y) (rule : S × X → A → Y) : Prop :=
  ∀ t, (∃ excluded : Set S, μ excluded = 0 ∧
    ∀ s ∉ excluded, NullMeasurableSet (decisionSuccessSection obs label rule t s) D) ∧
    ∀ a : ℚ, NullMeasurableSet {s | D.real (decisionSuccessSection obs label rule t s) < (a:ℝ)} μ

variable [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- The completed-set admissibility and trace predicates have the exact
native semantics of the two cuts of deterministic test-first risk. -/
theorem nativeRiskCuts_iff_gridTraces (μ : Measure S) (D : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure D] (obs : S × X → I → A) (label : S × X → I → Y) (u l : ℚ) :
    (IteratedRiskUpperCut μ D obs label u ↔
      ∃ q : ℚ, q < u ∧ ∃ rule : S × X → A → Y,
        completedRiskGraphAdmissible μ D obs label rule ∧
        ∀ (t : I) (m : ℕ), 0 < m → ¬ nativeGridTraceBelow μ D obs label rule t m q) ∧
    (IteratedRiskLowerCut μ D obs label l ↔
      ∃ q : ℚ, l < q ∧ ∀ rule : S × X → A → Y,
        completedRiskGraphAdmissible μ D obs label rule →
        ∃ (t : I) (m : ℕ), 0 < m ∧ nativeGridTraceBelow μ D obs label rule t m q) := by
  constructor
  · rw [iteratedRiskUpperCut_iff_sectionGrid]
    simp only [completedRiskGraphAdmissible,sectionDecisionAdmissible_iff_nullAndSublevels,
      nativeGridTraceBelow_iff,not_lt]
  · rw [iteratedRiskLowerCut_iff_sectionGrid]
    simp only [completedRiskGraphAdmissible,sectionDecisionAdmissible_iff_nullAndSublevels,
      nativeGridTraceBelow_iff]

end NativeRisk

end A4SectionRisk

