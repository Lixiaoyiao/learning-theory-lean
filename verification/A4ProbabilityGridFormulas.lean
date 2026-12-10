import A4SectionRiskFormulas
import LeanPapers.DirectSums.Risk.IteratedSectionFiniteSums

/-! A finite probability grid is assembled from its cells and partial sums.
Its inputs are section evaluations and elementary arithmetic graphs. -/

open Fol Lattice bSet
open LeanPapers.DirectSums.Risk.FinitePrior
open MeasureTheory Set Filter
open scoped Flypitch bSet Classical BigOperators

noncomputable section

namespace A4SectionRisk

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private abbrev T (n : ℕ) := bounded_term L_ZFC n
private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : T n := bd_var i
private def look {n : ℕ} (g k a : T n) : F n := mem' (pair' k a) g
private def allIn {n : ℕ} (a : T (n+1)) (f : F (n+1)) : F n := bd_all (bd_imp (mem' (v 0) a) f)
private def exIn {n : ℕ} (a : T (n+1)) (f : F (n+1)) : F n := bd_ex (bd_and (mem' (v 0) a) f)
private def iffF {n : ℕ} (p q : F n) : F n := bd_and (bd_imp p q) (bd_imp q p)
private def iffV (p q : B) : B := (p ⟹ q) ⊓ (q ⟹ p)

/-- The grid cell consists of training records whose success probability
has grid index `j` at mesh `m`. The floor graph uses key `(m,p)` and value `j`. -/
def gridCellFormula : F 14 :=
  bd_all (iffF (mem' (v 0) (v 14))
    (bd_and (mem' (v 0) (v 7)) (exIn (v 11)
      (bd_and (sectionProbabilityApply (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 1) (v 9) (v 10) (v 0))
        (look (v 12) (pair' (v 13) (v 0)) (v 14))))))

def gridCellValue (rule obs lab A Y t S X measure real floor m j cell : bSet B) : B :=
  ⨅ s : bSet B, iffV (s ∈ᴮ cell) ((s ∈ᴮ S) ⊓ ⨆ p : bSet B, (p ∈ᴮ real) ⊓
    (sectionProbabilityValue rule obs lab A Y t s X measure p ⊓
      (bSet.pair (bSet.pair m p) j ∈ᴮ floor)))

theorem gridCellFormula_realize (rule obs lab A Y t S X measure real floor m j cell : bSet B) :
    boolean_realize_bounded_formula (S := V (B))
      (DVec.cons rule (DVec.cons obs (DVec.cons lab (DVec.cons A (DVec.cons Y (DVec.cons t (DVec.cons S
        (DVec.cons X (DVec.cons measure (DVec.cons real (DVec.cons floor (DVec.cons m (DVec.cons j
          (DVec.cons cell DVec.nil))))))))))))))
      gridCellFormula DVec.nil = gridCellValue rule obs lab A Y t S X measure real floor m j cell := by
  simp only [gridCellFormula,gridCellValue,iffF,iffV,exIn,look,sectionProbabilityApply,
    PaperFormula.realize_instantiate,DVec.map,sectionProbabilityFormula_realize,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_formula,boolean_realize_bounded_term_pair',boolean_realize_bounded_term,DVec.nth,
    V_forall,V_exists]

private def gridCellApply {n : ℕ} (rule obs lab A Y t S X D real floor m j cell : T n) : F n :=
  PaperFormula.instantiate gridCellFormula
    (DVec.cons rule (DVec.cons obs (DVec.cons lab (DVec.cons A (DVec.cons Y (DVec.cons t (DVec.cons S
      (DVec.cons X (DVec.cons D (DVec.cons real (DVec.cons floor (DVec.cons m (DVec.cons j
        (DVec.cons cell DVec.nil))))))))))))))

/-- Lookup of a training probability after forming the actual grid cell. -/
def gridCellProbabilityFormula : F 15 :=
  bd_ex (bd_and
    (gridCellApply (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12) (v 13) (v 0))
    (look (v 14) (v 0) (v 15)))

def gridCellProbabilityValue (rule obs lab A Y t S X D real floor m j μ mass : bSet B) : B :=
  ⨆ cell : bSet B, gridCellValue rule obs lab A Y t S X D real floor m j cell ⊓ (bSet.pair cell mass ∈ᴮ μ)

theorem gridCellProbabilityFormula_realize (rule obs lab A Y t S X D real floor m j μ mass : bSet B) :
    boolean_realize_bounded_formula (S := V (B))
      (DVec.cons rule (DVec.cons obs (DVec.cons lab (DVec.cons A (DVec.cons Y (DVec.cons t (DVec.cons S
        (DVec.cons X (DVec.cons D (DVec.cons real (DVec.cons floor (DVec.cons m (DVec.cons j (DVec.cons μ
          (DVec.cons mass DVec.nil)))))))))))))))
      gridCellProbabilityFormula DVec.nil = gridCellProbabilityValue rule obs lab A Y t S X D real floor m j μ mass := by
  simp only [gridCellProbabilityFormula,gridCellProbabilityValue,look,gridCellApply,
    PaperFormula.realize_instantiate,DVec.map,gridCellFormula_realize,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_term_pair',boolean_realize_bounded_term,DVec.nth,V_exists]

private def gridCellProbabilityApply {n : ℕ} (rule obs lab A Y t S X D real floor m j μ mass : T n) : F n :=
  PaperFormula.instantiate gridCellProbabilityFormula
    (DVec.cons rule (DVec.cons obs (DVec.cons lab (DVec.cons A (DVec.cons Y (DVec.cons t (DVec.cons S
      (DVec.cons X (DVec.cons D (DVec.cons real (DVec.cons floor (DVec.cons m (DVec.cons j (DVec.cons μ
        (DVec.cons mass DVec.nil)))))))))))))))

/-- Every index up to and including the mesh has its own mass and partial
sum step. The local arithmetic graph maps `(m,(j,(p,u)))` to `u+(j/m)*p`. -/
def gridRecurrenceFormula : F 17 :=
  allIn ω' (bd_imp (look (v 14) (v 0) (v 12))
    (exIn ω' (exIn (v 12) (exIn (v 13) (exIn (v 14)
      (bd_and
        (bd_and (look (v 19) (v 4) (v 3))
          (bd_and (look (v 21) (v 4) (v 1)) (look (v 21) (v 3) (v 0))))
        (bd_and (gridCellProbabilityApply (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12) (v 13)
          (v 14) (v 15) (v 16) (v 4) (v 17) (v 2))
          (look (v 20) (pair' (v 16) (pair' (v 4) (pair' (v 2) (v 1)))) (v 0)))))))))

def gridRecurrenceValue (rule obs lab A Y t S X D real floor m μ order succ addWeight trace : bSet B) : B :=
  ⨅ j : bSet B, (j ∈ᴮ bSet.omega) ⟹ ((bSet.pair j m ∈ᴮ order) ⟹
    (⨆ k : bSet B, (k ∈ᴮ bSet.omega) ⊓ (⨆ p : bSet B, (p ∈ᴮ real) ⊓
      (⨆ u : bSet B, (u ∈ᴮ real) ⊓ (⨆ w : bSet B, (w ∈ᴮ real) ⊓
        (((bSet.pair j k ∈ᴮ succ) ⊓ ((bSet.pair j u ∈ᴮ trace) ⊓ (bSet.pair k w ∈ᴮ trace))) ⊓
          (gridCellProbabilityValue rule obs lab A Y t S X D real floor m j μ p ⊓
            (bSet.pair (bSet.pair m (bSet.pair j (bSet.pair p u))) w ∈ᴮ addWeight))))))))

theorem gridRecurrenceFormula_realize (rule obs lab A Y t S X D real floor m μ order succ addWeight trace : bSet B) :
    boolean_realize_bounded_formula (S := V (B))
      (DVec.cons rule (DVec.cons obs (DVec.cons lab (DVec.cons A (DVec.cons Y (DVec.cons t (DVec.cons S
        (DVec.cons X (DVec.cons D (DVec.cons real (DVec.cons floor (DVec.cons m (DVec.cons μ (DVec.cons order
          (DVec.cons succ (DVec.cons addWeight (DVec.cons trace DVec.nil)))))))))))))))))
      gridRecurrenceFormula DVec.nil = gridRecurrenceValue rule obs lab A Y t S X D real floor m μ order succ addWeight trace := by
  simp only [gridRecurrenceFormula,gridRecurrenceValue,allIn,exIn,look,gridCellProbabilityApply,
    PaperFormula.realize_instantiate,DVec.map,gridCellProbabilityFormula_realize,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_formula,boolean_realize_bounded_term_pair',boolean_realize_bounded_term_omega',
    boolean_realize_bounded_term,DVec.nth,V_exists,V_forall]

private def gridRecurrenceApply {n : ℕ} (rule obs lab A Y t S X D real floor m μ order succ addWeight trace : T n) : F n :=
  PaperFormula.instantiate gridRecurrenceFormula
    (DVec.cons rule (DVec.cons obs (DVec.cons lab (DVec.cons A (DVec.cons Y (DVec.cons t (DVec.cons S
      (DVec.cons X (DVec.cons D (DVec.cons real (DVec.cons floor (DVec.cons m (DVec.cons μ (DVec.cons order
        (DVec.cons succ (DVec.cons addWeight (DVec.cons trace DVec.nil)))))))))))))))))

/-- The probability grid is the last entry of a functional partial-sum
graph whose initial entry is real zero and whose steps are checked. -/
def probabilityGridFormula : F 19 :=
  bd_ex (exIn ω'
    (bd_and
      (bd_and (PaperFormula.instantiate is_func_f (DVec.cons (v 1) DVec.nil))
        (look (v 1) (v 18) (v 19)))
      (bd_and (bd_and (look (v 16) (v 13) (v 0)) (look (v 1) (v 0) (v 20)))
        (gridRecurrenceApply (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11)
          (v 12) (v 13) (v 14) (v 15) (v 16) (v 17) (v 1)))))

def probabilityGridValue (rule obs lab A Y t S X D real floor m μ order succ addWeight zN zR total : bSet B) :
    B :=
  ⨆ trace : bSet B, ⨆ endpoint : bSet B, (endpoint ∈ᴮ bSet.omega) ⊓
    ((is_func trace ⊓ (bSet.pair zN zR ∈ᴮ trace)) ⊓
      (((bSet.pair m endpoint ∈ᴮ succ) ⊓ (bSet.pair endpoint total ∈ᴮ trace)) ⊓
        gridRecurrenceValue rule obs lab A Y t S X D real floor m μ order succ addWeight trace))

theorem probabilityGridFormula_realize (rule obs lab A Y t S X D real floor m μ order succ addWeight zN zR total : bSet B) :
    boolean_realize_bounded_formula (S := V (B))
      (DVec.cons rule (DVec.cons obs (DVec.cons lab (DVec.cons A (DVec.cons Y (DVec.cons t (DVec.cons S
        (DVec.cons X (DVec.cons D (DVec.cons real (DVec.cons floor (DVec.cons m (DVec.cons μ (DVec.cons order
          (DVec.cons succ (DVec.cons addWeight (DVec.cons zN (DVec.cons zR (DVec.cons total DVec.nil)))))))))))))))))))
      probabilityGridFormula DVec.nil = probabilityGridValue rule obs lab A Y t S X D real floor m μ order succ addWeight zN zR total := by
  simp only [probabilityGridFormula,probabilityGridValue,exIn,look,gridRecurrenceApply,
    PaperFormula.realize_instantiate,DVec.map,gridRecurrenceFormula_realize,realize_is_func_f,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_term_pair',boolean_realize_bounded_term_omega',boolean_realize_bounded_term,DVec.nth,V_exists]

private def weightAt {S : Type*} [MeasurableSpace S] (μ : Measure S) (f : S → ℝ) (m j : ℕ) : ℝ :=
  ((j:ℝ)/(m:ℝ)) * μ.real {s | ⌊(m:ℝ)*f s⌋₊ = j}

/-- The recurrence read by the formula computes the exact finite sum on
the native measure space. -/
theorem finiteGridTrace_iff {S : Type*} [MeasurableSpace S] (μ : Measure S) (f : S → ℝ) (m : ℕ) (a : ℝ) :
    (∃ trace : ℕ → ℝ, trace 0 = 0 ∧ trace (m+1) = a ∧
      ∀ j ≤ m, trace (j+1) = trace j + weightAt μ f m j) ↔ a = probabilityGridSum μ f m := by
  constructor
  · rintro ⟨trace,h0,hLast,hStep⟩
    have h (n : ℕ) (hn : n ≤ m+1) : trace n = ∑ j ∈ Finset.range n, weightAt μ f m j := by
      induction n with
      | zero => simpa only [Finset.range_zero,Finset.sum_empty] using h0
      | succ n ih =>
        rw [hStep n (by omega),ih (by omega),Finset.sum_range_succ]
    exact hLast.symm.trans (h (m+1) le_rfl)
  · intro ha
    refine ⟨fun n => ∑ j ∈ Finset.range n, weightAt μ f m j,by simp,ha.symm,?_⟩
    intro j hj
    exact Finset.sum_range_succ (weightAt μ f m) j

theorem aeMeasurable_iff_rationalSublevels {S : Type*} [MeasurableSpace S]
    (μ : Measure S) (f : S → ℝ) :
    AEMeasurable f μ ↔ ∀ q : ℚ, NullMeasurableSet {s | f s < (q:ℝ)} μ := by
  constructor
  · intro hf q
    exact hf.nullMeasurable measurableSet_Iio
  · intro h
    apply NullMeasurable.aemeasurable
    change @Measurable (NullMeasurableSpace S μ) ℝ _ _ f
    rw [BorelSpace.measurable_eq (α := ℝ),Real.borel_eq_generateFrom_Iio_rat]
    apply measurable_generateFrom
    intro t ht
    obtain ⟨q,hq⟩ := Set.mem_iUnion.mp ht
    rw [Set.mem_singleton_iff] at hq
    subst t
    exact h q

/-- Both admissibility clauses are expressible through completed set
membership, test evaluation, and a zero-probability exception. -/
theorem sectionDecisionAdmissible_iff_nullAndSublevels {S I X A Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
    (μ : Measure S) (D : Measure X) (obs : S × X → I → A) (label : S × X → I → Y) (d : S × X → A → Y) :
    SectionDecisionAdmissible μ D obs label d ↔ ∀ t, (∃ excluded : Set S, μ excluded = 0 ∧
      ∀ s ∉ excluded, NullMeasurableSet (decisionSuccessSection obs label d t s) D) ∧
      ∀ q : ℚ, NullMeasurableSet {s | D.real (decisionSuccessSection obs label d t s) < (q:ℝ)} μ := by
  unfold SectionDecisionAdmissible
  simp_rw [aeMeasurable_iff_rationalSublevels]
  apply forall_congr'
  intro t
  apply and_congr_left
  intro _
  constructor
  · intro h
    rw [ae_iff] at h
    exact ⟨_,h,fun _ hs => not_not.mp hs⟩
  · rintro ⟨N,hN,h⟩
    exact ae_iff.mpr (measure_mono_null (fun s hs => by_contra fun hns => hs (h s hns)) hN)

end A4SectionRisk

