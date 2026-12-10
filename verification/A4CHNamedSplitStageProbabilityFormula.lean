import A4CHNamedIidStageGraphFormula
import A4CHNamedProbabilityCompletionFormula
import A4CHNamedStageRiskLawsFromSeries

/-! Literal probability fields of a split repeated stage, using the two
actual iid Borel laws and their actual completions. -/

open A4Borel A4BooleanReal A4SectionRisk Lattice Fol
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]
private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev T (n : ℕ) := bounded_term L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : T n := bd_var i

def NamedCompletedReferenceLaw.restrictCondition {G D : B} {X σ graph N : bSet B}
    {μ : NamedProbabilityCutReading G X σ graph N} (C : NamedCompletedReferenceLaw μ) (hDG : D ≤ G) :
    NamedCompletedReferenceLaw (μ.on hDG) :=
  ⟨C.graph,C.reading.on hDG,namedProbabilityCutGraph_restrict_condition C.is_probability hDG,
    hDG.trans C.null_ideal,fun U => (inf_le_inf_right _ hDG).trans (C.preserves_borel_mass U)⟩

theorem namedProbabilityCompletionFormula_iff_reference_on {G D : B} {X σ g n : bSet B}
    (μ : NamedProbabilityCutReading G X σ g n) (hf : G ≤ bSet.is_func g)
    (C : NamedCompletedReferenceLaw μ) (hDG : D ≤ G) (R h N : bSet B) :
    (D ≤ boolean_realize_bounded_formula (S := V B) (namedProbabilityCompletionArguments R h N X σ g)
      namedProbabilityCompletionFormula .nil) ↔
    D ≤ (R =ᴮ namedCompletedFamily X σ (namedBorelOuterNull X σ μ.mass)) ⊓
      ((h =ᴮ C.graph) ⊓ (N =ᴮ namedBorelOuterNull X σ μ.mass)) :=
  namedProbabilityCompletionFormula_iff_reference (μ.on hDG) (hDG.trans hf) (C.restrictCondition hDG) R h N

/-- Completion at the designated row of a Borel iid series.
Arguments are the completed sigma algebra, measure and null family,
stage index, base carrier, base sigma algebra and base measure graph,
followed by the real, zero, unit, addition and multiplication names. -/
def namedCompletedIidStageFormula : F 12 :=
  bd_ex (bd_ex (bd_ex (bd_and
    (PaperFormula.instantiate namedIidStageGraphFormula
      (.cons (v 2) (.cons (v 1) (.cons (v 0) (.cons (v 6) (.cons (v 7) (.cons (v 8)
        (.cons (v 9) (.cons (v 10) (.cons (v 11) (.cons (v 12) (.cons (v 13) (.cons (v 14) .nil)))))))))))))
    (PaperFormula.instantiate namedProbabilityCompletionFormula
      (.cons (v 3) (.cons (v 4) (.cons (v 5) (.cons (v 2) (.cons (v 1) (.cons (v 0)
        (.cons (v 10) (.cons (v 11) (.cons (v 12) (.cons (v 13) .nil))))))))))))))

def namedCompletedIidStageArguments (R h N r X σ g : bSet B) : DVec (bSet B) 12 :=
  .cons R (.cons h (.cons N (.cons r (.cons X (.cons σ (.cons g (.cons (roundedCutCarrier B)
    (.cons (checkedCut 0) (.cons (checkedCut 1)
      (.cons (namedProbabilityCutAdditionGraph B) (.cons (namedProbabilityCutProductGraph B) .nil)))))))))))

def namedCompletedIidStageValue (R h N r X σ g : bSet B) : B :=
  ⨆ Z : bSet B, ⨆ τ : bSet B, ⨆ j : bSet B,
    boolean_realize_bounded_formula (S := V B) (namedIidStageGraphArguments Z τ j r X σ g)
      namedIidStageGraphFormula .nil ⊓
    boolean_realize_bounded_formula (S := V B) (namedProbabilityCompletionArguments R h N Z τ j)
      namedProbabilityCompletionFormula .nil

theorem namedCompletedIidStageFormula_realize (R h N r X σ g : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (namedCompletedIidStageArguments R h N r X σ g) namedCompletedIidStageFormula .nil =
        namedCompletedIidStageValue R h N r X σ g := by
  simp only [namedCompletedIidStageFormula,namedCompletedIidStageArguments,namedCompletedIidStageValue,
    namedIidStageGraphArguments,namedProbabilityCompletionArguments,PaperFormula.realize_instantiate,DVec.map,
    boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_and,boolean_realize_bounded_term,DVec.nth,V_exists]
  rfl

set_option maxHeartbeats 2100000 in
theorem namedCompletedIidStageFormula_iff_reference_checked {G D : B} {X σ g N : bSet B}
    {μ : NamedProbabilityCutReading G X σ g N} (P : NamedIidProductSeries μ)
    (hμ : G ≤ bSet.is_func g) (hDG : D ≤ G) (n : ℕ) (R h K : bSet B) :
    (D ≤ boolean_realize_bounded_formula (S := V B)
      (namedCompletedIidStageArguments R h K (bSet.of_nat n) X σ g) namedCompletedIidStageFormula .nil) ↔
    let Z := namedIidCarrier n X
    let τ := namedIidCylinderSigma n Z σ
    let N₀ := namedBorelOuterNull Z τ (P.reading n).mass
    D ≤ (R =ᴮ namedCompletedFamily Z τ N₀) ⊓ ((h =ᴮ (P.reading n).completion.graph) ⊓ (K =ᴮ N₀)) := by
  rw [namedCompletedIidStageFormula_realize]
  let Z := namedIidCarrier n X
  let τ := namedIidCylinderSigma n Z σ
  let ν := P.reading n
  let C := ν.completion
  let N₀ := namedBorelOuterNull Z τ ν.mass
  have hf := (P.probability n).function.trans (inf_le_left.trans inf_le_left)
  constructor
  · intro hd
    change D ≤ (R =ᴮ namedCompletedFamily Z τ N₀) ⊓ ((h =ᴮ C.graph) ⊓ (K =ᴮ N₀))
    refine (le_inf le_rfl hd).trans ?_
    simp only [namedCompletedIidStageValue,inf_iSup_eq']
    apply iSup_le
    intro W
    apply iSup_le
    intro ρ
    apply iSup_le
    intro j
    let A := namedIidStageGraphArguments W ρ j (bSet.of_nat n) X σ g
    let a := namedProbabilityCompletionArguments R h K W ρ j
    let b := namedProbabilityCompletionArguments R h K Z τ (P.graph n)
    let E := D ⊓ (boolean_realize_bounded_formula (S := V B) A namedIidStageGraphFormula .nil ⊓
      boolean_realize_bounded_formula (S := V B) a namedProbabilityCompletionFormula .nil)
    have hE : E ≤ G := inf_le_left.trans hDG
    have he := (namedIidStageGraphFormula_iff_reference_checked P hμ hE n W ρ j).mp
      (inf_le_right.trans inf_le_left)
    have hArgs : E ≤ ⨅ i : Fin 10, (V B).eq (a.nth' i) (b.nth' i) := by
      apply le_iInf
      intro i
      fin_cases i <;> first
        | exact he.trans inf_le_left
        | exact he.trans (inf_le_right.trans inf_le_left)
        | exact he.trans (inf_le_right.trans inf_le_right)
        | exact bSet.bv_refl
    have hb := (le_inf hArgs (inf_le_right.trans inf_le_right : E ≤ boolean_realize_bounded_formula
      (S := V B) a namedProbabilityCompletionFormula .nil)).trans
      (boolean_realize_bounded_formula_congr (inferInstance : Nonempty (V B)) a b namedProbabilityCompletionFormula .nil)
    exact (namedProbabilityCompletionFormula_iff_reference_on ν hf C hE R h K).mp hb
  · intro hr
    apply le_iSup_of_le Z
    apply le_iSup_of_le τ
    apply le_iSup_of_le (P.graph n)
    exact le_inf ((namedIidStageGraphFormula_iff_reference_checked P hμ hDG n Z τ (P.graph n)).mpr
      (le_inf bSet.bv_refl (le_inf bSet.bv_refl bSet.bv_refl)))
      ((namedProbabilityCompletionFormula_iff_reference_on ν hf C hDG R h K).mpr hr)

/-- The five split-stage probability fields and the repeat count are
followed by the two base carriers, the two base sigma algebras, the
two base measures, and the real, zero, unit, addition and multiplication names. -/
def namedSplitStageProbabilityFormula : F 17 :=
  bd_and (PaperFormula.instantiate namedCompletedIidStageFormula
    (.cons (v 2) (.cons (v 4) (.cons (v 0) (.cons (v 5) (.cons (v 6) (.cons (v 8)
      (.cons (v 10) (.cons (v 12) (.cons (v 13) (.cons (v 14) (.cons (v 15) (.cons (v 16) .nil)))))))))))))
    (bd_ex (PaperFormula.instantiate namedCompletedIidStageFormula
      (.cons (v 2) (.cons (v 4) (.cons (v 0) (.cons (v 6) (.cons (v 8) (.cons (v 10)
        (.cons (v 12) (.cons (v 13) (.cons (v 14) (.cons (v 15) (.cons (v 16) (.cons (v 17) .nil))))))))))))))

def namedSplitStageProbabilityArguments (d : ModelRiskCutNames B) (r S X σ τ tg xg : bSet B) : DVec (bSet B) 17 :=
  .cons d.trainNull (.cons d.testComplete (.cons d.trainComplete (.cons d.testMeasure (.cons d.trainMeasure
    (.cons r (.cons S (.cons X (.cons σ (.cons τ (.cons tg (.cons xg (.cons (roundedCutCarrier B)
      (.cons (checkedCut 0) (.cons (checkedCut 1)
        (.cons (namedProbabilityCutAdditionGraph B) (.cons (namedProbabilityCutProductGraph B) .nil))))))))))))))))

private theorem namedSplitStageProbabilityFormula_realize (d : ModelRiskCutNames B) (r S X σ τ tg xg : bSet B) :
    boolean_realize_bounded_formula (S := V B)
      (namedSplitStageProbabilityArguments d r S X σ τ tg xg) namedSplitStageProbabilityFormula .nil =
    boolean_realize_bounded_formula (S := V B)
      (namedCompletedIidStageArguments d.trainComplete d.trainMeasure d.trainNull r S σ tg)
      namedCompletedIidStageFormula .nil ⊓
    (⨆ N : bSet B, boolean_realize_bounded_formula (S := V B)
      (namedCompletedIidStageArguments d.testComplete d.testMeasure N r X τ xg)
      namedCompletedIidStageFormula .nil) := by
  simp only [namedSplitStageProbabilityFormula,namedSplitStageProbabilityArguments,namedCompletedIidStageArguments,
    PaperFormula.realize_instantiate,DVec.map,boolean_realize_bounded_formula_ex,
    boolean_realize_bounded_formula_and,boolean_realize_bounded_term,DVec.nth,V_exists]
  rfl

set_option maxHeartbeats 1600000 in
theorem namedSplitStageProbabilityFormula_iff_reference_checked {G D : B}
    {S X σ τ tg tn xg xn : bSet B}
    (train : NamedProbabilityCutReading G S σ tg tn) (test : NamedProbabilityCutReading G X τ xg xn)
    (T : NamedIidProductSeries train) (U : NamedIidProductSeries test)
    (hT : G ≤ bSet.is_func tg) (hU : G ≤ bSet.is_func xg) (hDG : D ≤ G) (r : ℕ)
    (d names : ModelRiskCutNames B) :
    let L := namedSplitIidRiskLaws_of_series train test T U r names
    (D ≤ boolean_realize_bounded_formula (S := V B)
      (namedSplitStageProbabilityArguments d (bSet.of_nat r) S X σ τ tg xg) namedSplitStageProbabilityFormula .nil) ↔
    D ≤ (d.trainNull =ᴮ L.d.trainNull) ⊓ ((d.testComplete =ᴮ L.d.testComplete) ⊓
      ((d.trainComplete =ᴮ L.d.trainComplete) ⊓ ((d.testMeasure =ᴮ L.d.testMeasure) ⊓
        (d.trainMeasure =ᴮ L.d.trainMeasure)))) := by
  dsimp only
  rw [namedSplitStageProbabilityFormula_realize]
  let L := namedSplitIidRiskLaws_of_series train test T U r names
  constructor
  · intro h
    have htrain := (namedCompletedIidStageFormula_iff_reference_checked T hT hDG r
      d.trainComplete d.trainMeasure d.trainNull).mp (h.trans inf_le_left)
    have htest : D ≤ (d.testComplete =ᴮ L.d.testComplete) ⊓ (d.testMeasure =ᴮ L.d.testMeasure) := by
      refine (le_inf le_rfl (h.trans inf_le_right)).trans ?_
      rw [inf_iSup_eq']
      apply iSup_le
      intro K
      have hs := (namedCompletedIidStageFormula_iff_reference_checked U hU (inf_le_left.trans hDG) r
        d.testComplete d.testMeasure K).mp inf_le_right
      exact le_inf (hs.trans inf_le_left) (hs.trans (inf_le_right.trans inf_le_left))
    exact le_inf (htrain.trans (inf_le_right.trans inf_le_right)) (le_inf (htest.trans inf_le_left)
      (le_inf (htrain.trans inf_le_left) (le_inf (htest.trans inf_le_right) (htrain.trans (inf_le_right.trans inf_le_left)))))
  · intro h
    apply le_inf
    · apply (namedCompletedIidStageFormula_iff_reference_checked T hT hDG r d.trainComplete d.trainMeasure d.trainNull).mpr
      exact le_inf (h.trans (inf_le_right.trans (inf_le_right.trans inf_le_left)))
        (le_inf (h.trans (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_right)))) (h.trans inf_le_left))
    · apply le_iSup_of_le L.testNull
      apply (namedCompletedIidStageFormula_iff_reference_checked U hU hDG r d.testComplete d.testMeasure L.testNull).mpr
      exact le_inf (h.trans (inf_le_right.trans inf_le_left))
        (le_inf (h.trans (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_left)))) bSet.bv_refl)

#print axioms namedCompletedIidStageFormula_iff_reference_checked
#print axioms namedSplitStageProbabilityFormula_iff_reference_checked
end A4CH
