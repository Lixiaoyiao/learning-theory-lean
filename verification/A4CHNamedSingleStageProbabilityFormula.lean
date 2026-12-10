import A4CHNamedSplitStageProbabilityFormula
import A4CHNamedTrainingProbabilityTransportFormula

/-! Single-stage probability fields are obtained from the literal
nested iid stage, the finite function-record transport, and completion. -/

open A4Borel A4BooleanReal A4SectionRisk Lattice Fol
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]
private abbrev F (n : ℕ) := bounded_formula L_ZFC n
private abbrev T (n : ℕ) := bounded_term L_ZFC n
private abbrev v {n : ℕ} (i : Fin n) : T n := bd_var i

/-- The five single-stage probability fields and sample size are
followed by input carrier, input sigma algebra, input measure, and
the real, zero, unit, addition and multiplication names. -/
def namedSingleStageProbabilityFormula : F 14 :=
  let record : F 22 := PaperFormula.instantiate finiteRecordSpaceFormula
    (.cons (v 7) (.cons (v 13) (.cons (v 14) .nil)))
  let nested : F 22 := PaperFormula.instantiate namedIidStageGraphFormula
    (.cons (v 6) (.cons (v 5) (.cons (v 4) (.cons (v 13) (.cons (v 14) (.cons (v 15)
      (.cons (v 16) (.cons (v 17) (.cons (v 18) (.cons (v 19) (.cons (v 20) (.cons (v 21) .nil))))))))))))
  let borel : F 22 := PaperFormula.instantiate namedTrainingGraphBorelFormula
    (.cons (v 3) (.cons (v 7) (.cons (v 6) (.cons (v 5) (.cons (v 13) .nil)))))
  let law : F 22 := PaperFormula.instantiate namedProbabilityLawFormula
    (.cons (v 2) (.cons (v 3) (.cons (v 7) (.cons (v 17) (.cons (v 18) (.cons (v 19)
      (.cons (v 1) (.cons (v 20) .nil))))))))
  let transfer : F 22 := PaperFormula.instantiate namedTrainingPushforwardFormula
    (.cons (v 2) (.cons (v 4) (.cons (v 3) (.cons (v 7) (.cons (v 6) (.cons (v 13) .nil))))))
  let train : F 22 := PaperFormula.instantiate namedProbabilityCompletionFormula
    (.cons (v 10) (.cons (v 12) (.cons (v 8) (.cons (v 7) (.cons (v 3) (.cons (v 2)
      (.cons (v 17) (.cons (v 18) (.cons (v 19) (.cons (v 20) .nil))))))))))
  let test : F 22 := PaperFormula.instantiate namedProbabilityCompletionFormula
    (.cons (v 9) (.cons (v 11) (.cons (v 0) (.cons (v 14) (.cons (v 15) (.cons (v 16)
      (.cons (v 17) (.cons (v 18) (.cons (v 19) (.cons (v 20) .nil))))))))))
  bd_ex (bd_ex (bd_ex (bd_ex (bd_ex (bd_ex (bd_ex (bd_ex
    (bd_and (bd_and (bd_and record nested) (bd_and borel (bd_and law transfer)))
      (bd_and train test)))))))))

def namedSingleStageProbabilityArguments (d : ModelRiskCutNames B) (r X σ g : bSet B) : DVec (bSet B) 14 :=
  .cons d.trainNull (.cons d.testComplete (.cons d.trainComplete (.cons d.testMeasure (.cons d.trainMeasure
    (.cons r (.cons X (.cons σ (.cons g (.cons (roundedCutCarrier B) (.cons (checkedCut 0)
      (.cons (checkedCut 1) (.cons (namedProbabilityCutAdditionGraph B) (.cons (namedProbabilityCutProductGraph B) .nil)))))))))))))

private def stageFormulaValue {n : ℕ} (f : F n) (a : DVec (bSet B) n) : B :=
  boolean_realize_bounded_formula (S := V B) a f .nil

private theorem stageFormulaValue_transport {D : B} {n : ℕ} (f : F n) (a b : DVec (bSet B) n)
    (he : D ≤ ⨅ i : Fin n, (V B).eq (a.nth' i) (b.nth' i)) (h : D ≤ stageFormulaValue f a) :
    D ≤ stageFormulaValue f b :=
  (le_inf he h).trans (boolean_realize_bounded_formula_congr (inferInstance : Nonempty (V B)) a b f .nil)

private def trainingBorelArguments (W S Z ρ r : bSet B) : DVec (bSet B) 5 :=
  .cons W (.cons S (.cons Z (.cons ρ (.cons r .nil))))

private theorem namedTrainingGraphMeasure_on_eq {G D : B} {n : ℕ} {X σ h N : bSet B}
    (ν : NamedProbabilityCutReading G (namedIidCarrier n X)
      (namedIidCylinderSigma n (namedIidCarrier n X) σ) h N) (hDG : D ≤ G) :
    D ≤ namedTrainingGraphMeasure (ν.on hDG) =ᴮ namedTrainingGraphMeasure ν := by
  exact namedProbabilityGraph_eq_of_borel_masses (namedTrainingGraphReading (ν.on hDG))
    ((namedTrainingGraphReading ν).on hDG)
    (namedTrainingGraphReading_is_probability (ν.on hDG)).function
    (hDG.trans (namedTrainingGraphReading_is_probability ν).function) (fun _ => bSet.bv_refl)

private def namedSingleStageProbabilityValue (d : ModelRiskCutNames B) (n : ℕ) (X σ g : bSet B) : B :=
  ⨆ S : bSet B, ⨆ Z : bSet B, ⨆ ρ : bSet B, ⨆ h : bSet B, ⨆ W : bSet B, ⨆ m : bSet B, ⨆ N : bSet B, ⨆ K : bSet B,
    ((((S =ᴮ namedIidTrainingTuple X n) ⊓ stageFormulaValue namedIidStageGraphFormula
      (namedIidStageGraphArguments Z ρ h (bSet.of_nat n) X σ g)) ⊓
      (stageFormulaValue namedTrainingGraphBorelFormula (trainingBorelArguments W S Z ρ (bSet.of_nat n)) ⊓
        (stageFormulaValue namedProbabilityLawFormula (namedProbabilityLawArguments S W m (roundedCutCarrier B)
          (checkedCut 0) (checkedCut 1) N (namedProbabilityCutAdditionGraph B)) ⊓
          stageFormulaValue namedTrainingPushforwardFormula (namedTrainingPushforwardArguments m h W S Z (bSet.of_nat n))))) ⊓
      (stageFormulaValue namedProbabilityCompletionFormula
        (namedProbabilityCompletionArguments d.trainComplete d.trainMeasure d.trainNull S W m) ⊓
        stageFormulaValue namedProbabilityCompletionFormula
          (namedProbabilityCompletionArguments d.testComplete d.testMeasure K X σ g)))

set_option maxHeartbeats 1400000 in
private theorem namedSingleStageProbabilityFormula_realize_checked (d : ModelRiskCutNames B) (n : ℕ) (X σ g : bSet B) :
    stageFormulaValue namedSingleStageProbabilityFormula (namedSingleStageProbabilityArguments d (bSet.of_nat n) X σ g) =
      namedSingleStageProbabilityValue d n X σ g := by
  simp only [stageFormulaValue,namedSingleStageProbabilityFormula,namedSingleStageProbabilityArguments,
    namedSingleStageProbabilityValue,trainingBorelArguments,namedIidStageGraphArguments,namedProbabilityLawArguments,
    namedTrainingPushforwardArguments,namedProbabilityCompletionArguments,
    PaperFormula.realize_instantiate,DVec.map,finiteRecordSpaceFormula_realize_checked,
    boolean_realize_bounded_formula_ex,boolean_realize_bounded_formula_and,boolean_realize_bounded_term,DVec.nth,V_exists]
  rfl

set_option maxHeartbeats 2800000 in
theorem namedSingleStageProbabilityFormula_iff_reference_checked {G D : B} {X σ g N : bSet B}
    (base : NamedProbabilityCutReading G X σ g N) (P : NamedIidProductSeries base) (hBase : G ≤ bSet.is_func g)
    (hIn : G ≤ ⨅ x : bSet B, (x ∈ᴮ X) ⟹ (({x} : bSet B) ∈ᴮ σ))
    (hDG : D ≤ G) (n : ℕ) (d names : ModelRiskCutNames B) :
    let K := namedIidTrainingRiskLaws_of_series base P hIn n names
    (D ≤ boolean_realize_bounded_formula (S := V B)
      (namedSingleStageProbabilityArguments d (bSet.of_nat n) X σ g) namedSingleStageProbabilityFormula .nil) ↔
    D ≤ (d.trainNull =ᴮ K.d.trainNull) ⊓ ((d.testComplete =ᴮ K.d.testComplete) ⊓
      ((d.trainComplete =ᴮ K.d.trainComplete) ⊓ ((d.testMeasure =ᴮ K.d.testMeasure) ⊓
        (d.trainMeasure =ᴮ K.d.trainMeasure)))) := by
  dsimp only
  change (D ≤ stageFormulaValue namedSingleStageProbabilityFormula
    (namedSingleStageProbabilityArguments d (bSet.of_nat n) X σ g)) ↔ _
  rw [namedSingleStageProbabilityFormula_realize_checked]
  let K := namedIidTrainingRiskLaws_of_series base P hIn n names
  let S₀ := namedIidTrainingTuple X n
  let Z₀ := namedIidCarrier n X
  let ρ₀ := namedIidCylinderSigma n Z₀ σ
  let W₀ := namedTrainingGraphBorel n X σ
  let ν := P.reading n
  let tr := namedTrainingGraphReading ν
  let m₀ := namedTrainingGraphMeasure ν
  let h₀ := P.graph n
  have hF := (P.probability n).function.trans (inf_le_left.trans inf_le_left)
  have hT := (namedTrainingGraphReading_is_probability ν).function.trans (inf_le_left.trans inf_le_left)
  constructor
  · intro hyp
    refine (le_inf le_rfl hyp).trans ?_
    simp only [namedSingleStageProbabilityValue,inf_iSup_eq']
    apply iSup_le
    intro S
    apply iSup_le
    intro Z
    apply iSup_le
    intro ρ
    apply iSup_le
    intro h
    apply iSup_le
    intro W
    apply iSup_le
    intro m
    apply iSup_le
    intro N'
    apply iSup_le
    intro K'
    let a := namedIidStageGraphArguments Z ρ h (bSet.of_nat n) X σ g
    let b := trainingBorelArguments W S Z ρ (bSet.of_nat n)
    let c := namedProbabilityLawArguments S W m (roundedCutCarrier B) (checkedCut 0) (checkedCut 1) N'
      (namedProbabilityCutAdditionGraph B)
    let f := namedTrainingPushforwardArguments m h W S Z (bSet.of_nat n)
    let t := namedProbabilityCompletionArguments d.trainComplete d.trainMeasure d.trainNull S W m
    let s := namedProbabilityCompletionArguments d.testComplete d.testMeasure K' X σ g
    let E := D ⊓ ((((S =ᴮ S₀) ⊓ stageFormulaValue namedIidStageGraphFormula a) ⊓
      (stageFormulaValue namedTrainingGraphBorelFormula b ⊓
        (stageFormulaValue namedProbabilityLawFormula c ⊓ stageFormulaValue namedTrainingPushforwardFormula f))) ⊓
      (stageFormulaValue namedProbabilityCompletionFormula t ⊓ stageFormulaValue namedProbabilityCompletionFormula s))
    have hE : E ≤ G := inf_le_left.trans hDG
    have hMain := (inf_le_right : E ≤ _).trans inf_le_left
    have heS : E ≤ S =ᴮ S₀ := hMain.trans (inf_le_left.trans inf_le_left)
    have hNested := (namedIidStageGraphFormula_iff_reference_checked P hBase hE n Z ρ h).mp
      (hMain.trans (inf_le_left.trans inf_le_right))
    have heZ : E ≤ Z =ᴮ Z₀ := hNested.trans inf_le_left
    have heρ : E ≤ ρ =ᴮ ρ₀ := hNested.trans (inf_le_right.trans inf_le_left)
    have heh : E ≤ h =ᴮ h₀ := hNested.trans (inf_le_right.trans inf_le_right)
    let b₀ := trainingBorelArguments W S₀ Z₀ ρ₀ (bSet.of_nat n)
    have hb : E ≤ ⨅ i : Fin 5, (V B).eq (b.nth' i) (b₀.nth' i) := by
      apply le_iInf
      intro i
      fin_cases i <;> first | exact heS | exact heZ | exact heρ | exact bSet.bv_refl
    have heW : E ≤ W =ᴮ W₀ :=
      (stageFormulaValue_transport _ b b₀ hb (hMain.trans (inf_le_right.trans inf_le_left))).trans_eq
        (namedTrainingGraphBorelFormula_realize_checked n X σ W)
    have law : NamedProbabilityCutGraph E S W m N' :=
      namedProbabilityCutGraph_of_canonicalLawFormula (hMain.trans
        (inf_le_right.trans (inf_le_right.trans inf_le_left)))
    have law₀ := namedProbabilityCutGraph_congr_sigma heW (namedProbabilityCutGraph_congr_carrier heS law)
    let f₀ := namedTrainingPushforwardArguments m h₀ W₀ S₀ Z₀ (bSet.of_nat n)
    have hf : E ≤ ⨅ i : Fin 6, (V B).eq (f.nth' i) (f₀.nth' i) := by
      apply le_iInf
      intro i
      fin_cases i <;> first | exact heS | exact heZ | exact heW | exact heh | exact bSet.bv_refl
    have hem : E ≤ m =ᴮ m₀ :=
      bSet.bv_trans
        ((namedTrainingPushforwardFormula_iff_reference_checked (ν.on hE) (hE.trans hF) law₀).mp
          (stageFormulaValue_transport _ f f₀ hf (hMain.trans (inf_le_right.trans (inf_le_right.trans inf_le_right)))))
        (namedTrainingGraphMeasure_on_eq ν hE)
    let t₀ := namedProbabilityCompletionArguments d.trainComplete d.trainMeasure d.trainNull S₀ W₀ m₀
    have ht : E ≤ ⨅ i : Fin 10, (V B).eq (t.nth' i) (t₀.nth' i) := by
      apply le_iInf
      intro i
      fin_cases i <;> first | exact heS | exact heW | exact hem | exact bSet.bv_refl
    have hTr :=
      (namedProbabilityCompletionFormula_iff_reference_on tr hT tr.completion hE
        d.trainComplete d.trainMeasure d.trainNull).mp
          (stageFormulaValue_transport _ t t₀ ht (inf_le_right.trans (inf_le_right.trans inf_le_left)))
    have hTe := (namedProbabilityCompletionFormula_iff_reference_on base hBase base.completion hE
      d.testComplete d.testMeasure K').mp (inf_le_right.trans (inf_le_right.trans inf_le_right))
    exact le_inf (hTr.trans (inf_le_right.trans inf_le_right)) (le_inf (hTe.trans inf_le_left)
      (le_inf (hTr.trans inf_le_left) (le_inf (hTe.trans (inf_le_right.trans inf_le_left))
        (hTr.trans (inf_le_right.trans inf_le_left)))))
  · intro hyp
    apply le_iSup_of_le S₀
    apply le_iSup_of_le Z₀
    apply le_iSup_of_le ρ₀
    apply le_iSup_of_le h₀
    apply le_iSup_of_le W₀
    apply le_iSup_of_le m₀
    apply le_iSup_of_le (namedProbabilityZeroFamily W₀ m₀)
    apply le_iSup_of_le K.testNull
    refine le_inf (le_inf (le_inf bSet.bv_refl ?_) (le_inf ?_ (le_inf ?_ ?_))) ?_
    · exact (namedIidStageGraphFormula_iff_reference_checked P hBase hDG n Z₀ ρ₀ h₀).mpr
        (le_inf bSet.bv_refl (le_inf bSet.bv_refl bSet.bv_refl))
    · exact bSet.bv_refl.trans_eq (namedTrainingGraphBorelFormula_realize_checked n X σ W₀).symm
    · exact namedProbabilityCutGraph_iff_canonicalLawFormula.mp
        (namedProbabilityCutGraph_restrict_condition (namedTrainingGraphReading_is_probability ν) hDG)
    · exact (namedTrainingPushforwardFormula_iff_reference_checked (ν.on hDG) (hDG.trans hF)
        (namedProbabilityCutGraph_restrict_condition (namedTrainingGraphReading_is_probability ν) hDG)).mpr
          (bSet.bv_symm (namedTrainingGraphMeasure_on_eq ν hDG))
    · refine le_inf ((namedProbabilityCompletionFormula_iff_reference_on tr hT tr.completion hDG
          d.trainComplete d.trainMeasure d.trainNull).mpr ?_)
        ((namedProbabilityCompletionFormula_iff_reference_on base hBase base.completion hDG
          d.testComplete d.testMeasure K.testNull).mpr ?_)
      · exact le_inf (hyp.trans (inf_le_right.trans (inf_le_right.trans inf_le_left)))
          (le_inf (hyp.trans (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_right))))
            (hyp.trans inf_le_left))
      · exact le_inf (hyp.trans (inf_le_right.trans inf_le_left))
          (le_inf (hyp.trans (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_left)))) bSet.bv_refl)

#print axioms namedSingleStageProbabilityFormula_iff_reference_checked
end A4CH
