import A4CHStageProbabilityClauses
import A4CHLegalStageTransport
import A4RiskStageArithmetic
import A4CHPreparedStageCollapse

/-! Every legal row has exactly the data of the genuine fixed-marginal
experiment on its sample and repeat condition. -/

open Fol Lattice A4RiskSeries A4SectionRisk A4Borel A4BooleanReal collapse_algebra
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

open private namedTuple_nth_eq from A4RiskSeriesFormula
open private probabilityFormula_on_eq from A4CHNamedStageProbabilityBands
open private interp from A4CHLegalStageTransport

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private def geometryEq (s t : ModelRiskCutNames B) : B :=
  (s.obsGraph =ᴮ t.obsGraph) ⊓ ((s.labelGraph =ᴮ t.labelGraph) ⊓
    ((s.obsCarrier =ᴮ t.obsCarrier) ⊓ ((s.labelCarrier =ᴮ t.labelCarrier) ⊓
    ((s.targets =ᴮ t.targets) ⊓ ((s.training =ᴮ t.training) ⊓ (s.testing =ᴮ t.testing))))))

private theorem geometryEq_fields {D : B} {s t : ModelRiskCutNames B} (h : D ≤ geometryEq s t) (i : Fin 7) :
    D ≤ (iidStageGeometryFields s).nth' i =ᴮ (iidStageGeometryFields t).nth' i := by
  unfold geometryEq at h
  fin_cases i
  · exact h.trans inf_le_left
  · exact h.trans (inf_le_right.trans (inf_le_left))
  · exact h.trans (inf_le_right.trans (inf_le_right.trans (inf_le_left)))
  · exact h.trans (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans (inf_le_left))))
  · exact h.trans (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans (inf_le_left)))))
  · exact h.trans (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans (inf_le_left))))))
  · exact h.trans (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans (inf_le_right))))))

private theorem pack_eq_of_parts {D : B} {xs : DVec (bSet B) 23} {ref : ModelRiskCutNames B}
    (hg : ∀ i : Fin 7, D ≤ (iidStageGeometryFields (decodeStage xs)).nth' i =ᴮ
      (iidStageGeometryFields (atomicGridNames ref)).nth' i)
    (hp : D ≤ iidStageProbabilityFieldsEq (decodeStage xs) ref)
    (ha : ∀ i : Fin 23, i ∈ arithmeticFields → D ≤ xs.nth' i =ᴮ (stageFields (atomicGridNames ref)).nth' i) :
    D ≤ packStage xs =ᴮ packStage (stageFields (atomicGridNames ref)) := by
  simp only [iidStageProbabilityFieldsEq] at hp
  apply packStage_congr
  intro i
  fin_cases i
  · exact hg 0
  · exact hg 1
  · exact hg 2
  · exact hg 3
  · exact hg 4
  · exact hg 5
  · exact hg 6
  · exact hp.trans inf_le_left
  · exact hp.trans (inf_le_right.trans (inf_le_left))
  · exact hp.trans (inf_le_right.trans (inf_le_right.trans (inf_le_left)))
  · exact hp.trans (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans (inf_le_left))))
  · exact ha 11 (by decide)
  · exact ha 12 (by decide)
  · exact ha 13 (by decide)
  · exact hp.trans (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans (inf_le_right))))
  · exact ha 15 (by decide)
  · exact ha 16 (by decide)
  · exact ha 17 (by decide)
  · exact ha 18 (by decide)
  · exact ha 19 (by decide)
  · exact ha 20 (by decide)
  · exact ha 21 (by decide)
  · exact ha 22 (by decide)

abbrev CollapseRiskNames := ModelRiskCutNames 𝔹_collapse

private def stageSingleReadouts (n : ℕ) (X Y H : bSet B) (d : ModelRiskCutNames B) : ModelRiskCutNames B :=
  { d with
    targets := H, obsCarrier := namedIidTrainingTuple Y n, labelCarrier := Y
    obsGraph := namedJointObservationGraph n H X Y
    labelGraph := namedJointLabelGraph H (namedIidTrainingTuple X n) X Y }

private def stageProductReadouts (r : ℕ) (d template : ModelRiskCutNames B) : ModelRiskCutNames B :=
  { template with
    targets := namedIidCarrier r d.targets, obsCarrier := namedIidCarrier r d.obsCarrier
    labelCarrier := namedIidCarrier r d.labelCarrier
    obsGraph := namedSplitProductReadoutGraph r d.targets d.training d.testing d.obsCarrier d.obsGraph
    labelGraph := namedSplitProductReadoutGraph r d.targets d.training d.testing d.labelCarrier d.labelGraph }
/-- One canonical construction supplying the exact stage laws and
the law hypotheses of the CH risk comparison. -/
structure CanonicalIidStageReference {G : B} {X σ g N : bSet B}
    (μ : NamedProbabilityCutReading G X σ g N) (Y H : bSet B) where
  functional : G ≤ bSet.is_func g
  singletons : G ≤ ⨅ x : bSet B, (x ∈ᴮ X) ⟹ (({x} : bSet B) ∈ᴮ σ)
  typedClass : G ≤ H ⊆ᴮ bSet.functions X Y
  template : ModelRiskCutNames B

namespace CanonicalIidStageReference

variable {G : B} {X σ g N Y H : bSet B} {μ : NamedProbabilityCutReading G X σ g N}
variable (p : CanonicalIidStageReference μ Y H)

abbrev series := μ.iidProductSeries p.functional

def singleLaw (k : ℕ) :
    NamedIidTrainingRiskLaws μ k (stageSingleReadouts k X Y H p.template) :=
  namedIidTrainingRiskLaws_of_series μ p.series p.singletons k (stageSingleReadouts k X Y H p.template)

theorem train_functional (k : ℕ) : G ≤ bSet.is_func (p.singleLaw k).d.trainMeasure :=
  (p.singleLaw k).trainGraph.function.trans (inf_le_left.trans inf_le_left)

theorem test_functional (k : ℕ) : G ≤ bSet.is_func (p.singleLaw k).d.testMeasure :=
  (p.singleLaw k).testGraph.function.trans (inf_le_left.trans inf_le_left)

abbrev trainSeries (k : ℕ) := (p.singleLaw k).train.iidProductSeries (p.train_functional k)
abbrev testSeries (k : ℕ) := (p.singleLaw k).test.iidProductSeries (p.test_functional k)

def productLaw (k r : ℕ) :
    NamedSplitIidRiskLaws (p.singleLaw k).train (p.singleLaw k).test r
      (stageProductReadouts r (p.singleLaw k).d p.template) :=
  namedSplitIidRiskLaws_of_series (p.singleLaw k).train (p.singleLaw k).test
    (p.trainSeries k) (p.testSeries k) r (stageProductReadouts r (p.singleLaw k).d p.template)

abbrev single (k : ℕ) : ModelRiskCutNames B := atomicGridNames (p.singleLaw k).d
abbrev product (k r : ℕ) : ModelRiskCutNames B := atomicGridNames (p.productLaw k r).d

private theorem observation_typed (k : ℕ) :
    let a := (p.singleLaw k).d
    G ≤ bSet.is_function (bSet.prod a.targets (bSet.prod a.training a.testing)) a.obsCarrier a.obsGraph := by
  dsimp only
  rw [(p.singleLaw k).layout.1,(p.singleLaw k).layout.2,
    (p.singleLaw k).readouts.1,(p.singleLaw k).readouts.2.2.1,(p.singleLaw k).readouts.2.2.2.2]
  exact namedJointObservationGraph_is_function k H X Y p.typedClass

private theorem label_typed (k : ℕ) :
    let a := (p.singleLaw k).d
    G ≤ bSet.is_function (bSet.prod a.targets (bSet.prod a.training a.testing)) a.labelCarrier a.labelGraph := by
  dsimp only
  rw [(p.singleLaw k).layout.1,(p.singleLaw k).layout.2,
    (p.singleLaw k).readouts.2.1,(p.singleLaw k).readouts.2.2.2.1,(p.singleLaw k).readouts.2.2.2.2]
  exact namedJointLabelGraph_is_function H (namedIidTrainingTuple X k) X Y p.typedClass

set_option maxHeartbeats 3000000 in
theorem singleRows_exact (data : DVec (bSet B) 19)
    (hX : data.nth' 0 = X) (hY : data.nth' 4 = Y) (hH : data.nth' 8 = H)
    (hGraph : data.nth' 11 = g) (hσ : G ≤ data.nth' 1 =ᴮ σ)
    (D : B) (n k : ℕ) (xs : DVec (bSet B) 23) (hDG : D ≤ G)
    (h : D ≤ singleRowRequirements singleStageProbabilityClause riskStageArithmeticFormula data n k xs) :
    D ≤ packStage xs =ᴮ packStage (stageFields (p.single k)) := by
  let K := p.singleLaw k
  have hGeom : D ≤ iidSingleStageGeometryValue (decodeStage xs) k X Y H := by
    have h' := h.trans inf_le_left
    change D ≤ interp (iidSingleStageGeometryArguments (decodeStage xs) (bSet.of_nat k)
      (data.nth' 0) (data.nth' 4) (data.nth' 8)) iidSingleStageGeometryFormula at h'
    rw [hX,hY,hH] at h'
    exact ((le_inf le_rfl h').trans_eq
      (iidSingleStageGeometryFormula_realize_checked (decodeStage xs) k X Y H (hDG.trans p.typedClass))).trans inf_le_right
  have hRaw := (h.trans (inf_le_right.trans inf_le_left)).trans_eq
    (singleStageProbabilityClause_realize data (data.nth' 17) (bSet.of_nat n) (bSet.of_nat k) xs)
  rw [hX,hGraph] at hRaw
  let aa := namedSingleStageProbabilityArguments (decodeStage xs) (bSet.of_nat k) X (data.nth' 1) g
  let aa' := namedSingleStageProbabilityArguments (decodeStage xs) (bSet.of_nat k) X σ g
  have hArgs : ∀ i : Fin 14, D ≤ aa.nth' i =ᴮ aa'.nth' i := by
    intro i
    fin_cases i <;> first | exact hDG.trans hσ | exact bSet.bv_refl
  have hP := (probabilityFormula_on_eq namedSingleStageProbabilityFormula aa aa' hArgs).mp hRaw
  have hp := (namedSingleStageProbabilityFormula_iff_reference_on_band μ p.series p.functional p.singletons
    hDG k bSet.bv_refl (decodeStage xs) (stageSingleReadouts k X Y H p.template)).mp hP
  apply pack_eq_of_parts (ref := K.d) _ hp
    ((riskStageArithmeticFormula_iff_atomicGridNames K.d K.real_order xs).mp (h.trans (inf_le_right.trans inf_le_right)))
  apply geometryEq_fields
  change D ≤ geometryEq (decodeStage xs) K.d
  unfold geometryEq
  rw [K.readouts.1,K.readouts.2.1,K.readouts.2.2.1,K.readouts.2.2.2.1,K.readouts.2.2.2.2,K.layout.1,K.layout.2]
  exact hGeom

set_option maxHeartbeats 3000000 in
theorem productRows_exact (data : DVec (bSet B) 19) (D : B) (n k r : ℕ)
    (xs ys : DVec (bSet B) 23) (hDG : D ≤ G)
    (hy : D ≤ packStage ys =ᴮ packStage (stageFields (p.single k)))
    (h : D ≤ splitRowRequirements splitStageProbabilityClause riskStageArithmeticFormula data n r xs ys) :
    D ≤ packStage xs =ᴮ packStage (stageFields (p.product k r)) := by
  let K := p.singleLaw k
  let L := p.productLaw k r
  let d := decodeStage xs
  let b := decodeStage ys
  have field (i : Fin 23) : D ≤ ys.nth' i =ᴮ (stageFields (p.single k)).nth' i :=
    hy.trans (namedTuple_nth_eq _ _ i)
  have hb : ∀ i : Fin 15, D ≤ (iidSplitStageGeometryArguments d b (bSet.of_nat r)).nth' i =ᴮ
      (iidSplitStageGeometryArguments d K.d (bSet.of_nat r)).nth' i := by
    intro i
    fin_cases i
    · exact bSet.bv_refl
    · exact bSet.bv_refl
    · exact bSet.bv_refl
    · exact bSet.bv_refl
    · exact bSet.bv_refl
    · exact bSet.bv_refl
    · exact bSet.bv_refl
    · exact field 0
    · exact field 1
    · exact field 2
    · exact field 3
    · exact field 4
    · exact field 5
    · exact field 6
    · exact bSet.bv_refl
  have hGeomD := (probabilityFormula_on_eq iidSplitStageGeometryFormula _ _ hb).mp (h.trans inf_le_left)
  have hGeom : D ≤ iidSplitStageGeometryValue d K.d r := by
    refine ((le_inf le_rfl hGeomD).trans_eq
      (iidSplitStageGeometryFormula_realize_checked d K.d r (hDG.trans (p.observation_typed k))
        (hDG.trans (p.label_typed k)))).trans inf_le_right
  have hP := (h.trans (inf_le_right.trans inf_le_left)).trans_eq
    (splitStageProbabilityClause_realize data (data.nth' 18) (bSet.of_nat n) (bSet.of_nat r) xs ys)
  have hp := (namedSplitStageProbabilityFormula_iff_reference_on_band K.train K.test
    (p.trainSeries k) (p.testSeries k) (p.train_functional k) (p.test_functional k)
    hDG r bSet.bv_refl d b (stageProductReadouts r K.d p.template) (field 5) (field 6)
    (field 9) (field 8) (field 14) (field 10)).mp hP
  apply pack_eq_of_parts (ref := L.d) _ hp
    ((riskStageArithmeticFormula_iff_atomicGridNames L.d L.real_order xs).mp (h.trans (inf_le_right.trans inf_le_right)))
  apply geometryEq_fields
  change D ≤ geometryEq d L.d
  unfold geometryEq
  rw [L.readouts.1,L.readouts.2.1,L.readouts.2.2.1,L.readouts.2.2.2.1,L.readouts.2.2.2.2,L.layout.1,L.layout.2]
  exact hGeom

end CanonicalIidStageReference

#print axioms CanonicalIidStageReference.singleRows_exact
#print axioms CanonicalIidStageReference.productRows_exact
end A4CH
