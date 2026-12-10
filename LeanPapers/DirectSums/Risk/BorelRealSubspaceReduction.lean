import LeanPapers.DirectSums.Risk.BorelIteratedRecoding
import LeanPapers.DirectSums.Risk.BorelAsymptoticSeparation
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-! Reduce the standard Borel experiments in A.4 to Borel subspaces of the reals. -/

open Filter MeasureTheory Set

noncomputable section
namespace LeanPapers.DirectSums.Risk

open FinitePrior CountablySupported

section Recoding

variable {I X X' Y Y' : Type*} [MeasurableSpace X] [MeasurableSpace X']
    [MeasurableSpace Y] [MeasurableSpace Y']

def recodeConceptFamily (eX : X ≃ᵐ X') (eY : Y ≃ᵐ Y') (h : I → X → Y) : I → X' → Y' :=
  fun t x => eY (h t (eX.symm x))

/-- Deterministic and randomized targetwise risks with test-first integration. -/
def iidIteratedRiskPair (D : Measure X) (h : I → X → Y) (n : ℕ) : ℝ × ℝ :=
  (iidDeterministicIteratedRisk D h n,
    iteratedMinimaxRisk (Measure.pi (fun _ : Fin n => D)) D (splitTraining h) (splitTest h))

theorem recodeConceptFamily_measurable (eX : X ≃ᵐ X') (eY : Y ≃ᵐ Y')
    {h : I → X → Y} {t : I} (ht : Measurable (h t)) : Measurable (recodeConceptFamily eX eY h t) :=
  eY.measurable.comp (ht.comp eX.symm.measurable)

/-- Exact recoding of the iid split experiment, preserving the separately
completed training and test integrals for each target. -/
theorem iidIteratedRiskPair_recode (eX : X ≃ᵐ X') (eY : Y ≃ᵐ Y')
    (D : Measure X) [IsProbabilityMeasure D] (h : I → X → Y) (n : ℕ) :
    iidIteratedRiskPair (D.map eX) (recodeConceptFamily eX eY h) n = iidIteratedRiskPair D h n := by
  let D' := D.map eX
  let eS : (Fin n → X) ≃ᵐ (Fin n → X') := MeasurableEquiv.piCongrRight (fun _ => eX)
  let eT : (Fin n → Y) ≃ᵐ (Fin n → Y') := MeasurableEquiv.piCongrRight (fun _ => eY)
  letI : IsProbabilityMeasure D' := Measure.isProbabilityMeasure_map eX.measurable.aemeasurable
  have hD : MeasurePreserving eX D D' := ⟨eX.measurable,rfl⟩
  have hS : MeasurePreserving eS (Measure.pi (fun _ : Fin n => D)) (Measure.pi (fun _ : Fin n => D')) :=
    measurePreserving_pi _ _ (fun _ => hD)
  have hr := iteratedRiskPair_recode eS.symm eX.symm (eT.symm.toEquiv) eY hS.symm hD.symm
    (splitTraining (n := n) h) (splitTest (n := n) h)
  exact Prod.ext hr.1 hr.2

/-- The same recoding on independently sampled product observations, with
the actual row layout of the labels and of the test input. -/
theorem iidProductIteratedRiskPair_recode (eX : X ≃ᵐ X') (eY : Y ≃ᵐ Y')
    (D : Measure X) [IsProbabilityMeasure D] (h : I → X → Y) (r n : ℕ) :
    iidIteratedRiskPair (Measure.pi (fun _ : Fin r => D.map eX))
      (productConcept r (recodeConceptFamily eX eY h)) n =
    iidIteratedRiskPair (Measure.pi (fun _ : Fin r => D)) (productConcept r h) n := by
  let D' := D.map eX
  let P := Measure.pi (fun _ : Fin r => D)
  let P' := Measure.pi (fun _ : Fin r => D')
  let e : (Fin r → X) ≃ᵐ (Fin r → X') := MeasurableEquiv.piCongrRight (fun _ => eX)
  let b : (Fin r → Y) ≃ᵐ (Fin r → Y') := MeasurableEquiv.piCongrRight (fun _ => eY)
  letI : IsProbabilityMeasure D' := Measure.isProbabilityMeasure_map eX.measurable.aemeasurable
  have hD : MeasurePreserving eX D D' := ⟨eX.measurable,rfl⟩
  have hP : MeasurePreserving e P P' := measurePreserving_pi _ _ (fun _ => hD)
  have hC : recodeConceptFamily e b (productConcept r h) = productConcept r (recodeConceptFamily eX eY h) := rfl
  change iidIteratedRiskPair P' (productConcept r (recodeConceptFamily eX eY h)) n = _
  rw [← hP.map_eq,← hC]
  exact iidIteratedRiskPair_recode e b P (productConcept r h) n

def recodedBorelFunction (eX : X ≃ᵐ X') (eY : Y ≃ᵐ Y') (f : {f : X → Y // Measurable f}) :
    {f : X' → Y' // Measurable f} :=
  ⟨fun x => eY (f.val (eX.symm x)), eY.measurable.comp (f.property.comp eX.symm.measurable)⟩

def recodedBorelClass (eX : X ≃ᵐ X') (eY : Y ≃ᵐ Y') (H : Set {f : X → Y // Measurable f}) :
    Set {f : X' → Y' // Measurable f} :=
  range (fun t : BorelConcept H => recodedBorelFunction eX eY t.val)

def recodedBorelClassEquiv (eX : X ≃ᵐ X') (eY : Y ≃ᵐ Y') (H : Set {f : X → Y // Measurable f}) :
    BorelConcept H ≃ BorelConcept (recodedBorelClass eX eY H) :=
  Equiv.ofInjective (fun t : BorelConcept H => recodedBorelFunction eX eY t.val) (by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    funext x
    have hEq := congrFun (congrArg Subtype.val h) (eX x)
    exact eY.injective (by simpa only [recodedBorelFunction,MeasurableEquiv.symm_apply_apply] using hEq))

end Recoding

private theorem iteratedMinimaxRisk_target_surj {I J S X A Y : Type*}
    [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : Measure S) (D : Measure X) (obs : S × X → I → A) (label : S × X → I → Y)
    (f : J → I) (hf : Function.Surjective f) :
    iteratedMinimaxRisk μ D (fun z j => obs z (f j)) (fun z j => label z (f j)) = iteratedMinimaxRisk μ D obs label := by
  unfold iteratedMinimaxRisk iteratedMinimaxAccuracy
  congr 2
  ext a
  constructor
  · rintro ⟨K,hK,hAcc⟩
    refine ⟨K,⟨hK.1,fun i => ?_⟩,fun i => ?_⟩
    · obtain ⟨j,rfl⟩ := hf i
      exact hK.2 j
    · obtain ⟨j,rfl⟩ := hf i
      exact hAcc j
  · rintro ⟨K,hK,hAcc⟩
    exact ⟨K,⟨hK.1,fun j => hK.2 (f j)⟩,fun j => hAcc (f j)⟩

theorem iidIteratedRiskPair_target_surj {I J X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (D : Measure X) (h : I → X → Y) (n : ℕ) (f : J → I) (hf : Function.Surjective f) :
    iidIteratedRiskPair D (h ∘ f) n = iidIteratedRiskPair D h n := by
  apply Prod.ext
  · exact deterministicIteratedRisk_target_surj _ _ (splitTraining h) (splitTest h) f hf
  · exact iteratedMinimaxRisk_target_surj _ _ (splitTraining h) (splitTest h) f hf

section BorelClasses

variable {X X' Y Y' : Type*} [MeasurableSpace X] [MeasurableSpace X']
    [MeasurableSpace Y] [MeasurableSpace Y'] [MeasurableSingletonClass Y']

theorem iidIteratedRiskPair_recodedBorelClass (eX : X ≃ᵐ X') (eY : Y ≃ᵐ Y')
    (D : Measure X) [IsProbabilityMeasure D] (H : Set {f : X → Y // Measurable f}) (n : ℕ) :
    iidIteratedRiskPair (D.map eX) (fun t : BorelConcept (recodedBorelClass eX eY H) => t.val.val) n =
      iidIteratedRiskPair D (fun t : BorelConcept H => t.val.val) n := by
  let e := recodedBorelClassEquiv eX eY H
  let h (t : BorelConcept H) := t.val.val
  let h' (t : BorelConcept (recodedBorelClass eX eY H)) := t.val.val
  have hh : h' ∘ e = recodeConceptFamily eX eY h := rfl
  rw [← iidIteratedRiskPair_target_surj (D.map eX) h' n e e.surjective,hh]
  exact iidIteratedRiskPair_recode eX eY D h n

theorem iidProductIteratedRiskPair_recodedBorelClass (eX : X ≃ᵐ X') (eY : Y ≃ᵐ Y')
    (D : Measure X) [IsProbabilityMeasure D] (H : Set {f : X → Y // Measurable f}) (r n : ℕ) :
    iidIteratedRiskPair (Measure.pi (fun _ : Fin r => D.map eX))
      (productConcept r (fun t : BorelConcept (recodedBorelClass eX eY H) => t.val.val)) n =
    iidIteratedRiskPair (Measure.pi (fun _ : Fin r => D))
      (productConcept r (fun t : BorelConcept H => t.val.val)) n := by
  let e := recodedBorelClassEquiv eX eY H
  let h (t : BorelConcept H) := t.val.val
  let h' (t : BorelConcept (recodedBorelClass eX eY H)) := t.val.val
  let er : (Fin r → BorelConcept H) ≃ (Fin r → BorelConcept (recodedBorelClass eX eY H)) :=
    Equiv.piCongrRight (fun _ => e)
  have hh : productConcept r h' ∘ er = productConcept r (recodeConceptFamily eX eY h) := rfl
  rw [← iidIteratedRiskPair_target_surj _ (productConcept r h') n er er.surjective,hh]
  exact iidProductIteratedRiskPair_recode eX eY D h r n

end BorelClasses

/-- The original fixed-marginal separation with both spaces restricted
to Borel subspaces of the reals. Its hypotheses and measures use the inherited
Borel structures. -/
def RealSubspaceFixedMarginalSeparation : Prop :=
  ∃ (U V : Set ℝ) (_ : MeasurableSet U) (_ : MeasurableSet V) (_ : Nonempty V)
    (D : Measure U) (_ : IsProbabilityMeasure D)
    (H : Set {f : U → V // Measurable f}) (_ : Nonempty (BorelConcept H)) (r : ℕ → ℕ),
    IidAsymptoticSeparation D (fun f : BorelConcept H => f.val.val) r

/-- Restricting the original A.4 separation to Borel real subspaces does
not change the existence of a witness. The whole risk curves, not only
the separation inequalities, are invariant under the recoding. -/
theorem borelFixedMarginalSeparation_iff_realSubspaces :
    BorelFixedMarginalSeparation ↔ RealSubspaceFixedMarginalSeparation := by
  constructor
  · rintro ⟨X,Y,mX,mY,bsX,bsY,hY,nY,D,pD,H,nH,r,hSep⟩
    letI := mX
    letI := mY
    letI := bsX
    letI := bsY
    letI := hY
    letI := pD
    obtain ⟨U,hU,⟨eX⟩⟩ := exists_subset_real_measurableEquiv X
    obtain ⟨V,hV,⟨eY⟩⟩ := exists_subset_real_measurableEquiv Y
    let H' := recodedBorelClass eX eY H
    let D' := D.map eX
    refine ⟨U,V,hU,hV,⟨eY (Classical.choice nY)⟩,D',Measure.isProbabilityMeasure_map eX.measurable.aemeasurable,
      H',⟨recodedBorelClassEquiv eX eY H (Classical.choice nH)⟩,r,?_⟩
    intro ε hε
    filter_upwards [hSep ε hε] with n hn
    have hs := congrArg Prod.fst (iidIteratedRiskPair_recodedBorelClass eX eY D H (n+1))
    have hp := congrArg Prod.fst (iidProductIteratedRiskPair_recodedBorelClass eX eY D H (r n) (n+1))
    change iidDeterministicIteratedProductRisk D' (fun t : BorelConcept H' => t.val.val) (r n) (n+1) <
      ε*min 1 (((r n):ℝ)*iidDeterministicIteratedRisk D' (fun t : BorelConcept H' => t.val.val) (n+1))
    change iidDeterministicIteratedRisk D' (fun t : BorelConcept H' => t.val.val) (n+1) = _ at hs
    change iidDeterministicIteratedProductRisk D' (fun t : BorelConcept H' => t.val.val) (r n) (n+1) = _ at hp
    rw [hs,hp]
    exact hn
  · rintro ⟨U,V,hU,hV,nV,D,hD,H,nH,r,hSep⟩
    exact ⟨U,V,inferInstance,inferInstance,hU.standardBorel,hV.standardBorel,
      inferInstance,nV,D,hD,H,nH,r,hSep⟩

end LeanPapers.DirectSums.Risk
