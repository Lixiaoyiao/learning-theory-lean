import LeanPapers.DirectSums.Risk.StandardCircleLebesgueGap

/-! The existential standard Borel separation in A.4. Both implications
below concern the same proposition, with a strict multiplicative comparison. -/

namespace LeanPapers.DirectSums.Risk

open Filter MeasureTheory Set
open FinitePrior CountablySupported StandardCircle
open scoped Cardinal Classical
noncomputable section

section Risks

variable {I X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- The test-first deterministic risk for iid training and test inputs. -/
def iidDeterministicIteratedRisk (D : Measure X) (h : I → X → Y) (n : ℕ) : ℝ :=
  deterministicIteratedRisk (Measure.pi (fun _ : Fin n => D)) D (splitTraining h) (splitTest h)

/-- The test-first deterministic risk for iid input vectors. -/
def iidDeterministicIteratedProductRisk (D : Measure X) (h : I → X → Y) (r n : ℕ) : ℝ :=
  iidDeterministicIteratedRisk (Measure.pi (fun _ : Fin r => D)) (productConcept r h) n

/-- The product risk becomes arbitrarily small relative to the capped sum
of marginal risks for a fixed input law and an increasing sample size. -/
def IidAsymptoticSeparation (D : Measure X) (h : I → X → Y) (r : ℕ → ℕ) : Prop :=
  ∀ ε > 0, ∀ᶠ n : ℕ in atTop, iidDeterministicIteratedProductRisk D h (r n) (n+1) <
    ε*min 1 ((r n:ℝ)*iidDeterministicIteratedRisk D h (n+1))

end Risks

/-- Existence of an asymptotic fixed-marginal separation on standard
Borel input and label spaces in the test-first deterministic model. -/
def BorelFixedMarginalSeparation : Prop :=
  ∃ (X Y : Type) (mX : MeasurableSpace X) (mY : MeasurableSpace Y),
    letI := mX
    letI := mY
    ∃ (_ : StandardBorelSpace X) (_ : StandardBorelSpace Y)
        (hY : MeasurableSingletonClass Y) (_ : Nonempty Y),
      letI := hY
      ∃ (D : Measure X) (_ : IsProbabilityMeasure D)
          (H : Set {f : X → Y // Measurable f}) (_ : Nonempty (BorelConcept H)) (r : ℕ → ℕ),
        IidAsymptoticSeparation D (fun f : BorelConcept H => f.val.val) r

theorem not_borelFixedMarginalSeparation_of_CH (hCH : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ¬ BorelFixedMarginalSeparation := by
  rintro ⟨X,Y,mX,mY,bsX,bsY,hY,nY,D,pD,H,nH,r,hSep⟩
  letI := mX
  letI := mY
  letI := bsX
  letI := bsY
  letI := hY
  letI := nY
  letI := pD
  letI := nH
  obtain ⟨n,hn⟩ := (hSep (1/4) (by norm_num)).exists
  exact (not_lt_of_ge (iid_iterated_deterministic_directSum_of_CH (H := H) hCH D (n+1) (r n)).1) hn

theorem borelFixedMarginalSeparation_of_lebesgueUnitGap (a : Weights)
    (hGap : nullIdealUniformity lebesgueUnit < nullIdealCovering lebesgueUnit) :
    BorelFixedMarginalSeparation := by
  obtain ⟨T,hT⟩ := circleAsymptoticSeparation_of_lebesgueUnitGap a hGap
  refine ⟨Input,Label,inferInstance,inferInstance,standardBorel_input,standardBorel_label,
    inferInstance,inferInstance,inputLaw a,inferInstance,circleBorelClass T,
    ⟨circleBorelClassEquiv T (.inr 0)⟩,(fun n => n+1),?_⟩
  intro ε hε
  filter_upwards [hT ε hε] with n hn
  let h (t : BorelConcept (circleBorelClass T)) := t.val.val
  let D := inputLaw a
  let P := productTestLaw a (n+1)
  let μ := Measure.pi (fun _ : Fin (n+1) => D)
  let μr := Measure.pi (fun _ : Fin (n+1) => P)
  let e := circleBorelClassEquiv T
  let er : (Fin (n+1) → Target T) ≃ (Fin (n+1) → BorelConcept (circleBorelClass T)) :=
    Equiv.piCongrRight (fun _ => e)
  have hs : circleSingleIteratedRisk a T n =
      iidDeterministicIteratedRisk D h (n+1) :=
    deterministicIteratedRisk_target_surj μ D (splitTraining h) (splitTest h) e e.surjective
  have hp : circleProductIteratedRisk a T (n+1) n =
      iidDeterministicIteratedProductRisk D h (n+1) (n+1) :=
    deterministicIteratedRisk_target_surj μr P (splitTraining (productConcept (n+1) h))
      (splitTest (productConcept (n+1) h)) er er.surjective
  simpa only [hp,hs] using hn

end
end LeanPapers.DirectSums.Risk
