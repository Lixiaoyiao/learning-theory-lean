import A4NamedCircleTrainingRecognition
import A4NamedCircleProductProbabilityData

/-! The actual rectangular observation graph supplies the shared-prefix
decoder's labeled columns. -/

open LeanPapers.DirectSums.Risk A4RationalCovers Lattice
open scoped bSet Flypitch

noncomputable section

namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

/-- On the good event, the shared-prefix computation recovers the entire
true target tuple from the records in the actual product observation graph. -/
theorem namedProductPrefix_recovery {I : Type} (T orderRel : Name I) (r n : ℕ)
    (records : Fin r → NamedCircleRecords I n) (kind : Fin r → Bool) (target test : Fin r → Name I)
    (fallback : Name I) {Γ : B I}
    (hTargets : ∀ i, Γ ≤ circleTargetName (kind i) (target i) ∈ᴮ markedCircleTargetCarrier T)
    (hTargetPoints : ∀ i, Γ ≤ target i ∈ᴮ circleParamSpace I)
    (hTest : ∀ i, Γ ≤ test i ∈ᴮ markedCircleInputCarrier I)
    (hInputs : ∀ i j, Γ ≤ (records i j).inputName ∈ᴮ markedCircleInputCarrier I)
    (hLabels : ∀ i j, Γ ≤ (records i j).outputName ∈ᴮ markedCircleLabelCarrier I)
    (hObs : Γ ≤ bSet.pair (bSet.pair (circleTupleName r (fun i => circleTargetName (kind i) (target i)))
      (bSet.pair (circleTupleName r (fun i => circleTupleName n (fun j => (records i j).inputName)))
        (circleTupleName r test)))
      (circleTupleName r (fun i => circleTupleName n (fun j => (records i j).outputName))) ∈ᴮ markedCircleProductObservationGraph T r n)
    (hAvailable : let o := fun i => namedCircleSignalOfRecords (records i) fallback
      ∀ i, Γ ≤ (o i).recognized ⊔ (o i).recorded)
    (hConst : let o := fun i => namedCircleSignalOfRecords (records i) fallback
      ∀ i, kind i = true → Γ ≤ sharedPrefixHit orderRel o (target i))
    (hTrans : let o := fun i => namedCircleSignalOfRecords (records i) fallback
      ∀ i, kind i = false → Γ ⊓ (o i).recorded ≤ (truePrefixHit orderRel kind target (o i).outputPoint)ᶜ) :
    let o := fun i => namedCircleSignalOfRecords (records i) fallback
    Γ ≤ circleTupleName r (fun i => prefixRecoveredTarget orderRel o i fallback) =ᴮ
      circleTupleName r (fun i => circleTargetName (kind i) (target i)) := by
  let s := fun i => circleTupleName n (fun j => (records i j).inputName)
  let a := fun i => circleTupleName n (fun j => (records i j).outputName)
  let t := fun i => circleTargetName (kind i) (target i)
  have hs : ∀ i, Γ ≤ s i ∈ᴮ markedCircleIIDCarrier I n :=
    fun i => circleTupleName_mem (markedCircleInputCarrier I) n _ (hInputs i)
  have ha : ∀ i, Γ ≤ a i ∈ᴮ circleTupleCarrier (markedCircleLabelCarrier I) n :=
    fun i => circleTupleName_mem (markedCircleLabelCarrier I) n _ (hLabels i)
  have hRows := (le_inf (le_refl Γ) hObs).trans_eq
    (markedCircleProductObservationGraph_rows T r n t s test a hTargets hs hTest ha)
  have hFit (i : Fin r) : (namedCircleSignalOfRecords (records i) fallback).Fits Γ (kind i) (target i) := by
    have hPoint (j : Fin n) : Γ ≤ (records i j).inputPoint ∈ᴮ circleParamSpace I :=
      bSet.mem_right_of_prod_mem (hInputs i j)
    exact namedCircleSignalOfRecords_fits
      (namedRecordsFit_of_observation T n (records i) (kind i) (target i) (test i)
        (hTargets i) (hTargetPoints i) hPoint ((hRows.trans inf_le_right).trans (iInf_le _ i))) fallback
  exact circleTupleName_congr r _ _ (fun i => prefixRecoveredTarget_eq orderRel _ kind target i fallback
    hFit (hAvailable i) (hConst i) (hTrans i))

#print axioms namedProductPrefix_recovery

end A4MarkedCircle
