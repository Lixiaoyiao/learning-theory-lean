import A4NamedRepeatedMapProbability
import A4CHTrainingRecordCompletedMeasure

/-! The finite product of the actual training-record bijections
preserves the completed iid probability in both directions. -/

open A4Borel Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem NamedIidProductSeries.completed_preimage_measure
    {G D : B} {X Y σ τ gx nx gy ny f U : bSet B}
    {μ : NamedProbabilityCutReading G X σ gx nx} {ν : NamedProbabilityCutReading G Y τ gy ny}
    (P : NamedIidProductSeries μ) (Q : NamedIidProductSeries ν)
    (hf : G ≤ bSet.is_function X Y f)
    (hPre : ∀ V : bSet B, G ⊓ (V ∈ᴮ τ) ≤ namedPreimage f X V ∈ᴮ σ)
    (hMass : ∀ V : bSet B, G ⊓ (V ∈ᴮ τ) ≤ μ.mass (namedPreimage f X V) =ᴮ ν.mass V)
    (r : ℕ) (hD : D ≤ G)
    (hU : D ≤ U ∈ᴮ namedCompletedFamily (namedIidCarrier r Y) (namedIidCylinderSigma r (namedIidCarrier r Y) τ)
      (namedBorelOuterNull (namedIidCarrier r Y) (namedIidCylinderSigma r (namedIidCarrier r Y) τ) (Q.reading r).mass)) :
    let S := namedIidCarrier r X
    let σr := namedIidCylinderSigma r S σ
    let V := namedPreimage (namedRepeatedMap X Y f r) S U
    (D ≤ V ∈ᴮ namedCompletedFamily S σr (namedBorelOuterNull S σr (P.reading r).mass)) ∧
      (D ≤ (P.reading r).completion.reading.mass V =ᴮ (Q.reading r).completion.reading.mass U) :=
  namedCompletedPreimage_measure (P.reading r) (Q.reading r) (namedRepeatedMap_is_function r hf)
    (fun _ V hE hV =>
      ⟨(le_inf hE hV).trans (namedRepeatedMap_preimage_borel hf hPre r V),
        (le_inf hE hV).trans (P.mass_preimage_eq Q hf hPre hMass r V)⟩) hD hU

open private recordMap_borelMass recordInverse_borelMass from A4CHTrainingRecordCompletedMeasure

variable {G D : B} {n : ℕ} {X σ g N U : bSet B}

theorem trainingProductRecordMap_completion
    (ν : NamedProbabilityCutReading G (namedIidCarrier n X) (namedIidCylinderSigma n (namedIidCarrier n X) σ) g N)
    (P : NamedIidProductSeries ν) (Q : NamedIidProductSeries (namedTrainingGraphReading ν))
    (r : ℕ) (hD : D ≤ G)
    (hU : let T := namedIidCarrier r (namedIidTrainingTuple X n)
          let τ := namedIidCylinderSigma r T (namedTrainingGraphBorel n X σ)
          D ≤ U ∈ᴮ namedCompletedFamily T τ (namedBorelOuterNull T τ (Q.reading r).mass)) :
    let S := namedIidCarrier r (namedIidCarrier n X)
    let σr := namedIidCylinderSigma r S (namedIidCylinderSigma n (namedIidCarrier n X) σ)
    let V := namedPreimage (namedTrainingProductRecordMap r n X) S U
    (D ≤ V ∈ᴮ namedCompletedFamily S σr (namedBorelOuterNull S σr (P.reading r).mass)) ∧
      (D ≤ (P.reading r).completion.reading.mass V =ᴮ (Q.reading r).completion.reading.mass U) :=
  P.completed_preimage_measure Q (le_top.trans (namedTrainingRecordMap_is_function n X))
    (fun _ => (recordMap_borelMass ν inf_le_left inf_le_right).1)
    (fun _ => (recordMap_borelMass ν inf_le_left inf_le_right).2) r hD hU

theorem trainingProductRecordInverse_completion
    (ν : NamedProbabilityCutReading G (namedIidCarrier n X) (namedIidCylinderSigma n (namedIidCarrier n X) σ) g N)
    (P : NamedIidProductSeries ν) (Q : NamedIidProductSeries (namedTrainingGraphReading ν))
    (r : ℕ) (hD : D ≤ G)
    (hU : let S := namedIidCarrier r (namedIidCarrier n X)
          let σr := namedIidCylinderSigma r S (namedIidCylinderSigma n (namedIidCarrier n X) σ)
          D ≤ U ∈ᴮ namedCompletedFamily S σr (namedBorelOuterNull S σr (P.reading r).mass)) :
    let T := namedIidCarrier r (namedIidTrainingTuple X n)
    let τ := namedIidCylinderSigma r T (namedTrainingGraphBorel n X σ)
    let V := namedPreimage (namedTrainingProductRecordInverse r n X) T U
    (D ≤ V ∈ᴮ namedCompletedFamily T τ (namedBorelOuterNull T τ (Q.reading r).mass)) ∧
      (D ≤ (Q.reading r).completion.reading.mass V =ᴮ (P.reading r).completion.reading.mass U) :=
  Q.completed_preimage_measure P (le_top.trans (namedTrainingRecordInverse_is_function n X))
    (fun _ => (recordInverse_borelMass ν inf_le_left inf_le_right).1)
    (fun _ => (recordInverse_borelMass ν inf_le_left inf_le_right).2) r hD hU

#print axioms trainingProductRecordMap_completion
#print axioms trainingProductRecordInverse_completion

end A4CH