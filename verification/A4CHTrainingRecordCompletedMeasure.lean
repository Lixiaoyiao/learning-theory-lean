import A4RiskCompletedMeasurePreimage
import A4CHNamedTrainingRecordPreimage

/-! Finite training records and their graph recoding carry the same
completed iid probability in both directions. -/

open A4BooleanReal A4Borel Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem inverseMap_preimage_preimage {G D : B} {X Y f g U : bSet B}
    (hF : G ≤ bSet.is_function X Y f) (hG : G ≤ bSet.is_function Y X g)
    (swap : ∀ x y : bSet B, (bSet.pair x y ∈ᴮ f) = (bSet.pair y x ∈ᴮ g))
    (hDG : D ≤ G) (hU : D ≤ U ⊆ᴮ X) :
    D ≤ namedPreimage f X (namedPreimage g Y U) =ᴮ U := by
  apply namedEvent_eq_of_mem
  intro x
  let E := D ⊓ (x ∈ᴮ X)
  have hED : E ≤ D := inf_le_left
  have hx : E ≤ x ∈ᴮ X := inf_le_right
  obtain ⟨y,hy,hxy⟩ := namedFunction_value_exists (hED.trans (hDG.trans hF)) hx
  have e₁ := namedPreimage_value_on (hED.trans (hDG.trans (hF.trans (inf_le_left.trans inf_le_left))))
    hx (U := namedPreimage g Y U) hxy
  have e₂ := namedPreimage_value_on (hED.trans (hDG.trans (hG.trans (inf_le_left.trans inf_le_left))))
    hy (U := U) (hxy.trans_eq (swap x y))
  let P := namedPreimage f X (namedPreimage g Y U)
  have hEP : D ⊓ (x ∈ᴮ P) ≤ E := le_inf inf_le_left
    (bSet.mem_of_mem_subset (namedPreimage_subset f X (namedPreimage g Y U)) inf_le_right)
  have hEU : D ⊓ (x ∈ᴮ U) ≤ E := le_inf inf_le_left
    (bSet.mem_of_mem_subset (inf_le_left.trans hU) inf_le_right)
  exact (le_antisymm (le_inf hEP inf_le_right) (le_inf (inf_le_left.trans hED) inf_le_right)).trans
    (e₁.trans (e₂.trans (le_antisymm (le_inf (inf_le_left.trans hED) inf_le_right) (le_inf hEU inf_le_right))))

private theorem recordMap_borelMass {G D : B} {n : ℕ} {X σ g N U : bSet B}
    (ν : NamedProbabilityCutReading G (namedIidCarrier n X) (namedIidCylinderSigma n (namedIidCarrier n X) σ) g N)
    (hDG : D ≤ G) (hU : D ≤ U ∈ᴮ namedTrainingGraphBorel n X σ) :
    (D ≤ namedPreimage (namedTrainingRecordMap n X) (namedIidCarrier n X) U ∈ᴮ
      namedIidCylinderSigma n (namedIidCarrier n X) σ) ∧
    (D ≤ ν.mass (namedPreimage (namedTrainingRecordMap n X) (namedIidCarrier n X) U) =ᴮ
      (namedTrainingGraphReading ν).mass U) := by
  have hP : D ≤ namedPreimage (namedTrainingRecordMap n X) (namedIidCarrier n X) U =ᴮ
      namedTrainingArrayPullback n X U := le_top.trans (namedTrainingRecordMap_preimage n X U)
  have hPB := (hU.trans_eq (namedTrainingGraphBorel_mem n X σ U)).trans inf_le_right
  exact ⟨bSet.mem_congr (bSet.bv_symm hP) bSet.bv_refl hPB,
    (le_inf hDG hP).trans (ν.finite.congr _ _)⟩

private theorem recordInverse_borelMass {G D : B} {n : ℕ} {X σ g N U : bSet B}
    (ν : NamedProbabilityCutReading G (namedIidCarrier n X) (namedIidCylinderSigma n (namedIidCarrier n X) σ) g N)
    (hDG : D ≤ G) (hU : D ≤ U ∈ᴮ namedIidCylinderSigma n (namedIidCarrier n X) σ) :
    (D ≤ namedPreimage (namedTrainingRecordInverse n X) (namedIidTrainingTuple X n) U ∈ᴮ
      namedTrainingGraphBorel n X σ) ∧
    (D ≤ (namedTrainingGraphReading ν).mass (namedPreimage (namedTrainingRecordInverse n X) (namedIidTrainingTuple X n) U) =ᴮ
      ν.mass U) := by
  let V := namedPreimage (namedTrainingRecordInverse n X) (namedIidTrainingTuple X n) U
  have hP : D ≤ namedPreimage (namedTrainingRecordMap n X) (namedIidCarrier n X) V =ᴮ U :=
    inverseMap_preimage_preimage (namedTrainingRecordMap_is_function n X) (namedTrainingRecordInverse_is_function n X)
      (namedTrainingRecordMap_inverse_lookup n X) le_top (sigmaEvent_subset (hDG.trans ν.finite.sigma) hU)
  have hE : D ≤ namedTrainingArrayPullback n X V =ᴮ U :=
    bSet.bv_trans (bSet.bv_symm (le_top.trans (namedTrainingRecordMap_preimage n X V))) hP
  refine ⟨?_, (le_inf hDG hE).trans (ν.finite.congr _ _)⟩
  rw [namedTrainingGraphBorel_mem]
  exact le_inf (bSet.bv_powerset_spec.mp (namedPreimage_subset _ _ _))
    (bSet.mem_congr (bSet.bv_symm hE) bSet.bv_refl hU)

theorem trainingRecordMap_completion {G D : B} {n : ℕ} {X σ g N U : bSet B}
    (ν : NamedProbabilityCutReading G (namedIidCarrier n X) (namedIidCylinderSigma n (namedIidCarrier n X) σ) g N)
    (hDG : D ≤ G)
    (hU : D ≤ U ∈ᴮ namedCompletedFamily (namedIidTrainingTuple X n) (namedTrainingGraphBorel n X σ)
      (namedBorelOuterNull (namedIidTrainingTuple X n) (namedTrainingGraphBorel n X σ) (namedTrainingGraphReading ν).mass)) :
    let V := namedPreimage (namedTrainingRecordMap n X) (namedIidCarrier n X) U
    let τ := namedIidCylinderSigma n (namedIidCarrier n X) σ
    (D ≤ V ∈ᴮ namedCompletedFamily (namedIidCarrier n X) τ (namedBorelOuterNull (namedIidCarrier n X) τ ν.mass)) ∧
    (D ≤ ν.completion.reading.mass V =ᴮ (namedTrainingGraphReading ν).completion.reading.mass U) :=
  namedCompletedPreimage_measure ν (namedTrainingGraphReading ν) (le_top.trans (namedTrainingRecordMap_is_function n X))
    (fun _ _ hE hQ => recordMap_borelMass ν hE hQ) hDG hU

theorem trainingRecordInverse_completion {G D : B} {n : ℕ} {X σ g N U : bSet B}
    (ν : NamedProbabilityCutReading G (namedIidCarrier n X) (namedIidCylinderSigma n (namedIidCarrier n X) σ) g N)
    (hDG : D ≤ G)
    (hU : D ≤ U ∈ᴮ namedCompletedFamily (namedIidCarrier n X) (namedIidCylinderSigma n (namedIidCarrier n X) σ)
      (namedBorelOuterNull (namedIidCarrier n X) (namedIidCylinderSigma n (namedIidCarrier n X) σ) ν.mass)) :
    let V := namedPreimage (namedTrainingRecordInverse n X) (namedIidTrainingTuple X n) U
    let τ := namedTrainingGraphBorel n X σ
    let μ := namedTrainingGraphReading ν
    (D ≤ V ∈ᴮ namedCompletedFamily (namedIidTrainingTuple X n) τ
      (namedBorelOuterNull (namedIidTrainingTuple X n) τ μ.mass)) ∧
    (D ≤ μ.completion.reading.mass V =ᴮ ν.completion.reading.mass U) :=
  namedCompletedPreimage_measure (namedTrainingGraphReading ν) ν
    (le_top.trans (namedTrainingRecordInverse_is_function n X))
    (fun _ _ hE hQ => recordInverse_borelMass ν hE hQ) hDG hU

#print axioms trainingRecordMap_completion
#print axioms trainingRecordInverse_completion
end A4CH
