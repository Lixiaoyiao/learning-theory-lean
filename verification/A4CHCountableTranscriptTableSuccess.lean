import A4CHCountableTranscriptTableLift

/-! Each joint success piece of the actual lifted classifier agrees
with the chosen per-transcript classifier on the observed row. -/

open Lattice A4Borel A4SectionRisk
open scoped Flypitch bSet

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedTranscriptTable_successPiece_eq {Γ : B} (d : ModelRiskCutNames B) (T t a f : bSet B)
    (hT : Γ ≤ bSet.is_func T) (ha : Γ ≤ a ∈ᴮ d.obsCarrier) (hF : Γ ≤ bSet.pair a f ∈ᴮ T) :
    Γ ≤ namedRelationSection (transcriptJoint d) (namedJointSuccessByTranscript d (namedTranscriptTableLift d T) t) a =ᴮ
      namedEventIntersection (namedTranscriptObservedRow d t a (transcriptJoint d)) (namedTranscriptRuleSuccess d t f) := by
  let G := namedTranscriptTableLift d T
  let U := namedRelationSection (transcriptJoint d) (namedJointSuccessByTranscript d G t) a
  let W := namedEventIntersection (namedTranscriptObservedRow d t a (transcriptJoint d)) (namedTranscriptRuleSuccess d t f)
  apply namedSet_eq_of_pointwise_iff
  intro z
  rw [show (z ∈ᴮ U) = _ from namedRelationSection_mem ..,namedJointSuccessByTranscript_pair,
    show (z ∈ᴮ W) = _ from namedEventIntersection_mem ..,namedTranscriptObservedRow_mem,namedTranscriptRuleSuccess_mem]
  let g := z ∈ᴮ transcriptJoint d
  let o := transcriptFibreObs d t z a
  let q := bSet.pair z a
  let K (y : bSet B) := (y ∈ᴮ d.labelCarrier) ⊓ ((o ⊓ transcriptFibreLabel d t z y) ⊓ (bSet.pair q y ∈ᴮ G))
  let L (y : bSet B) := (y ∈ᴮ d.labelCarrier) ⊓ (transcriptFibreLabel d t z y ⊓ (bSet.pair z y ∈ᴮ f))
  unfold transcriptDecisionSuccess
  change Γ ⊓ (g ⊓ (((a ∈ᴮ d.obsCarrier) ⊓ g) ⊓ ⨆ y, K y)) =
    Γ ⊓ ((g ⊓ (g ⊓ o)) ⊓ (g ⊓ ⨆ y, L y))
  simp only [inf_iSup_eq']
  apply iSup_congr
  intro y
  let D := Γ ⊓ (g ⊓ (((a ∈ᴮ d.obsCarrier) ⊓ g) ⊓ K y))
  let E := Γ ⊓ ((g ⊓ (g ⊓ o)) ⊓ (g ⊓ L y))
  have hDE : D ≤ E := by
    have hg : D ≤ g := inf_le_right.trans inf_le_left
    have hK : D ≤ K y := inf_le_right.trans (inf_le_right.trans inf_le_right)
    have hy : D ≤ y ∈ᴮ d.labelCarrier := hK.trans inf_le_left
    have hY := (hK.trans (inf_le_right.trans inf_le_right))
    have hq : D ≤ q ∈ᴮ modelDecisionDomain d := bSet.prod_mem hg (inf_le_left.trans ha)
    have hh := ((le_inf le_rfl hY).trans_eq
      (namedTranscriptTableLift_lookup d (inf_le_left.trans hT) bSet.bv_refl hq hy (inf_le_left.trans hF))).trans inf_le_right
    exact le_inf inf_le_left (le_inf (le_inf hg (le_inf hg (hK.trans (inf_le_right.trans (inf_le_left.trans inf_le_left)))))
      (le_inf hg (le_inf hy (le_inf (hK.trans (inf_le_right.trans (inf_le_left.trans inf_le_right))) hh))))
  have hED : E ≤ D := by
    have hg : E ≤ g := inf_le_right.trans (inf_le_right.trans inf_le_left)
    have ho : E ≤ o := inf_le_right.trans (inf_le_left.trans (inf_le_right.trans inf_le_right))
    have hL : E ≤ L y := inf_le_right.trans (inf_le_right.trans inf_le_right)
    have hy : E ≤ y ∈ᴮ d.labelCarrier := hL.trans inf_le_left
    have hq : E ≤ q ∈ᴮ modelDecisionDomain d := bSet.prod_mem hg (inf_le_left.trans ha)
    have hh := ((le_inf le_rfl (hL.trans (inf_le_right.trans inf_le_right))).trans_eq
      (namedTranscriptTableLift_lookup d (inf_le_left.trans hT) bSet.bv_refl hq hy (inf_le_left.trans hF)).symm).trans inf_le_right
    exact le_inf inf_le_left (le_inf hg (le_inf (le_inf (inf_le_left.trans ha) hg)
      (le_inf hy (le_inf (le_inf ho (hL.trans (inf_le_right.trans inf_le_left))) hh))))
  exact le_antisymm hDE hED

theorem namedTranscriptTable_jointSuccess_sigma {Γ : B} (d : ModelRiskCutNames B) (T t σ : bSet B)
    (hT : Γ ≤ bSet.is_function d.obsCarrier (bSet.functions (transcriptJoint d) d.labelCarrier) T)
    (hSigma : Γ ≤ sigmaFamilyValue (transcriptJoint d) σ) (hCount : Γ ≤ bSet.injects_into d.obsCarrier bSet.omega)
    (hObs : ∀ a, Γ ⊓ (a ∈ᴮ d.obsCarrier) ≤ namedTranscriptObservedRow d t a (transcriptJoint d) ∈ᴮ σ)
    (hRead : ∀ a f, Γ ⊓ (bSet.pair a f ∈ᴮ T) ≤ namedTranscriptRuleSuccess d t f ∈ᴮ σ) :
    Γ ≤ namedJointModelSuccess d (namedTranscriptTableLift d T) t ∈ᴮ σ := by
  apply namedJointModelSuccess_sigma_of_countable_transcripts d _ _ σ hSigma hCount
  apply le_iInf
  intro a
  rw [← deduction]
  let D := Γ ⊓ (a ∈ᴮ d.obsCarrier)
  obtain ⟨f,_,hf⟩ := namedTranscriptTable_lookup d (inf_le_left.trans (hT.trans inf_le_left) : D ≤ _) inf_le_right
  have he := namedTranscriptTable_successPiece_eq d T t a f (inf_le_left.trans (hT.trans (inf_le_left.trans inf_le_left))
    : D ≤ _) inf_le_right hf
  exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl
    (namedEventIntersection_sigma (inf_le_left.trans hSigma) (hObs a) ((le_inf inf_le_left hf).trans (hRead a f)))

#print axioms namedTranscriptTable_jointSuccess_sigma
end A4CH
