import A4CHCountableTranscriptJointSelector
import A4CHNamedJointSuccessAdmissibility

/-! Test success for countably many observed transcripts is a single
named measurable joint event whenever the transcript pieces are
measurable. The decomposition uses the literal decision graph. -/

open Lattice A4Borel A4CodedNull A4SectionRisk
open scoped Flypitch bSet

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def transcriptDecisionSuccess (d : ModelRiskCutNames B) (rule t a z : bSet B) : B :=
  ⨆ y : bSet B, (y ∈ᴮ d.labelCarrier) ⊓
    ((transcriptFibreObs d t z a ⊓ transcriptFibreLabel d t z y) ⊓
      (bSet.pair (bSet.pair z a) y ∈ᴮ rule))

def namedJointSuccessByTranscript (d : ModelRiskCutNames B) (rule t : bSet B) : bSet B :=
  namedPairRelation d.obsCarrier (transcriptJoint d) (transcriptDecisionSuccess d rule t)

theorem namedJointSuccessByTranscript_pair (d : ModelRiskCutNames B) (rule t a z : bSet B) :
    (bSet.pair a z ∈ᴮ namedJointSuccessByTranscript d rule t) =
      ((a ∈ᴮ d.obsCarrier) ⊓ (z ∈ᴮ transcriptJoint d)) ⊓ transcriptDecisionSuccess d rule t a z := by
  apply namedPairRelation_mem
  · intro w
    unfold transcriptDecisionSuccess
    exact bSet.B_ext_iSup (h := fun y => bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_inf
      (bSet.B_ext_inf bSet.B_ext_pair_mem_right bSet.B_ext_const)
      (bSet.B_ext_term (fun k => bSet.pair k y ∈ᴮ rule) (bSet.pair w) bSet.B_ext_pair_mem_left
        (fun h => bSet.pair_congr bSet.bv_refl h))))
  · intro a
    unfold transcriptDecisionSuccess
    have hgraph (G y : bSet B) : bSet.B_ext (fun z => bSet.pair (bSet.pair t z) y ∈ᴮ G) :=
      bSet.B_ext_term (fun k => bSet.pair k y ∈ᴮ G) (bSet.pair t) bSet.B_ext_pair_mem_left
        (fun h => bSet.pair_congr bSet.bv_refl h)
    exact bSet.B_ext_iSup (h := fun y => bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_inf
      (bSet.B_ext_inf (hgraph _ _) (hgraph _ _))
      (bSet.B_ext_term (fun k => bSet.pair k y ∈ᴮ rule) (fun z => bSet.pair z a) bSet.B_ext_pair_mem_left
        (fun h => bSet.pair_congr h bSet.bv_refl))))

private theorem namedJointSuccessByTranscript_at_pair {Γ : B} (d : ModelRiskCutNames B) (rule t s x : bSet B)
    (hs : Γ ≤ s ∈ᴮ d.training) (hx : Γ ≤ x ∈ᴮ d.testing) :
    Γ ⊓ (bSet.pair s x ∈ᴮ namedJointModelSuccess d rule t) =
      Γ ⊓ (bSet.pair s x ∈ᴮ namedBadUnion (transcriptJoint d) d.obsCarrier (namedJointSuccessByTranscript d rule t)) := by
  let z := bSet.pair s x
  have hz : Γ ≤ z ∈ᴮ transcriptJoint d := bSet.prod_mem hs hx
  rw [namedJointModelSuccess_pair,namedBadUnion_mem,
    ← inf_assoc Γ ((s ∈ᴮ d.training) ⊓ (x ∈ᴮ d.testing)) _,
    ← inf_assoc Γ (z ∈ᴮ transcriptJoint d) _,inf_eq_left.mpr (le_inf hs hx),inf_eq_left.mpr hz]
  change Γ ⊓ (⨆ a : bSet B, (a ∈ᴮ d.obsCarrier) ⊓ transcriptDecisionSuccess d rule t a z) =
      Γ ⊓ ⨆ a : bSet B, (a ∈ᴮ d.obsCarrier) ⊓ (bSet.pair a z ∈ᴮ namedJointSuccessByTranscript d rule t)
  simp only [inf_iSup_eq']
  apply iSup_congr
  intro a
  rw [namedJointSuccessByTranscript_pair]
  apply le_antisymm
  · exact le_inf inf_le_left (le_inf (inf_le_right.trans inf_le_left)
      (le_inf (le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans hz)) (inf_le_right.trans inf_le_right)))
  · exact le_inf inf_le_left (le_inf (inf_le_right.trans inf_le_left)
      (inf_le_right.trans (inf_le_right.trans inf_le_right)))

theorem namedJointSuccess_eq_transcript_union {Γ : B} (d : ModelRiskCutNames B) (rule t : bSet B) :
    Γ ≤ namedJointModelSuccess d rule t =ᴮ
      namedBadUnion (transcriptJoint d) d.obsCarrier (namedJointSuccessByTranscript d rule t) := by
  let U := namedJointModelSuccess d rule t
  let W := namedBadUnion (transcriptJoint d) d.obsCarrier (namedJointSuccessByTranscript d rule t)
  have hU : Γ ≤ U ⊆ᴮ transcriptJoint d := bSet.subset.mk_subset
  have hW : Γ ≤ W ⊆ᴮ transcriptJoint d := by
    apply namedEvent_subset_of_mem
    intro z
    rw [namedBadUnion_mem]
    exact inf_le_right.trans inf_le_left
  have step (U W : bSet B) (hU : Γ ≤ U ⊆ᴮ transcriptJoint d)
      (ht : ∀ {D : B} (s x : bSet B), D ≤ s ∈ᴮ d.training → D ≤ x ∈ᴮ d.testing →
        D ⊓ (bSet.pair s x ∈ᴮ U) = D ⊓ (bSet.pair s x ∈ᴮ W)) : Γ ≤ U ⊆ᴮ W := by
    apply namedEvent_subset_of_mem
    intro z
    let D := Γ ⊓ (z ∈ᴮ U)
    have hz : D ≤ z ∈ᴮ transcriptJoint d := bSet.mem_of_mem_subset (inf_le_left.trans hU) inf_le_right
    obtain ⟨s,hs,x,hx,he⟩ := bSet.mem_prod_iff₂.mp hz
    have hu : D ≤ bSet.pair s x ∈ᴮ U := bSet.mem_congr he bSet.bv_refl inf_le_right
    have hw : D ≤ bSet.pair s x ∈ᴮ W := ((le_inf le_rfl hu).trans_eq (ht s x hs hx)).trans inf_le_right
    exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl hw
  exact bSet.subset_ext (step U W hU (fun s x hs hx => namedJointSuccessByTranscript_at_pair d rule t s x hs hx))
    (step W U hW (fun s x hs hx => (namedJointSuccessByTranscript_at_pair d rule t s x hs hx).symm))

theorem namedJointModelSuccess_sigma_of_countable_transcripts {Γ : B} (d : ModelRiskCutNames B)
    (rule t σ : bSet B) (hSigma : Γ ≤ sigmaFamilyValue (transcriptJoint d) σ)
    (hCount : Γ ≤ bSet.injects_into d.obsCarrier bSet.omega)
    (hPieces : Γ ≤ ⨅ a : bSet B, (a ∈ᴮ d.obsCarrier) ⟹
      (namedRelationSection (transcriptJoint d) (namedJointSuccessByTranscript d rule t) a ∈ᴮ σ)) :
    Γ ≤ namedJointModelSuccess d rule t ∈ᴮ σ :=
  bSet.mem_congr (bSet.bv_symm (namedJointSuccess_eq_transcript_union d rule t)) bSet.bv_refl
    (namedSectionUnion_sigma hSigma hCount hPieces)

#print axioms namedJointModelSuccess_sigma_of_countable_transcripts

end A4CH
