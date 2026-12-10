import A4CHCountableTranscriptTableSuccess
import A4CHAtomicFibreTableCoverage

/-! Choose the global actual transcript table and certify its joint
success, retaining the local null high-score guarantees. -/

open Lattice A4Borel A4CodedNull A4SectionRisk
open scoped Flypitch bSet

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def namedTranscriptRuleGuarantee (d : ModelRiskCutNames B) (t H : OmegaScoreIndex B → bSet B)
    (σ N a f : bSet B) : B :=
  ⨅ i, ((namedTranscriptRuleSuccess d (t i) f ∈ᴮ σ) ⊓
    (namedRelativeComplement (namedTranscriptObservedRow d (t i) a (H i)) (namedTranscriptRuleSuccess d (t i) f) ∈ᴮ N))

private theorem transcriptRuleSuccess_congr {Γ : B} (d : ModelRiskCutNames B) (t : bSet B) {f g : bSet B}
    (he : Γ ≤ f =ᴮ g) : Γ ≤ namedTranscriptRuleSuccess d t f =ᴮ namedTranscriptRuleSuccess d t g := by
  have step (f g : bSet B) (he : Γ ≤ f =ᴮ g) :
      Γ ≤ namedTranscriptRuleSuccess d t f ⊆ᴮ namedTranscriptRuleSuccess d t g := by
    apply namedEvent_subset_of_mem
    intro z
    rw [namedTranscriptRuleSuccess_mem,namedTranscriptRuleSuccess_mem]
    apply le_inf (inf_le_right.trans inf_le_left)
    rw [← inf_assoc,inf_iSup_eq']
    apply iSup_le
    intro y
    apply le_iSup_of_le y
    exact le_inf (inf_le_right.trans inf_le_left) (le_inf (inf_le_right.trans (inf_le_right.trans inf_le_left))
      (bSet.mem_congr bSet.bv_refl (inf_le_left.trans (inf_le_left.trans he))
        (inf_le_right.trans (inf_le_right.trans inf_le_right))))
  exact bSet.subset_ext (step f g he) (step g f (bSet.bv_symm he))

private theorem transcriptObservedRow_congr {Γ : B} (d : ModelRiskCutNames B) (t H : bSet B) {a b : bSet B}
    (he : Γ ≤ a =ᴮ b) : Γ ≤ namedTranscriptObservedRow d t a H =ᴮ namedTranscriptObservedRow d t b H := by
  have step (a b : bSet B) (he : Γ ≤ a =ᴮ b) :
      Γ ≤ namedTranscriptObservedRow d t a H ⊆ᴮ namedTranscriptObservedRow d t b H := by
    apply namedEvent_subset_of_mem
    intro z
    rw [namedTranscriptObservedRow_mem,namedTranscriptObservedRow_mem]
    exact le_inf (inf_le_right.trans inf_le_left) (le_inf (inf_le_right.trans (inf_le_right.trans inf_le_left))
      (bSet.mem_congr (bSet.pair_congr bSet.bv_refl (inf_le_left.trans he)) bSet.bv_refl
        (inf_le_right.trans (inf_le_right.trans inf_le_right))))
  exact bSet.subset_ext (step a b he) (step b a (bSet.bv_symm he))

private theorem transcriptRelativeComplement_left_congr {Γ : B} (F : bSet B) {A C : bSet B}
    (he : Γ ≤ A =ᴮ C) : Γ ≤ namedRelativeComplement A F =ᴮ namedRelativeComplement C F := by
  have step (A C : bSet B) (he : Γ ≤ A =ᴮ C) :
      Γ ≤ namedRelativeComplement A F ⊆ᴮ namedRelativeComplement C F := by
    apply namedEvent_subset_of_mem
    intro z
    rw [namedRelativeComplement_mem,namedRelativeComplement_mem]
    exact le_inf (bSet.mem_congr bSet.bv_refl (inf_le_left.trans he) (inf_le_right.trans inf_le_left))
      (inf_le_right.trans inf_le_right)
  exact bSet.subset_ext (step A C he) (step C A (bSet.bv_symm he))

theorem exists_namedTranscriptTable_jointSuccess {Γ : B} (d : ModelRiskCutNames B)
    (t H : OmegaScoreIndex B → bSet B) (σ N : bSet B)
    (hS : Γ ≤ sigmaFamilyValue (transcriptJoint d) σ) (hCount : Γ ≤ bSet.injects_into d.obsCarrier bSet.omega)
    (hObs : ∀ i a, Γ ⊓ (a ∈ᴮ d.obsCarrier) ≤ namedTranscriptObservedRow d (t i) a (transcriptJoint d) ∈ᴮ σ)
    (hEach : ∀ a, Γ ⊓ (a ∈ᴮ d.obsCarrier) ≤
      ⨆ f : bSet B, (f ∈ᴮ bSet.functions (transcriptJoint d) d.labelCarrier) ⊓ namedTranscriptRuleGuarantee d t H σ N a f) :
    ∃ T : bSet B, (Γ ≤ bSet.is_function d.obsCarrier (bSet.functions (transcriptJoint d) d.labelCarrier) T) ∧
      (∀ a f, Γ ⊓ (bSet.pair a f ∈ᴮ T) ≤ namedTranscriptRuleGuarantee d t H σ N a f) ∧
      let rule := namedTranscriptTableLift d T
      (Γ ≤ bSet.is_function (modelDecisionDomain d) d.labelCarrier rule) ∧
      ∀ i, Γ ≤ namedJointModelSuccess d rule (t i) ∈ᴮ σ := by
  let P := namedTranscriptRuleGuarantee d t H σ N
  have hPX (f : bSet B) : bSet.B_ext (fun a => P a f) := by
    intro a b
    apply le_iInf
    intro i
    let D := (a =ᴮ b) ⊓ P a f
    have h : D ≤ (namedTranscriptRuleSuccess d (t i) f ∈ᴮ σ) ⊓
      (namedRelativeComplement (namedTranscriptObservedRow d (t i) a (H i)) (namedTranscriptRuleSuccess d (t i) f) ∈ᴮ N) :=
      inf_le_right.trans (iInf_le _ i)
    exact le_inf (h.trans inf_le_left) (bSet.mem_congr
      (transcriptRelativeComplement_left_congr _ (transcriptObservedRow_congr d (t i) (H i)
        (show D ≤ a =ᴮ b from inf_le_left))) bSet.bv_refl (h.trans inf_le_right))
  have hPY (a : bSet B) : bSet.B_ext (P a) := by
    intro f g
    apply le_iInf
    intro i
    let D := (f =ᴮ g) ⊓ P a f
    have h : D ≤ (namedTranscriptRuleSuccess d (t i) f ∈ᴮ σ) ⊓
      (namedRelativeComplement (namedTranscriptObservedRow d (t i) a (H i)) (namedTranscriptRuleSuccess d (t i) f) ∈ᴮ N) :=
      inf_le_right.trans (iInf_le _ i)
    have he := transcriptRuleSuccess_congr d (t i) (show D ≤ f =ᴮ g from inf_le_left)
    exact le_inf (bSet.mem_congr he bSet.bv_refl (h.trans inf_le_left))
      (bSet.mem_congr (namedRelativeComplement_right_congr _ he) bSet.bv_refl (h.trans inf_le_right))
  obtain ⟨T,hT,hSpec⟩ := exists_namedFunctionalChoice P hPX hPY (le_iInf fun a => deduction.mp (hEach a))
  have hRead (a f : bSet B) : Γ ⊓ (bSet.pair a f ∈ᴮ T) ≤ P a f :=
    (le_inf (inf_le_left.trans ((hSpec.trans (iInf_le _ a)).trans (iInf_le _ f))) inf_le_right).trans bv_imp_elim
  exact ⟨T,hT,hRead,namedTranscriptTableLift_is_function d T hT,fun i =>
    namedTranscriptTable_jointSuccess_sigma d T (t i) σ hT hS hCount (hObs i) (fun a f =>
      ((hRead a f).trans (iInf_le _ i)).trans inf_le_left)⟩

#print axioms exists_namedTranscriptTable_jointSuccess
end A4CH
