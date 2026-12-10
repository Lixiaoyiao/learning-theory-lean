import A4CHCountableTranscriptGlobalMiss
import A4CHNamedMajorityHighMass
import A4CHAtomicBayesRows

/-! For countably many transcripts, the coherent Bayes majority
construction yields one actual rule with jointly measurable success
and an exact named success-probability bound. -/

open Lattice A4Borel A4CodedNull A4SectionRisk A4BooleanReal
open scoped Flypitch bSet

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem namedTranscriptHighGraph_sections_sigma {Γ : B} (d : ModelRiskCutNames B)
    (t H : OmegaScoreIndex B → bSet B) (a σ : bSet B)
    (hS : Γ ≤ sigmaFamilyValue (transcriptJoint d) σ)
    (hH : ∀ i, Γ ≤ H i ∈ᴮ σ)
    (hObs : ∀ i, Γ ≤ namedTranscriptObservedRow d (t i) a (transcriptJoint d) ∈ᴮ σ) :
    Γ ≤ ⨅ j : bSet B, (j ∈ᴮ omegaOne) ⟹
      (namedRelationSection (transcriptJoint d) (namedTranscriptHighGraph d t H a) j ∈ᴮ σ) := by
  let X := transcriptJoint d
  let R := namedTranscriptHighGraph d t H a
  apply omegaOne_forall_of_checked (fun j => namedRelationSection X R j ∈ᴮ σ)
  · intro j k
    apply bSet.mem_congr _ bSet.bv_refl inf_le_right
    have step (j k : bSet B) (h : (j =ᴮ k) ⊓ (namedRelationSection X R j ∈ᴮ σ) ≤ j =ᴮ k) :
        (j =ᴮ k) ⊓ (namedRelationSection X R j ∈ᴮ σ) ≤ namedRelationSection X R j ⊆ᴮ namedRelationSection X R k := by
      apply namedEvent_subset_of_mem
      intro z
      rw [namedRelationSection_mem,namedRelationSection_mem]
      exact le_inf (inf_le_right.trans inf_le_left)
        (bSet.mem_congr (bSet.pair_congr (inf_le_left.trans h) bSet.bv_refl) bSet.bv_refl
          (inf_le_right.trans inf_le_right))
    apply bSet.subset_ext (step j k inf_le_left)
    apply namedEvent_subset_of_mem
    intro z
    rw [namedRelationSection_mem,namedRelationSection_mem]
    exact le_inf (inf_le_right.trans inf_le_left)
      (bSet.mem_congr (bSet.pair_congr (bSet.bv_symm (inf_le_left.trans inf_le_left)) bSet.bv_refl)
        bSet.bv_refl (inf_le_right.trans inf_le_right))
  · intro i
    let F := namedEventIntersection (H i) (namedTranscriptObservedRow d (t i) a X)
    have hF := namedEventIntersection_sigma hS (hH i) (hObs i)
    have he : Γ ≤ namedRelationSection X R ((omegaOne : bSet B).func i) =ᴮ F := by
      apply namedSet_eq_of_pointwise_iff
      intro z
      rw [namedRelationSection_mem,show (bSet.pair ((omegaOne : bSet B).func i) z ∈ᴮ R) = _ from
        namedTranscriptHighGraph_lookup d t H a z i,
        show (z ∈ᴮ F) = _ from namedEventIntersection_mem ..,namedTranscriptObservedRow_mem]
      ac_rfl
    exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl hF

private theorem transcriptProbabilityGraph_on {Γ Δ : B} {X σ graph nulls : bSet B}
    (g : NamedProbabilityCutGraph Γ X σ graph nulls) (h : Δ ≤ Γ) :
    NamedProbabilityCutGraph Δ X σ graph nulls :=
  ⟨h.trans g.sigma,h.trans g.function,h.trans g.ambient,h.trans g.zero,h.trans g.one,
    fun U m => (inf_le_inf_right _ h).trans (g.bounds U m),
    fun D U V p q r hD => g.disjointAdd D U V p q r (hD.trans h),
    fun D E r p hD => g.countableAdd D E r p (hD.trans h),
    fun U m => (inf_le_inf_right _ h).trans (g.null_iff U m)⟩

set_option maxHeartbeats 1700000 in
theorem exists_namedCountableTranscriptBayesRule {Γ : B} (d : ModelRiskCutNames B)
    {σ graph nulls : bSet B} {a : ℚ} {t : OmegaScoreIndex B → bSet B}
    (g : NamedProbabilityCutGraph Γ (transcriptJoint d) σ graph nulls)
    (ρ : NamedProbabilityCutReading Γ (transcriptJoint d) σ graph nulls)
    (P : NamedBayesScorePackage ρ d.obsGraph d.labelGraph t a)
    (default : bSet B) (hd : Γ ≤ default ∈ᴮ d.labelCarrier)
    (hObs : Γ ≤ bSet.is_func' (bSet.prod d.targets (transcriptJoint d)) d.obsCarrier d.obsGraph)
    (hLab : Γ ≤ bSet.is_func' (bSet.prod d.targets (transcriptJoint d)) d.labelCarrier d.labelGraph)
    (hN : Γ ≤ sigmaIdealClosureValue nulls)
    (hCount : Γ ≤ bSet.injects_into d.obsCarrier bSet.omega) (hTarget : ∀ i, Γ ≤ t i ∈ᴮ d.targets)
    (hObsMeas : ∀ i a, Γ ⊓ (a ∈ᴮ d.obsCarrier) ≤ namedTranscriptObservedRow d (t i) a (transcriptJoint d) ∈ᴮ σ)
    (hLabelMeas : Γ ≤ ⨅ i : bSet B, (i ∈ᴮ omegaOne) ⟹ ⨅ j : bSet B, (j ∈ᴮ omegaOne) ⟹
      (namedAtomicAgreement (transcriptJoint d) d.labelCarrier (namedTranscriptLabelGraph d t) i j ∈ᴮ σ))
    (hDefaultMeas : Γ ≤ ⨅ i : bSet B, (i ∈ᴮ omegaOne) ⟹
      (namedAtomicDefaultAgreement (transcriptJoint d) (namedTranscriptLabelGraph d t) i default ∈ᴮ σ)) :
    ∃ rule : bSet B, (Γ ≤ bSet.is_function (modelDecisionDomain d) d.labelCarrier rule) ∧
      ∀ i, (Γ ≤ namedJointModelSuccess d rule (t i) ∈ᴮ σ) ∧
        Γ ≤ checkedCut (1-2*(1-a)) ⊆ᴮ ρ.mass (namedJointModelSuccess d rule (t i)) := by
  let X := transcriptJoint d
  let H (i : OmegaScoreIndex B) := (P.score.layers i).support
  have hH (i : OmegaScoreIndex B) : Γ ≤ H i ∈ᴮ σ :=
    (P.score.layers i).support_measurable ρ.finite.sigma
  have hN0 : Γ ≤ (∅ : bSet B) ∈ᴮ nulls :=
    (le_inf (le_inf le_rfl ρ.finite.empty_mem) ρ.finite.empty).trans (le_bihimp_iff.mp (ρ.null_iff _)).2
  have hEach (b : bSet B) : Γ ⊓ (b ∈ᴮ d.obsCarrier) ≤
      ⨆ f : bSet B, (f ∈ᴮ bSet.functions X d.labelCarrier) ⊓ namedTranscriptRuleGuarantee d t H σ nulls b f := by
    let D := Γ ⊓ (b ∈ᴮ d.obsCarrier)
    have hDG : D ≤ Γ := inf_le_left
    have hSec := namedTranscriptHighGraph_sections_sigma d t H b σ (hDG.trans ρ.finite.sigma)
      (fun i => hDG.trans (hH i)) (fun i => hObsMeas i b)
    obtain ⟨f,hf,ht⟩ := namedJointTranscript_rule_exists d t H b default (transcriptProbabilityGraph_on g hDG) (ρ.on hDG)
      (fun i => hDG.trans (hTarget i)) (hDG.trans hLab) (hDG.trans hN) hSec (hDG.trans hd)
      (hDG.trans hLabelMeas) (hDG.trans hDefaultMeas)
      (hDG.trans (namedTranscriptConflict_null d P b (hLab.trans inf_le_left) hN))
    exact le_iSup_of_le f (le_inf (bSet.mem_functions_iff.mpr hf) (le_iInf fun i => le_inf (ht i).1 (ht i).2))
  obtain ⟨T,hTable,hRead,hFn,hModel⟩ := exists_namedTranscriptTable_jointSuccess d t H σ nulls ρ.finite.sigma
    hCount hObsMeas hEach
  let rule := namedTranscriptTableLift d T
  refine ⟨rule,hFn,fun i => ⟨hModel i,?_⟩⟩
  let U := namedJointModelSuccess d rule (t i)
  let F := namedRelativeComplement (H i) U
  have hF : Γ ≤ F ∈ᴮ σ := namedEventDifference_sigma ρ.finite.sigma (hH i) (hModel i)
  have hN : Γ ≤ F ∈ᴮ nulls :=
    namedTranscriptTable_globalMissNull d t H σ nulls T ρ.finite.sigma hCount hN hN0 hObs hTarget hH hTable hRead i
  have hF0 : Γ ≤ ρ.mass F =ᴮ checkedCut 0 := (le_inf (le_inf le_rfl hF) hN).trans (le_bihimp_iff.mp (ρ.null_iff F)).1
  let Low := namedRelativeComplement X (H i)
  have hLow := namedRelativeComplement_sigma ρ.finite.sigma (hH i)
  have hUnion := namedEventDifference_union_of_subset (sigmaEvent_subset ρ.finite.sigma (hH i))
  have hAdd : Γ ≤ addCut (ρ.mass Low) (ρ.mass (H i)) =ᴮ checkedCut 1 :=
    bSet.bv_trans ((le_inf (le_inf le_rfl (le_inf hLow (hH i))) (namedEventDifference_disjoint Γ X (H i))).trans
      (ρ.finite.disjointAdd Low (H i))) (bSet.bv_trans ((le_inf le_rfl hUnion).trans (ρ.finite.congr _ _)) ρ.one)
  have hBound := successCut_of_failureUpper ((le_inf le_rfl (hH i)).trans (ρ.finite.typed _)) hAdd (P.failure i)
  exact bSet.subset_trans' hBound (ρ.finite.mono_ae (hH i) (hModel i) hF hF0 bSet.subset_self)

#print axioms exists_namedCountableTranscriptBayesRule
end A4CH
