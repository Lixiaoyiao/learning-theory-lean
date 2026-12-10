import A4CHCountableTranscriptJointRows
import A4CHAtomicBayesRows
import A4CHAtomicFiberAdmissible
import A4CHNamedGraphAgreementBorel

/-! The transcript selector's label agreement and default tests are
the original labelled Borel events, including at mixed target indices. -/

open A4Borel A4SectionRisk Lattice
open scoped bSet Flypitch

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem namedJointLabelAgreement_indices_congr {Γ : B} (Z Y L : bSet B) {i i' j j' : bSet B}
    (hi : Γ ≤ i =ᴮ i') (hj : Γ ≤ j =ᴮ j') :
    Γ ≤ namedAtomicAgreement Z Y L i j =ᴮ namedAtomicAgreement Z Y L i' j' := by
  apply namedEvent_eq_of_mem
  intro z
  rw [namedAtomicAgreement_mem,namedAtomicAgreement_mem,← inf_assoc,← inf_assoc,inf_iSup_eq',inf_iSup_eq']
  apply iSup_congr
  intro y
  have step (u v u' v' : bSet B) (hu : Γ ≤ u =ᴮ u') (hv : Γ ≤ v =ᴮ v') :
      (Γ ⊓ (z ∈ᴮ Z)) ⊓ ((y ∈ᴮ Y) ⊓
        ((bSet.pair (bSet.pair u z) y ∈ᴮ L) ⊓ (bSet.pair (bSet.pair v z) y ∈ᴮ L))) ≤
      (Γ ⊓ (z ∈ᴮ Z)) ⊓ ((y ∈ᴮ Y) ⊓
        ((bSet.pair (bSet.pair u' z) y ∈ᴮ L) ⊓ (bSet.pair (bSet.pair v' z) y ∈ᴮ L))) := by
    let D := (Γ ⊓ (z ∈ᴮ Z)) ⊓ ((y ∈ᴮ Y) ⊓
      ((bSet.pair (bSet.pair u z) y ∈ᴮ L) ⊓ (bSet.pair (bSet.pair v z) y ∈ᴮ L)))
    have hD : D ≤ Γ := inf_le_left.trans inf_le_left
    exact le_inf inf_le_left (le_inf (inf_le_right.trans inf_le_left)
      (le_inf (bSet.mem_congr (bSet.pair_congr (bSet.pair_congr (hD.trans hu) bSet.bv_refl) bSet.bv_refl)
        bSet.bv_refl (inf_le_right.trans (inf_le_right.trans inf_le_left)))
        (bSet.mem_congr (bSet.pair_congr (bSet.pair_congr (hD.trans hv) bSet.bv_refl) bSet.bv_refl)
          bSet.bv_refl (inf_le_right.trans (inf_le_right.trans inf_le_right)))))
  exact le_antisymm (step i j i' j' hi hj) (step i' j' i j (bSet.bv_symm hi) (bSet.bv_symm hj))

theorem namedTranscriptLabelAgreement_checked_eq {Γ : B} (d : ModelRiskCutNames B)
    (t : OmegaScoreIndex B → bSet B) (i j : OmegaScoreIndex B)
    (hLab : Γ ≤ bSet.is_function (bSet.prod d.targets (transcriptJoint d)) d.labelCarrier d.labelGraph) :
    Γ ≤ namedAtomicAgreement (transcriptJoint d) d.labelCarrier (namedTranscriptLabelGraph d t)
      ((omegaOne : bSet B).func i) ((omegaOne : bSet B).func j) =ᴮ
      graphAgreementEvent (transcriptJoint d) d.labelGraph (t i) (t j) := by
  apply namedEvent_eq_of_mem
  intro z
  rw [namedAtomicAgreement_mem,graphAgreementEvent_mem,← inf_assoc,← inf_assoc]
  unfold graphAgreementValue
  simp only [inf_iSup_eq',namedTranscriptLabelGraph_lookup]
  apply iSup_congr
  intro y
  have hY {Q : B} {v k : bSet B} (hQ : Q ≤ Γ) (hy : Q ≤ bSet.pair k v ∈ᴮ d.labelGraph) :
      Q ≤ v ∈ᴮ d.labelCarrier :=
    bSet.mem_right_of_prod_mem (bSet.mem_of_mem_subset
      (hQ.trans (bSet.subset_prod_of_is_function hLab)) hy)
  apply le_antisymm
  · exact le_inf inf_le_left (le_inf (inf_le_right.trans (inf_le_right.trans (inf_le_left.trans inf_le_right)))
      (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_right))))
  · refine le_inf inf_le_left (le_inf (hY (inf_le_left.trans inf_le_left)
      (inf_le_right.trans inf_le_left)) (le_inf ?_ ?_))
    · exact le_inf (le_inf (inf_le_left.trans inf_le_right)
        (hY (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))) (inf_le_right.trans inf_le_left)
    · exact le_inf (le_inf (inf_le_left.trans inf_le_right)
        (hY (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right))) (inf_le_right.trans inf_le_right)

/-- The agreement hypothesis of the real joint transcript selector is
the Borel agreement of the original full target-label graph. -/
theorem namedTranscriptLabelAgreement_measurable {Γ : B} (d : ModelRiskCutNames B)
    (t : OmegaScoreIndex B → bSet B) (σ : bSet B)
    (hLab : Γ ≤ bSet.is_function (bSet.prod d.targets (transcriptJoint d)) d.labelCarrier d.labelGraph)
    (hAgree : ∀ i j, Γ ≤ graphAgreementEvent (transcriptJoint d) d.labelGraph (t i) (t j) ∈ᴮ σ) :
    Γ ≤ ⨅ i : bSet B, (i ∈ᴮ omegaOne) ⟹ ⨅ j : bSet B, (j ∈ᴮ omegaOne) ⟹
      (namedAtomicAgreement (transcriptJoint d) d.labelCarrier (namedTranscriptLabelGraph d t) i j ∈ᴮ σ) := by
  have hAt (i j : OmegaScoreIndex B) :
      Γ ≤ namedAtomicAgreement (transcriptJoint d) d.labelCarrier (namedTranscriptLabelGraph d t)
        ((omegaOne : bSet B).func i) ((omegaOne : bSet B).func j) ∈ᴮ σ :=
    bSet.mem_congr (bSet.bv_symm (namedTranscriptLabelAgreement_checked_eq d t i j hLab)) bSet.bv_refl (hAgree i j)
  apply le_iInf
  intro u
  rw [← deduction]
  apply le_iInf
  intro v
  rw [← deduction,omegaOne_checkedIndex_cover,omegaOne_checkedIndex_cover,inf_iSup_eq']
  apply iSup_le
  intro j
  rw [inf_iSup_eq',iSup_inf_eq']
  apply iSup_le
  intro i
  exact bSet.mem_congr (bSet.bv_symm (namedJointLabelAgreement_indices_congr (transcriptJoint d) d.labelCarrier
    (namedTranscriptLabelGraph d t) (inf_le_left.trans inf_le_right) inf_le_right))
    bSet.bv_refl (inf_le_left.trans (inf_le_left.trans (hAt i j)))

theorem namedTranscriptDefaultAgreement_checked_eq {Γ : B} (d : ModelRiskCutNames B)
    (t : OmegaScoreIndex B → bSet B) (i : OmegaScoreIndex B) (default : bSet B)
    (hd : Γ ≤ default ∈ᴮ d.labelCarrier) :
    Γ ≤ namedAtomicDefaultAgreement (transcriptJoint d) (namedTranscriptLabelGraph d t)
      ((omegaOne : bSet B).func i) default =ᴮ
        namedGraphPreimage (transcriptJoint d) d.labelGraph (t i) ({default} : bSet B) := by
  apply namedEvent_eq_of_mem
  intro z
  rw [namedAtomicDefaultAgreement_mem,namedGraphPreimage_mem,← inf_assoc,← inf_assoc]
  let D := Γ ⊓ (z ∈ᴮ transcriptJoint d)
  change D ⊓ (bSet.pair (bSet.pair ((omegaOne : bSet B).func i) z) default ∈ᴮ namedTranscriptLabelGraph d t) =
    D ⊓ ⨆ y : bSet B, (y ∈ᴮ ({default} : bSet B)) ⊓ transcriptFibreLabel d (t i) z y
  rw [namedTranscriptLabelGraph_lookup]
  rw [← inf_assoc D,inf_eq_left.mpr (le_inf inf_le_right (inf_le_left.trans hd))]
  apply le_antisymm
  · exact le_inf inf_le_left (le_iSup_of_le default (le_inf (le_top.trans bSet.mem_singleton) inf_le_right))
  · apply le_inf inf_le_left
    rw [inf_iSup_eq']
    apply iSup_le
    intro y
    exact bSet.mem_congr (bSet.pair_congr bSet.bv_refl (bSet.eq_mem_singleton (inf_le_right.trans inf_le_left)))
      bSet.bv_refl (inf_le_right.trans inf_le_right)

/-- The default test on the literal transcript label graph is
measurable from the original full default singleton fibres. -/
theorem namedTranscriptDefaultAgreement_measurable {Γ : B} (d : ModelRiskCutNames B)
    (t : OmegaScoreIndex B → bSet B) (σ default : bSet B)
    (hd : Γ ≤ default ∈ᴮ d.labelCarrier)
    (hDefault : ∀ i, Γ ≤ namedGraphPreimage (transcriptJoint d) d.labelGraph (t i) ({default} : bSet B) ∈ᴮ σ) :
    Γ ≤ ⨅ i : bSet B, (i ∈ᴮ omegaOne) ⟹
      (namedAtomicDefaultAgreement (transcriptJoint d) (namedTranscriptLabelGraph d t) i default ∈ᴮ σ) := by
  let L := namedTranscriptLabelGraph d t
  apply omegaOne_forall_of_checked
    (fun i => namedAtomicDefaultAgreement (transcriptJoint d) L i default ∈ᴮ σ)
  · intro i j
    let D := (i =ᴮ j) ⊓ (namedAtomicDefaultAgreement (transcriptJoint d) L i default ∈ᴮ σ)
    have hEq : D ≤ namedAtomicDefaultAgreement (transcriptJoint d) L i default =ᴮ
        namedAtomicDefaultAgreement (transcriptJoint d) L j default := by
      apply namedEvent_eq_of_mem
      intro z
      rw [namedAtomicDefaultAgreement_mem,namedAtomicDefaultAgreement_mem]
      apply le_antisymm
      · exact le_inf inf_le_left (le_inf (inf_le_right.trans inf_le_left)
          (bSet.mem_congr (bSet.pair_congr (bSet.pair_congr (inf_le_left.trans inf_le_left) bSet.bv_refl) bSet.bv_refl)
            bSet.bv_refl (inf_le_right.trans inf_le_right)))
      · exact le_inf inf_le_left (le_inf (inf_le_right.trans inf_le_left)
          (bSet.mem_congr (bSet.pair_congr (bSet.pair_congr (bSet.bv_symm (inf_le_left.trans inf_le_left))
            bSet.bv_refl) bSet.bv_refl) bSet.bv_refl (inf_le_right.trans inf_le_right)))
    exact bSet.mem_congr hEq bSet.bv_refl inf_le_right
  · intro i
    exact bSet.mem_congr (bSet.bv_symm (namedTranscriptDefaultAgreement_checked_eq d t i default hd))
      bSet.bv_refl (hDefault i)

#print axioms namedTranscriptLabelAgreement_measurable
#print axioms namedTranscriptDefaultAgreement_measurable

end A4CH
