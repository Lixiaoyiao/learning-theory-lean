import A4NamedCircleUpperGrid
import A4NamedBooleanChoices

/-! A completed probability mass is at least one minus that of a second
event when they cover the carrier outside a coded null set. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open A4RationalCovers A4Probability A4CodedNull
open MeasureTheory Filter Set Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4MarkedCircle

private abbrev Sample (I : Type) := I → ℕ → Bool
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

private def withinBinaryCarrier {I : Type} (P : Name I → B I) : Name I :=
  bSet.subset.mk (u := binaryCarrier I) (fun i => P ((binaryCarrier I).func i))

private theorem withinBinaryCarrier_mem {I : Type} (P : Name I → B I) (hP : bSet.B_ext P) (z : Name I) :
    (z ∈ᴮ withinBinaryCarrier P) = (z ∈ᴮ binaryCarrier I) ⊓ P z :=
  A4Borel.comprehension_mem_value _ _ hP z

private abbrev binaryRelativeComplement {I : Type} (S : Name I) : Name I :=
  withinBinaryCarrier (fun z => (z ∈ᴮ S)ᶜ)

private theorem binaryRelativeComplement_mem {I : Type} (S z : Name I) :
    (z ∈ᴮ binaryRelativeComplement S) = (z ∈ᴮ binaryCarrier I) ⊓ (z ∈ᴮ S)ᶜ :=
  withinBinaryCarrier_mem _ (bSet.B_ext_neg (h := bSet.B_ext_mem_left)) z

private theorem restrictNull_subset {I : Type} (N : Name I) :
    (⊤ : B I) ≤ withinBinaryCarrier (fun z => z ∈ᴮ N) ⊆ᴮ N := by
  rw [bSet.subset_unfold']
  refine le_iInf (fun z => ?_)
  rw [← deduction,top_inf_eq,withinBinaryCarrier_mem _ bSet.B_ext_mem_left]
  exact inf_le_right

private theorem completedBinaryProbabilityGraph_complement_rep {I : Type} {Γ : B I}
    (S N : Name I) (E : SectionData I) (hN : Γ ≤ randomCodedNull N)
    (hRep : Γ ≤ ⨅ z : Name I, (z ∈ᴮ binaryCarrier I) ⟹ ((z ∈ᴮ N)ᶜ ⟹
      bihimp (z ∈ᴮ S) (z ∈ᴮ namedBinarySection E.val E.property))) :
    Γ ≤ bSet.pair (binaryRelativeComplement S) (namedBinarySectionProbability E.valᶜ E.property.compl)
      ∈ᴮ completedBinaryProbabilityGraph I := by
  let M := withinBinaryCarrier (fun z => z ∈ᴮ N)
  have hM : Γ ≤ M ∈ᴮ binaryCodedNullFamily I := by
    rw [binaryCodedNullFamily_mem]
    exact le_inf bSet.subset.mk_subset
      (randomCodedNull_mono (le_top.trans (restrictNull_subset N)) hN)
  refine completedBinaryProbabilityGraph_of_representation (binaryRelativeComplement S) M
    ⟨E.valᶜ,E.property.compl⟩ bSet.subset.mk_subset
    (le_top.trans (namedBinarySection_mem_binaryBorel ⟨E.valᶜ,E.property.compl⟩)) hM ?_
  refine le_iInf (fun z => ?_)
  rw [← deduction,← deduction]
  let Δ := (Γ ⊓ (z ∈ᴮ binaryCarrier I)) ⊓ (z ∈ᴮ M)ᶜ
  have hΓ : Δ ≤ Γ := inf_le_left.trans inf_le_left
  have hCar : Δ ≤ z ∈ᴮ binaryCarrier I := inf_le_left.trans inf_le_right
  have hOff : Δ ≤ (z ∈ᴮ N)ᶜ := by
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    have hh : Δ ⊓ (z ∈ᴮ N) ≤ z ∈ᴮ M := by
      unfold M
      rw [withinBinaryCarrier_mem _ bSet.B_ext_mem_left]
      exact le_inf (inf_le_left.trans hCar) inf_le_right
    exact (le_inf hh (inf_le_left.trans (show Δ ≤ (z ∈ᴮ M)ᶜ from inf_le_right))).trans inf_compl_eq_bot.le
  have hAgree : Δ ≤ bihimp (z ∈ᴮ S) (z ∈ᴮ namedBinarySection E.val E.property) :=
    (le_inf ((le_inf (hΓ.trans (hRep.trans (iInf_le _ z))) hCar).trans bv_imp_elim) hOff).trans bv_imp_elim
  have hg := le_bihimp_iff.mp hAgree
  have hGate := (GuardAgreement.intro_le hg.1 hg.2).compl
  rw [binaryRelativeComplement_mem,namedBinarySection_compl_mem]
  have he : GuardAgreement Δ
      ((z ∈ᴮ binaryCarrier I) ⊓ (z ∈ᴮ S)ᶜ)
      ((z ∈ᴮ binaryCarrier I) ⊓ (z ∈ᴮ namedBinarySection E.val E.property)ᶜ) := by
    unfold GuardAgreement at *
    rwa [← inf_assoc,← inf_assoc,inf_of_le_left hCar] 
  exact le_bihimp_iff.mpr ⟨he.to_right,he.to_left⟩

set_option maxHeartbeats 1500000 in
private theorem completedBinaryProbabilityGraph_lower_of_cover {I : Type} {Γ : B I}
    {S T N p q : Name I} (a : ℝ)
    (hS : Γ ≤ bSet.pair S p ∈ᴮ completedBinaryProbabilityGraph I)
    (hT : Γ ≤ bSet.pair T q ∈ᴮ completedBinaryProbabilityGraph I)
    (hNull : Γ ≤ randomCodedNull N)
    (hCover : ∀ z : Name I, Γ ⊓ (z ∈ᴮ binaryCarrier I) ≤ (z ∈ᴮ S) ⊔ ((z ∈ᴮ T) ⊔ (z ∈ᴮ N)))
    (hCap : Γ ≤ q ⊆ᴮ scalarRiskCut I a) :
    Γ ≤ scalarRiskCut I (1-a) ⊆ᴮ p := by
  obtain ⟨E,M,hM,hRep,hp⟩ := completedBinaryProbabilityGraph_represents hS
  have hComp := completedBinaryProbabilityGraph_complement_rep S M E hM hRep
  have hInc (z : Name I) : Γ ⊓ (z ∈ᴮ binaryRelativeComplement S) ≤ (z ∈ᴮ T) ⊔ (z ∈ᴮ N) := by
    rw [binaryRelativeComplement_mem,← inf_assoc]
    exact observed_of_not_recognized (hCover z)
  have hComp_le := bSet.subset_trans' (completedBinaryProbabilityGraph_mono_off_null hComp hT hNull hInc) hCap
  let f (ω : Sample I) := fairBinaryRealMeasure.real (Prod.mk ω ⁻¹' E.val)
  let g (ω : Sample I) := fairBinaryRealMeasure.real (Prod.mk ω ⁻¹' E.valᶜ)
  have hf : Measurable f := (measurable_measure_prodMk_left E.property).ennreal_toReal
  have hg : Measurable g := (measurable_measure_prodMk_left E.property.compl).ennreal_toReal
  change Γ ≤ measurableRationalCutName g hg ⊆ᴮ scalarRiskCut I a at hComp_le
  have hLower : Γ ≤ scalarRiskCut I (1-a) ⊆ᴮ measurableRationalCutName f hf := by
    obtain ⟨A,hA,hEq⟩ := Γ.property
    have hΓ : (ofSet A hA : B I) = Γ := Subtype.ext hEq
    have hCap_g : (ofSet A hA : B I) ≤ measurableRationalCutName g hg ⊆ᴮ scalarRiskCut I a :=
      hΓ.le.trans hComp_le
    rw [scalarRiskCut,measurableRationalCutName_subset_eq,ofSet_le_iff] at hCap_g
    rw [← hΓ,scalarRiskCut_subset_reading_iff _ _ hf A hA]
    filter_upwards [hCap_g] with ω hh hω
    have hs : MeasurableSet (Prod.mk ω ⁻¹' E.val) := E.property.preimage (measurable_const.prodMk measurable_id)
    have hEq : g ω = 1-f ω := probReal_compl_eq_one_sub hs
    exact sub_le_comm.mp (hEq ▸ hh hω)
  exact bSet.bv_rw'' (bSet.bv_symm hp) hLower bSet.B_ext_subset_right

set_option maxHeartbeats 1450000 in
/-- The first pushed-forward event has mass at least one minus the cap on
the second, if both cover the carrier modulo the exact coded null family. -/
theorem binaryPushforwardCompletedProbabilityGraph_lower_of_cover {I : Type} {Γ : B I}
    (target decoder : Name I) {S T N p q : Name I} (a : ℝ)
    (hDecode : Γ ≤ bSet.is_total (binaryCarrier I) target decoder)
    (hS : Γ ≤ bSet.pair S p ∈ᴮ binaryPushforwardCompletedProbabilityGraph target decoder)
    (hT : Γ ≤ bSet.pair T q ∈ᴮ binaryPushforwardCompletedProbabilityGraph target decoder)
    (hNull : Γ ≤ N ∈ᴮ binaryPushforwardNullFamily target decoder)
    (hCover : ∀ y : Name I, Γ ⊓ (y ∈ᴮ target) ≤ (y ∈ᴮ S) ⊔ ((y ∈ᴮ T) ⊔ (y ∈ᴮ N)))
    (hCap : Γ ≤ q ⊆ᴮ scalarRiskCut I a) :
    Γ ≤ scalarRiskCut I (1-a) ⊆ᴮ p := by
  have hS' := (hS.trans ((binaryPushforwardCompletedProbabilityGraph_pair target decoder S p).le)).trans inf_le_right
  have hT' := (hT.trans ((binaryPushforwardCompletedProbabilityGraph_pair target decoder T q).le)).trans inf_le_right
  have hN' := (hNull.trans ((binaryPushforwardNullFamily_mem target decoder N).le)).trans inf_le_right
  refine completedBinaryProbabilityGraph_lower_of_cover a hS' hT' hN' (fun x => ?_) hCap
  let C := (x ∈ᴮ binaryCarrier I)
  let Δ := Γ ⊓ C
  have hTot : Δ ≤ ⨆ y : Name I, (y ∈ᴮ target) ⊓ (bSet.pair x y ∈ᴮ decoder) :=
    (le_inf (inf_le_left.trans (hDecode.trans (iInf_le _ x))) inf_le_right).trans bv_imp_elim
  refine (le_inf le_rfl hTot).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro y
  let R := (bSet.pair x y ∈ᴮ decoder)
  let Θ := Δ ⊓ ((y ∈ᴮ target) ⊓ R)
  have hC : Θ ≤ C := inf_le_left.trans inf_le_right
  have hR : Θ ≤ R := inf_le_right.trans inf_le_right
  have hSplit : Θ ≤ (y ∈ᴮ S) ⊔ ((y ∈ᴮ T) ⊔ (y ∈ᴮ N)) :=
    (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)).trans (hCover y)
  have hEach (U : Name I) : (C ⊓ R) ⊓ (y ∈ᴮ U) ≤ x ∈ᴮ binaryDecoderPreimage decoder U := by
    rw [binaryDecoderPreimage_mem]
    exact le_inf (inf_le_left.trans inf_le_left) (le_iSup_of_le y (le_inf inf_le_right (inf_le_left.trans inf_le_right)))
  refine (le_inf (le_inf hC hR) hSplit).trans ?_
  rw [inf_sup_left,inf_sup_left]
  exact sup_le ((hEach S).trans le_sup_left)
    (sup_le ((hEach T).trans (le_sup_left.trans le_sup_right)) ((hEach N).trans (le_sup_right.trans le_sup_right)))

#print axioms binaryPushforwardCompletedProbabilityGraph_lower_of_cover

end A4MarkedCircle
