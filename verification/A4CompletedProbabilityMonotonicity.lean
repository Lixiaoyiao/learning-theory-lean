import A4NamedBinaryCompletedNull
import A4CutComparison

/-! The completed probability graph is monotone for an inclusion that
holds away from a coded null exception. -/

open LeanPapers.DirectSums.Risk A4CodedNull A4RationalCovers
open LeanPapers.DirectSums.Risk.MeasurableEventGerm
open MeasureTheory Set Lattice
open scoped ENNReal bSet Flypitch Classical

noncomputable section

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I
private abbrev Sample (I : Type) := I → ℕ → Bool

namespace A4Probability

private theorem sectionDifference_mem_le {I : Type} (E F : SectionData I) (z : Name I) :
    (z ∈ᴮ namedBinarySection (E.val \ F.val) (E.property.diff F.property)) ≤
      (z ∈ᴮ namedBinarySection E.val E.property) ⊓ (z ∈ᴮ namedBinarySection F.val F.property)ᶜ := by
  have h : (z ∈ᴮ namedBinarySection (E.val \ F.val) (E.property.diff F.property)) =
      (z ∈ᴮ namedBinarySection E.val E.property) ⊓ (z ∈ᴮ namedBinarySection F.valᶜ F.property.compl) :=
    namedBinarySection_inter_mem E ⟨F.valᶜ,F.property.compl⟩ z
  rw [h,namedBinarySection_compl_mem]
  exact inf_le_inf_left _ inf_le_right

set_option maxHeartbeats 1300000 in
/-- Inclusion outside a coded null exception bounds the actual completed
binary probabilities by inclusion of their rational lower cuts. -/
theorem completedBinaryProbabilityGraph_mono_off_null {I : Type} {Γ : B I} {S T N p q : Name I}
    (hS : Γ ≤ bSet.pair S p ∈ᴮ completedBinaryProbabilityGraph I)
    (hT : Γ ≤ bSet.pair T q ∈ᴮ completedBinaryProbabilityGraph I)
    (hNull : Γ ≤ randomCodedNull N)
    (hSub : ∀ z : Name I, Γ ⊓ (z ∈ᴮ S) ≤ (z ∈ᴮ T) ⊔ (z ∈ᴮ N)) :
    Γ ≤ p ⊆ᴮ q := by
  obtain ⟨E, NE,hNE,hE,hp⟩ := completedBinaryProbabilityGraph_represents hS
  obtain ⟨F, NF,hNF,hF,hq⟩ := completedBinaryProbabilityGraph_represents hT
  let D : SectionData I := ⟨E.val \ F.val,E.property.diff F.property⟩
  let Dn := namedBinarySection D.val D.property
  let sets (k : ℕ) : Name I := if k = 0 then NE else if k = 1 then NF else N
  have hSets (k : ℕ) : Γ ≤ randomCodedNull (sets k) := by
    unfold sets
    split_ifs
    · exact hNE
    · exact hNF
    · exact hNull
  obtain ⟨c,hValid,hCover⟩ := countable_named_union_cover sets hSets
  have hDiffNull : Γ ≤ randomCodedNull Dn := by
    refine le_iSup_of_le c (le_inf hValid (le_iInf fun z => ?_))
    rw [← deduction]
    let X := (z ∈ᴮ namedBinarySection E.val E.property)
    let Y := (z ∈ᴮ namedBinarySection F.val F.property)
    let U := (z ∈ᴮ NE)
    let V := (z ∈ᴮ NF)
    let W := (z ∈ᴮ N)
    let Δ := Γ ⊓ (z ∈ᴮ Dn)
    have hCoverBad : Δ ≤ (U ⊔ V) ⊔ W := by
      have hBot : Δ ⊓ ((U ⊔ V) ⊔ W)ᶜ ≤ ⊥ := by
        let Θ := Δ ⊓ ((U ⊔ V) ⊔ W)ᶜ
        have hΓ : Θ ≤ Γ := inf_le_left.trans inf_le_left
        have hDiff : Θ ≤ z ∈ᴮ Dn := inf_le_left.trans inf_le_right
        have hCar : Θ ≤ z ∈ᴮ binaryCarrier I :=
          bSet.mem_of_mem_subset (le_top.trans (namedBinarySection_subset D)) hDiff
        have hOffU : Θ ≤ Uᶜ := inf_le_right.trans (compl_le_compl (le_sup_left.trans le_sup_left))
        have hOffV : Θ ≤ Vᶜ := inf_le_right.trans (compl_le_compl (le_sup_right.trans le_sup_left))
        have hOffW : Θ ≤ Wᶜ := inf_le_right.trans (compl_le_compl le_sup_right)
        have hSE : Θ ≤ bihimp (z ∈ᴮ S) X :=
          (le_inf ((le_inf (hΓ.trans (hE.trans (iInf_le _ z))) hCar).trans bv_imp_elim) hOffU).trans bv_imp_elim
        have hTF : Θ ≤ bihimp (z ∈ᴮ T) Y :=
          (le_inf ((le_inf (hΓ.trans (hF.trans (iInf_le _ z))) hCar).trans bv_imp_elim) hOffV).trans bv_imp_elim
        have hSX : bihimp (z ∈ᴮ S) X = (X ⟹ (z ∈ᴮ S)) ⊓ ((z ∈ᴮ S) ⟹ X) := by
          simp only [bihimp,himp_eq,_root_.imp,sup_comm]
        have hTY : bihimp (z ∈ᴮ T) Y = (Y ⟹ (z ∈ᴮ T)) ⊓ ((z ∈ᴮ T) ⟹ Y) := by
          simp only [bihimp,himp_eq,_root_.imp,sup_comm]
        rw [hSX] at hSE
        rw [hTY] at hTF
        have hXY := hDiff.trans (sectionDifference_mem_le E F z)
        have hSrc : Θ ≤ z ∈ᴮ S :=
          (le_inf (hSE.trans inf_le_left) (hXY.trans inf_le_left)).trans bv_imp_elim
        have hDestOr := (le_inf hΓ hSrc).trans (hSub z)
        have hDest : Θ ≤ z ∈ᴮ T := by
          refine (le_inf hDestOr hOffW).trans ?_
          rw [inf_comm,inf_sup_left]
          exact sup_le inf_le_right ((compl_inf_self W).le.trans bot_le)
        have hInF : Θ ≤ Y :=
          (le_inf (hTF.trans inf_le_right) hDest).trans bv_imp_elim
        exact (le_inf hInF (hXY.trans inf_le_right)).trans inf_compl_eq_bot.le
      simpa only [_root_.imp,compl_compl,sup_bot_eq] using deduction.mp hBot
    have hCovU : Γ ⊓ U ≤ randomNullCodeCovers c z := by
      simpa only [sets,if_pos rfl,U] using hCover 0 z
    have hCovV : Γ ⊓ V ≤ randomNullCodeCovers c z := by
      simpa only [sets,show (1 : ℕ) ≠ 0 by decide,if_neg,if_pos rfl,V] using hCover 1 z
    have hCovW : Γ ⊓ W ≤ randomNullCodeCovers c z := by
      simpa only [sets,show (2 : ℕ) ≠ 0 by decide,show (2 : ℕ) ≠ 1 by decide,if_neg,W] using hCover 2 z
    refine (le_inf inf_le_left hCoverBad).trans ?_
    simp only [inf_sup_left]
    exact sup_le (sup_le hCovU hCovV) hCovW
  have hZero := namedBinarySectionProbability_zero_of_codedNull D hDiffNull
  let mass (D : SectionData I) (ω : Sample I) := fairBinaryRealMeasure.real (Prod.mk ω ⁻¹' D.val)
  have hm (D : SectionData I) : Measurable (mass D) := (measurable_measure_prodMk_left D.property).ennreal_toReal
  have hReal : Γ ≤ ofSet {ω | mass D ω = 0} (measurableSet_eq_fun (hm D) measurable_const) :=
    hZero.trans (measurableRationalCutName_eq_le (mass D) (fun _ => 0) (hm D) measurable_const)
  obtain ⟨A,hA,hRep⟩ := Γ.property
  have hΓ : (ofSet A hA : B I) = Γ := Subtype.ext hRep
  have hAE := (ofSet_le_iff hA (measurableSet_eq_fun (hm D) measurable_const)).mp (hΓ.le.trans hReal)
  have hMass : Γ ≤ namedBinarySectionProbability E.val E.property ⊆ᴮ namedBinarySectionProbability F.val F.property := by
    change Γ ≤ measurableRationalCutName (mass E) (hm E) ⊆ᴮ measurableRationalCutName (mass F) (hm F)
    rw [measurableRationalCutName_subset_eq,← hΓ]
    apply (ofSet_le_iff _ _).mpr
    filter_upwards [hAE] with ω hω hIn
    have hZeroFiber : fairBinaryRealMeasure (Prod.mk ω ⁻¹' D.val) = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).mp (hω hIn)).resolve_right (measure_ne_top _ _)
    have hOff : ∀ᵐ x ∂fairBinaryRealMeasure, x ∉ Prod.mk ω ⁻¹' D.val := by
      apply ae_iff.mpr
      simpa only [not_not,Set.setOf_mem_eq] using hZeroFiber
    change (fairBinaryRealMeasure (Prod.mk ω ⁻¹' E.val)).toReal ≤
      (fairBinaryRealMeasure (Prod.mk ω ⁻¹' F.val)).toReal
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hOff] with x hx he
    by_contra hf
    exact hx ⟨he,hf⟩
  have hP : Γ ≤ p ⊆ᴮ namedBinarySectionProbability F.val F.property :=
    bSet.bv_rw'' (bSet.bv_symm hp) hMass bSet.B_ext_subset_left
  exact bSet.bv_rw'' (bSet.bv_symm hq) hP bSet.B_ext_subset_right

end A4Probability

namespace A4MarkedCircle

open A4Probability

set_option maxHeartbeats 800000 in
/-- The same monotonicity applies to completed pushforwards, using their
actual internally coded exceptional family. -/
theorem binaryPushforwardCompletedProbabilityGraph_mono_off_null {I : Type} {Γ : B I}
    (target decoder : Name I) {S T N p q : Name I}
    (hS : Γ ≤ bSet.pair S p ∈ᴮ binaryPushforwardCompletedProbabilityGraph target decoder)
    (hT : Γ ≤ bSet.pair T q ∈ᴮ binaryPushforwardCompletedProbabilityGraph target decoder)
    (hNull : Γ ≤ N ∈ᴮ binaryPushforwardNullFamily target decoder)
    (hSub : ∀ z : Name I, Γ ⊓ (z ∈ᴮ S) ≤ (z ∈ᴮ T) ⊔ (z ∈ᴮ N)) :
    Γ ≤ p ⊆ᴮ q := by
  have hS' := (hS.trans ((binaryPushforwardCompletedProbabilityGraph_pair target decoder S p).le)).trans inf_le_right
  have hT' := (hT.trans ((binaryPushforwardCompletedProbabilityGraph_pair target decoder T q).le)).trans inf_le_right
  have hN' := (hNull.trans ((binaryPushforwardNullFamily_mem target decoder N).le)).trans inf_le_right
  refine completedBinaryProbabilityGraph_mono_off_null hS' hT' hN' (fun x => ?_)
  rw [binaryDecoderPreimage_mem,← inf_assoc,inf_iSup_eq']
  apply iSup_le
  intro y
  let C := (x ∈ᴮ binaryCarrier I)
  let R := (bSet.pair x y ∈ᴮ decoder)
  let Δ := (Γ ⊓ C) ⊓ ((y ∈ᴮ S) ⊓ R)
  have hY : Δ ≤ (y ∈ᴮ T) ⊔ (y ∈ᴮ N) :=
    (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)).trans (hSub y)
  have hC : Δ ≤ C := inf_le_left.trans inf_le_right
  have hR : Δ ≤ R := inf_le_right.trans inf_le_right
  have hOr : Δ ≤ ((y ∈ᴮ T) ⊓ R) ⊔ ((y ∈ᴮ N) ⊓ R) := by
    have hh := le_inf hY hR
    rw [inf_comm,inf_sup_left,inf_comm R (y ∈ᴮ T),inf_comm R (y ∈ᴮ N)] at hh
    exact hh
  refine (le_inf hC hOr).trans ?_
  rw [inf_sup_left]
  have hT'' : C ⊓ ((y ∈ᴮ T) ⊓ R) ≤ x ∈ᴮ binaryDecoderPreimage decoder T := by
    rw [binaryDecoderPreimage_mem]
    exact inf_le_inf_left _ (le_iSup (fun z : Name I => (z ∈ᴮ T) ⊓ (bSet.pair x z ∈ᴮ decoder)) y)
  have hN'' : C ⊓ ((y ∈ᴮ N) ⊓ R) ≤ x ∈ᴮ binaryDecoderPreimage decoder N := by
    rw [binaryDecoderPreimage_mem]
    exact inf_le_inf_left _ (le_iSup (fun z : Name I => (z ∈ᴮ N) ⊓ (bSet.pair x z ∈ᴮ decoder)) y)
  exact sup_le (hT''.trans le_sup_left) (hN''.trans le_sup_right)

#print axioms A4Probability.completedBinaryProbabilityGraph_mono_off_null
#print axioms binaryPushforwardCompletedProbabilityGraph_mono_off_null

end A4MarkedCircle
