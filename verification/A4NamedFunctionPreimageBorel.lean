import A4CHPreimageCode
import A4CHNamedFiniteCutLaw
import A4CHNamedHahnEventOps
import A4CHDerivationExhaustion
import A4CHNamedGraphOfValues
import A4CHNamedBorelNullIdeal

/-! An internal function into a generated Borel space is measurable
as soon as it pulls each actual generator back into the source algebra. -/

open A4Borel Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedPreimage_value_on {Γ : B} {f X U x y : bSet B}
    (hf : Γ ≤ bSet.is_func f) (hx : Γ ≤ x ∈ᴮ X) (hxy : Γ ≤ bSet.pair x y ∈ᴮ f) :
    Γ ⊓ (x ∈ᴮ namedPreimage f X U) = Γ ⊓ (y ∈ᴮ U) := by
  rw [namedPreimage_mem]
  unfold namedOutputIn
  apply le_antisymm
  · refine le_inf inf_le_left ?_
    rw [inf_iSup_eq',inf_iSup_eq']
    apply iSup_le
    intro z
    have he : Γ ⊓ ((x ∈ᴮ X) ⊓ ((z ∈ᴮ U) ⊓ (bSet.pair x z ∈ᴮ f))) ≤ z =ᴮ y :=
      bSet.eq_of_is_func_of_eq (inf_le_left.trans hf) bSet.bv_refl
        (inf_le_right.trans (inf_le_right.trans inf_le_right)) (inf_le_left.trans hxy)
    exact bSet.mem_congr he bSet.bv_refl (inf_le_right.trans (inf_le_right.trans inf_le_left))
  · exact le_inf inf_le_left (le_inf (inf_le_left.trans hx) (le_iSup_of_le y (le_inf inf_le_right (inf_le_left.trans hxy))))

theorem namedBorelPreimage_congr {Γ : B} (f X : bSet B) {U V : bSet B}
    (he : Γ ≤ U =ᴮ V) : Γ ≤ namedPreimage f X U =ᴮ namedPreimage f X V := by
  have step {U V : bSet B} (h : Γ ≤ U =ᴮ V) :
      Γ ≤ namedPreimage f X U ⊆ᴮ namedPreimage f X V := by
    apply namedEvent_subset_of_mem
    intro x
    rw [namedPreimage_mem,namedPreimage_mem]
    unfold namedOutputIn
    refine le_inf (inf_le_right.trans inf_le_left) ?_
    simp only [inf_iSup_eq']
    apply iSup_le
    intro y
    exact le_iSup_of_le y (le_inf
      (bSet.mem_congr bSet.bv_refl (inf_le_left.trans h) (inf_le_right.trans (inf_le_right.trans inf_le_left)))
      (inf_le_right.trans (inf_le_right.trans inf_le_right)))
  exact bSet.subset_ext (step he) (step (bSet.bv_symm he))

private theorem genPreimage_empty (f X : bSet B) :
    (⊤ : B) ≤ namedPreimage f X ∅ =ᴮ (∅ : bSet B) := by
  apply namedEvent_eq_of_mem
  intro x
  rw [namedPreimage_mem]
  unfold namedOutputIn
  have h (y : bSet B) : (y ∈ᴮ (∅ : bSet B)) = (⊥ : B) :=
    le_antisymm (bSet.bot_of_mem_empty le_rfl) bot_le
  simp only [h,bot_inf_eq,iSup_const,inf_bot_eq]

private theorem genPreimage_union (f X : bSet B) (E : ℕ → bSet B) :
    (⊤ : B) ≤ namedPreimage f X (namedIndexedUnion E) =ᴮ namedIndexedUnion (fun n => namedPreimage f X (E n)) := by
  apply namedEvent_eq_of_mem
  intro x
  rw [top_inf_eq,top_inf_eq,namedPreimage_mem,namedIndexedUnion_mem]
  simp only [namedPreimage_mem,namedOutputIn,namedIndexedUnion_mem,iSup_inf_eq']
  rw [iSup_comm,inf_iSup_eq']

private theorem genPreimage_complement {Γ : B} {f X Y : bSet B} (U : bSet B)
    (h : Γ ≤ bSet.is_function X Y f) :
    Γ ≤ namedPreimage f X (namedRelativeComplement Y U) =ᴮ namedRelativeComplement X (namedPreimage f X U) := by
  apply namedEvent_eq_of_mem
  intro x
  let D := Γ ⊓ (x ∈ᴮ X)
  obtain ⟨y,hy,hxy⟩ := namedFunction_value_exists (inf_le_left.trans h) (inf_le_right : D ≤ x ∈ᴮ X)
  have hEval (A : bSet B) : D ⊓ (x ∈ᴮ namedPreimage f X A) = D ⊓ (y ∈ᴮ A) :=
    namedPreimage_value_on (inf_le_left.trans (h.trans (inf_le_left.trans inf_le_left))) inf_le_right hxy
  have hR (A : bSet B) : Γ ⊓ (x ∈ᴮ namedPreimage f X A) = D ⊓ (x ∈ᴮ namedPreimage f X A) := by
    have hP : Γ ⊓ (x ∈ᴮ namedPreimage f X A) ≤ x ∈ᴮ X :=
      inf_le_right.trans ((namedPreimage_mem f X A x).le.trans inf_le_left)
    exact le_antisymm (le_inf (le_inf inf_le_left hP) inf_le_right)
      (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
  have hCompl {a b : B} (hc : D ⊓ a = D ⊓ b) : D ⊓ aᶜ = D ⊓ bᶜ := by
    have hv (w : B) : D ⊓ (D ⊓ w)ᶜ = D ⊓ wᶜ := by
      rw [compl_inf,inf_sup_left,inf_compl_eq_bot,bot_sup_eq]
    rw [← hv a,hc,hv b]
  rw [hR,hEval,namedRelativeComplement_mem,namedRelativeComplement_mem,
    ← inf_assoc,inf_eq_left.mpr hy,← inf_assoc]
  exact (hCompl (hEval U)).symm

private def generatedPreimageFamily (f X Y σ : bSet B) : bSet B :=
  let U := bSet.bv_powerset Y
  bSet.subset.mk (u := U) (fun i => namedPreimage f X (U.func i) ∈ᴮ σ)

private theorem generatedPreimageFamily_mem (f X Y σ U : bSet B) :
    (U ∈ᴮ generatedPreimageFamily f X Y σ) =
      (U ∈ᴮ bSet.bv_powerset Y) ⊓ (namedPreimage f X U ∈ᴮ σ) :=
  comprehension_mem_value _ _ (bSet.B_ext_term _ _ bSet.B_ext_mem_left (fun h => namedBorelPreimage_congr f X h)) U

private theorem relComp_eq_def {D : B} {S U V : bSet B} (hV : D ≤ relativeComplementValue S U V) :
    D ≤ V =ᴮ namedRelativeComplement S U := by
  apply namedEvent_eq_of_mem
  intro z
  rw [namedRelativeComplement_mem]
  apply le_antisymm
  · have hS : D ⊓ (z ∈ᴮ V) ≤ z ∈ᴮ S :=
      bSet.mem_of_mem_subset (inf_le_left.trans (hV.trans inf_le_left)) inf_le_right
    have h := (le_inf (inf_le_left.trans (hV.trans (inf_le_right.trans (iInf_le _ z)))) hS).trans bv_imp_elim
    exact le_inf inf_le_left (le_inf hS ((le_inf (h.trans biimp_mp) inf_le_right).trans bv_imp_elim))
  · have hS : D ⊓ ((z ∈ᴮ S) ⊓ (z ∈ᴮ U)ᶜ) ≤ z ∈ᴮ S := inf_le_right.trans inf_le_left
    have h := (le_inf (inf_le_left.trans (hV.trans (inf_le_right.trans (iInf_le _ z)))) hS).trans bv_imp_elim
    exact le_inf inf_le_left ((le_inf (h.trans biimp_mpr) (inf_le_right.trans inf_le_right)).trans bv_imp_elim)

set_option maxHeartbeats 1400000 in
private theorem generatedPreimageFamily_sigma {Γ : B} {f X Y σ : bSet B}
    (h : Γ ≤ bSet.is_function X Y f) (hσ : Γ ≤ sigmaFamilyValue X σ) :
    Γ ≤ sigmaFamilyValue Y (generatedPreimageFamily f X Y σ) := by
  let R := generatedPreimageFamily f X Y σ
  let P := namedPreimage f X
  refine le_inf (le_inf (le_inf bSet.subset.mk_subset ?_) ?_) ?_
  · rw [generatedPreimageFamily_mem f X Y σ ∅]
    exact le_inf (bSet.bv_powerset_spec.mp bSet.empty_subset)
      (bSet.mem_congr (bSet.bv_symm (le_top.trans (genPreimage_empty f X))) bSet.bv_refl
        (hσ.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))))
  · apply le_iInf
    intro U
    apply le_iInf
    intro W
    rw [← _root_.deduction]
    let D := Γ ⊓ ((U ∈ᴮ R) ⊓ relativeComplementValue Y U W)
    have hW : D ≤ relativeComplementValue Y U W := inf_le_right.trans inf_le_right
    have hU : D ≤ P U ∈ᴮ σ :=
      ((inf_le_right.trans inf_le_left : D ≤ U ∈ᴮ R).trans_eq (generatedPreimageFamily_mem f X Y σ U)).trans inf_le_right
    have hEq : D ≤ P W =ᴮ namedRelativeComplement X (P U) :=
      bSet.bv_trans (namedBorelPreimage_congr f X (relComp_eq_def hW)) (genPreimage_complement U (inf_le_left.trans h))
    rw [generatedPreimageFamily_mem f X Y σ W]
    exact le_inf (bSet.bv_powerset_spec.mp (hW.trans inf_le_left))
      (bSet.mem_congr (bSet.bv_symm hEq) bSet.bv_refl (namedRelativeComplement_sigma (inf_le_left.trans hσ) hU))
  · apply le_iInf
    intro g
    apply le_iInf
    intro W
    rw [← _root_.deduction]
    let D := Γ ⊓ (bSet.is_func' bSet.omega R g ⊓ seqUnionValue R g W)
    have hF : D ≤ bSet.is_func' bSet.omega R g := inf_le_right.trans inf_le_left
    have hU : D ≤ seqUnionValue R g W := inf_le_right.trans inf_le_right
    obtain ⟨E,hE⟩ := read_named_sequence hF
    have hE' (i : ℕ) : D ≤ (E i ∈ᴮ bSet.bv_powerset Y) ⊓ (P (E i) ∈ᴮ σ) :=
      ((hE i).trans inf_le_left).trans_eq (generatedPreimageFamily_mem f X Y σ _)
    have hUe := namedSeqUnion_lookup E hE hF hU
    have hUS : D ≤ W ⊆ᴮ Y := by
      apply namedEvent_subset_of_mem
      intro z
      have hz := bSet.mem_congr bSet.bv_refl (inf_le_left.trans hUe)
        (inf_le_right : D ⊓ (z ∈ᴮ W) ≤ z ∈ᴮ W)
      rw [namedIndexedUnion_mem] at hz
      refine (le_inf inf_le_left hz).trans ?_
      rw [inf_iSup_eq']
      exact iSup_le fun i => bSet.mem_of_mem_subset (inf_le_left.trans (bSet.bv_powerset_spec.mpr
        ((hE' i).trans inf_le_left))) inf_le_right
    have hePU : D ≤ P W =ᴮ namedIndexedUnion (fun i => P (E i)) :=
      bSet.bv_trans (namedBorelPreimage_congr f X hUe) (le_top.trans (genPreimage_union f X E))
    rw [generatedPreimageFamily_mem f X Y σ W]
    exact le_inf (bSet.bv_powerset_spec.mp hUS)
      (bSet.mem_congr (bSet.bv_symm hePU) bSet.bv_refl
        (namedIndexedUnion_sigma (fun i => P (E i)) (inf_le_left.trans hσ) (fun i => (hE' i).trans inf_le_right)))

/-- A pullback on the full generated sigma algebra follows from its
actual generator preimages. -/
theorem namedPreimage_mem_of_generatedPreimages {Γ : B} {f X Y σ C : bSet B}
    (hf : Γ ≤ bSet.is_function X Y f) (hσ : Γ ≤ sigmaFamilyValue X σ)
    (hC : Γ ≤ C ⊆ᴮ bSet.bv_powerset Y)
    (hP : ∀ U : bSet B, Γ ⊓ (U ∈ᴮ C) ≤ namedPreimage f X U ∈ᴮ σ) (U : bSet B) :
    Γ ⊓ (U ∈ᴮ generatedBorelName Y C) ≤ namedPreimage f X U ∈ᴮ σ := by
  have hGen : Γ ≤ C ⊆ᴮ generatedPreimageFamily f X Y σ := by
    apply namedEvent_subset_of_mem
    intro U
    rw [generatedPreimageFamily_mem]
    exact le_inf (bSet.mem_of_mem_subset (inf_le_left.trans hC) inf_le_right) (hP U)
  have hAll := generatedBorelName_minimal hGen (generatedPreimageFamily_sigma hf hσ)
  exact ((bSet.mem_of_mem_subset (inf_le_left.trans hAll) inf_le_right :
    Γ ⊓ (U ∈ᴮ generatedBorelName Y C) ≤ U ∈ᴮ generatedPreimageFamily f X Y σ).trans_eq
      (generatedPreimageFamily_mem f X Y σ U)).trans inf_le_right

/-- The first-order concept predicate follows from exact measurability
on a full named Borel generator family. -/
theorem conceptMeasurableValue_of_generatedPreimages {Γ : B} {f X Y σ C : bSet B}
    (hf : Γ ≤ bSet.is_function X Y f) (hσ : Γ ≤ sigmaFamilyValue X σ)
    (hC : Γ ≤ C ⊆ᴮ bSet.bv_powerset Y)
    (hP : ∀ U : bSet B, Γ ⊓ (U ∈ᴮ C) ≤ namedPreimage f X U ∈ᴮ σ) :
    Γ ≤ conceptMeasurableValue f X σ (generatedBorelName Y C) := by
  apply le_iInf
  intro U
  rw [← _root_.deduction]
  have hPre := namedPreimage_mem_of_generatedPreimages hf hσ hC hP U
  apply le_iSup_of_le (namedPreimage f X U)
  refine le_inf hPre (le_iInf fun x => ?_)
  rw [namedPreimage_mem]
  exact le_inf (_root_.deduction.mp inf_le_right) (_root_.deduction.mp inf_le_right)

#print axioms namedPreimage_value_on
#print axioms conceptMeasurableValue_of_generatedPreimages

end A4CH

