import A4CHAtomicAgreementFromBorel
import A4CHTranscriptLabelMeasurable
import A4CHNamedGraphAgreementBorel

/-! A full experiment label-singleton preimage is a Borel rectangle
when the readout is the original test-only label. -/

open A4Borel A4SectionRisk Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedGraphPreimage_singleton_mem (Z g t y z : bSet B) :
    (z ∈ᴮ namedGraphPreimage Z g t ({y} : bSet B)) = (z ∈ᴮ Z) ⊓ (bSet.pair (bSet.pair t z) y ∈ᴮ g) := by
  rw [namedGraphPreimage_mem]
  apply congrArg (fun q : B => (z ∈ᴮ Z) ⊓ q)
  apply le_antisymm
  · apply iSup_le
    intro v
    exact bSet.mem_congr (bSet.pair_congr bSet.bv_refl (bSet.eq_mem_singleton inf_le_left)) bSet.bv_refl inf_le_right
  · exact le_iSup_of_le y (le_inf (le_top.trans (bSet.mem_singleton_of_eq bSet.bv_refl)) le_rfl)

set_option maxHeartbeats 1500000 in
theorem namedGraphSingletonPreimage_of_test_fibre {G : B} (d : ModelRiskCutNames B)
    (t label y : bSet B) (ht : G ≤ t ∈ᴮ d.targets)
    (hLab : G ≤ bSet.is_function (bSet.prod d.targets (transcriptJoint d)) d.labelCarrier d.labelGraph)
    (hLabel : G ≤ bSet.is_func label)
    (hValue : ∀ s, G ⊓ (s ∈ᴮ d.training) ≤ ⨅ (x : bSet B) (v : bSet B),
      atomicFibreLabel d t s x v ⟹ (bSet.pair x v ∈ᴮ label)) :
    G ≤ namedGraphPreimage (transcriptJoint d) d.labelGraph t ({y} : bSet B) =ᴮ
      bSet.prod d.training (namedLabelFiber d.testing label y) := by
  let Z := transcriptJoint d
  let P := namedGraphPreimage Z d.labelGraph t ({y} : bSet B)
  let F := namedLabelFiber d.testing label y
  let Q := bSet.prod d.training F
  have hF : G ≤ F ⊆ᴮ d.testing := bSet.subset.mk_subset
  have hP : G ≤ P ⊆ᴮ Z := bSet.subset.mk_subset
  have hQ : G ≤ Q ⊆ᴮ Z := bSet.prod_subset bSet.subset_self hF
  have hPair (s x : bSet B) :
      let D := (G ⊓ (s ∈ᴮ d.training)) ⊓ (x ∈ᴮ d.testing)
      D ⊓ (bSet.pair s x ∈ᴮ P) = D ⊓ (bSet.pair s x ∈ᴮ Q) := by
    let D := (G ⊓ (s ∈ᴮ d.training)) ⊓ (x ∈ᴮ d.testing)
    have hD : D ≤ G := inf_le_left.trans inf_le_left
    have hS : D ≤ s ∈ᴮ d.training := inf_le_left.trans inf_le_right
    have hX : D ≤ x ∈ᴮ d.testing := inf_le_right
    have hz : D ≤ bSet.pair s x ∈ᴮ Z := bSet.prod_mem hS hX
    have hProd : (bSet.pair s x ∈ᴮ Q) = (s ∈ᴮ d.training) ⊓ (x ∈ᴮ F) :=
      le_antisymm (le_inf (bSet.mem_left_of_prod_mem le_rfl) (bSet.mem_right_of_prod_mem le_rfl))
        (bSet.prod_mem inf_le_left inf_le_right)
    change D ⊓ (bSet.pair s x ∈ᴮ P) = D ⊓ (bSet.pair s x ∈ᴮ Q)
    rw [show P = namedGraphPreimage Z d.labelGraph t ({y} : bSet B) from rfl,namedGraphPreimage_singleton_mem,hProd,
      show F = namedLabelFiber d.testing label y from rfl,namedLabelFiber_mem,
      ← inf_assoc,← inf_assoc,← inf_assoc,inf_eq_left.mpr hz,inf_eq_left.mpr hS,inf_eq_left.mpr hX]
    let key := bSet.pair t (bSet.pair s x)
    have hKey : D ≤ key ∈ᴮ bSet.prod d.targets Z := bSet.prod_mem (hD.trans ht) hz
    let v := bSet.function_eval (hD.trans hLab) key hKey
    have hv : D ≤ (v ∈ᴮ d.labelCarrier) ⊓ (bSet.pair key v ∈ᴮ d.labelGraph) := bSet.function_eval_spec
    have hf (w : bSet B) : D ≤ atomicFibreLabel d t s x w ⟹ (bSet.pair x w ∈ᴮ label) :=
      (le_inf hD hS).trans ((hValue s).trans ((iInf_le _ x).trans (iInf_le _ w)))
    apply le_antisymm
    · exact le_inf inf_le_left ((le_inf (inf_le_left.trans (hf y)) inf_le_right).trans bv_imp_elim)
    · have hread : D ≤ bSet.pair x v ∈ᴮ label := (le_inf (hf v) (hv.trans inf_le_right)).trans bv_imp_elim
      have he : D ⊓ (bSet.pair x y ∈ᴮ label) ≤ v =ᴮ y :=
        bSet.eq_of_is_func_of_eq (inf_le_left.trans (hD.trans hLabel)) bSet.bv_refl
          (inf_le_left.trans hread) inf_le_right
      exact le_inf inf_le_left (bSet.mem_congr (bSet.pair_congr bSet.bv_refl he) bSet.bv_refl
        (inf_le_left.trans (hv.trans inf_le_right)))
  have step {U V : bSet B} (hU : G ≤ U ⊆ᴮ Z)
      (hAt : ∀ s x : bSet B, let D := (G ⊓ (s ∈ᴮ d.training)) ⊓ (x ∈ᴮ d.testing)
        D ⊓ (bSet.pair s x ∈ᴮ U) = D ⊓ (bSet.pair s x ∈ᴮ V)) : G ≤ U ⊆ᴮ V := by
    apply namedEvent_subset_of_mem
    intro z
    let D := G ⊓ (z ∈ᴮ U)
    have hz : D ≤ z ∈ᴮ Z := bSet.mem_of_mem_subset (inf_le_left.trans hU) inf_le_right
    obtain ⟨s,hs,x,hx,he⟩ := bSet.mem_prod_iff₂.mp hz
    exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl
      (((le_inf (le_inf (le_inf inf_le_left hs) hx) (bSet.mem_congr he bSet.bv_refl inf_le_right)).trans_eq
        (hAt s x)).trans inf_le_right)
  exact bSet.subset_ext (step hP hPair) (step hQ (fun s x => (hPair s x).symm))

#print axioms namedGraphSingletonPreimage_of_test_fibre

end A4CH
