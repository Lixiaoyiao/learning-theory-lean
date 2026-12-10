import A4CHNamedIidSigmaStep
import A4CHNamedProductStripGenerators

/-! Successive finite IID Borel algebras are exactly the binary product
of the base Borel algebra and the preceding finite IID Borel algebra. -/

open Lattice A4Borel
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

open private namedIidCylinderGenerators_mem_value from A4CHNamedIidSigmaStep

theorem namedIidCylinderSigma_succ_eq_product {G : B} (r : ℕ) {X σ : bSet B}
    (hσ : G ≤ sigmaFamilyValue X σ) :
    let Y := namedIidCarrier r X
    let Z := namedIidCarrier (r+1) X
    G ≤ namedIidCylinderSigma (r+1) Z σ =ᴮ
      namedProductBorel X Y σ (namedIidCylinderSigma r Y σ) := by
  let Y := namedIidCarrier r X
  let Z := namedIidCarrier (r+1) X
  let F := namedIidCylinderGenerators r Y σ
  let V := namedIidCylinderSigma (r+1) Z σ
  change G ≤ V =ᴮ namedProductBorel X Y σ (generatedBorelName Y F)
  apply bSet.subset_ext (namedIidCylinderSigma_succ_subset r hσ)
  have hV : G ≤ sigmaFamilyValue (bSet.prod X Y) V :=
    le_top.trans (namedIidCylinderSigma_sigma (r+1) Z σ)
  have hSX : G ≤ σ ⊆ᴮ bSet.bv_powerset X :=
    hσ.trans (inf_le_left.trans (inf_le_left.trans inf_le_left))
  have hS : G ≤ σ =ᴮ generatedBorelName X σ :=
    bSet.subset_ext (generatedBorelName_contains hSX) (generatedBorelName_minimal bSet.subset_self hσ)
  have hP : G ≤ namedProductBorel X Y (generatedBorelName X σ) (generatedBorelName Y F) ⊆ᴮ V := by
    apply namedProductBorel_subset_of_generator_strips hV hSX bSet.subset.mk_subset
    · intro A
      let D := G ⊓ (A ∈ᴮ σ)
      let K : Fin (r+1) → bSet B := Fin.cases A (fun _ => X)
      have hK (i : Fin (r+1)) : D ≤ K i ∈ᴮ σ :=
        Fin.cases inf_le_right (fun _ => inf_le_left.trans (sigmaFamilyValue_ambient hσ)) i
      have hS (i : Fin (r+1)) : D ≤ K i ⊆ᴮ X :=
        sigmaEvent_subset (inf_le_left.trans hσ) (hK i)
      have he : D ≤ namedIidCylinderEvent (r+1) Z K =ᴮ bSet.prod A Y :=
        namedIidCylinderEvent_eq (r+1) X K hS
      exact bSet.mem_congr he bSet.bv_refl (namedIidCylinder_mem_namedIidCylinderSigma (r+1) Z σ K hK)
    · intro C
      change G ⊓ (C ∈ᴮ namedIidCylinderGenerators r Y σ) ≤ bSet.prod X C ∈ᴮ V
      rw [namedIidCylinderGenerators_mem_value,iidCylinderGeneratorValue,← inf_assoc,inf_iSup_eq']
      apply iSup_le
      intro K
      let D := (G ⊓ (C ∈ᴮ bSet.bv_powerset Y)) ⊓ ((⨅ i : Fin r, K i ∈ᴮ σ) ⊓
        (C =ᴮ namedIidCylinderEvent r Y K))
      have hDG : D ≤ G := inf_le_left.trans inf_le_left
      have hK (i : Fin r) : D ≤ K i ∈ᴮ σ := inf_le_right.trans (inf_le_left.trans (iInf_le _ i))
      have hS (i : Fin r) : D ≤ K i ⊆ᴮ X := sigmaEvent_subset (hDG.trans hσ) (hK i)
      have he : D ≤ C =ᴮ namedIidCylinder r K :=
        bSet.bv_trans (inf_le_right.trans inf_le_right) (namedIidCylinderEvent_eq r X K hS)
      let E : Fin (r+1) → bSet B := Fin.cases X K
      have hE (i : Fin (r+1)) : D ≤ E i ∈ᴮ σ :=
        Fin.cases (hDG.trans (sigmaFamilyValue_ambient hσ)) hK i
      have hES (i : Fin (r+1)) : D ≤ E i ⊆ᴮ X := sigmaEvent_subset (hDG.trans hσ) (hE i)
      have hR : D ≤ namedIidCylinderEvent (r+1) Z E =ᴮ bSet.prod X C :=
        bSet.bv_trans (namedIidCylinderEvent_eq (r+1) X E hES)
          (bSet.prod_congr bSet.bv_refl (bSet.bv_symm he))
      exact bSet.mem_congr hR bSet.bv_refl (namedIidCylinder_mem_namedIidCylinderSigma (r+1) Z σ E hE)
  apply generatedBorelName_minimal _ hV
  apply namedEvent_subset_of_mem
  intro W
  rw [namedRectangleGenerators_mem,inf_iSup_eq',inf_iSup_eq']
  apply iSup_le
  intro A
  rw [inf_iSup_eq',inf_iSup_eq']
  apply iSup_le
  intro C
  let D := G ⊓ ((W ∈ᴮ bSet.bv_powerset Z) ⊓ (((A ∈ᴮ σ) ⊓ (C ∈ᴮ generatedBorelName Y F)) ⊓
    (W =ᴮ bSet.prod A C)))
  have hG : D ≤ G := inf_le_left
  have hA := bSet.mem_congr bSet.bv_refl (hG.trans hS)
    (inf_le_right.trans (inf_le_right.trans (inf_le_left.trans inf_le_left)) : D ≤ A ∈ᴮ σ)
  have hC : D ≤ C ∈ᴮ generatedBorelName Y F :=
    inf_le_right.trans (inf_le_right.trans (inf_le_left.trans inf_le_right))
  exact bSet.mem_of_mem_subset (hG.trans hP)
    (bSet.mem_congr (bSet.bv_symm (inf_le_right.trans (inf_le_right.trans inf_le_right))) bSet.bv_refl
      (namedProductBorel_rectangle_measurable
        (le_top.trans (generatedBorelName_sigmaFamily X σ)) (le_top.trans (generatedBorelName_sigmaFamily Y F)) hA hC))

#print axioms namedIidCylinderSigma_succ_eq_product
end A4CH
