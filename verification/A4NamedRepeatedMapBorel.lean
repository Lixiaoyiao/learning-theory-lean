import A4CHNamedTrainingProductRecordBijection
import A4NamedFunctionPreimageBorel
import A4CHNamedScoreSup

/-! The coordinate map on an actual named iid product pulls back its
cylinders coordinatewise and its generated Borel sets measurably. -/

open A4Borel Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem cylinder_mem_on {D : B} (r : ℕ) (X : bSet B)
    (E v : Fin r → bSet B) (hv : D ≤ atomicTupleName r v ∈ᴮ namedIidCarrier r X) :
    D ⊓ (atomicTupleName r v ∈ᴮ namedIidCylinderEvent r (namedIidCarrier r X) E) =
      D ⊓ ⨅ i, v i ∈ᴮ E i := by
  rw [namedRelativeInter_mem, namedIidCylinder_mem_tuple, ← inf_assoc, inf_eq_left.mpr hv, ← inf_assoc, inf_eq_left.mpr hv]

theorem namedRepeatedMap_preimage_cylinder {G : B} {X Y f : bSet B}
    (hf : G ≤ bSet.is_function X Y f) (r : ℕ) (E : Fin r → bSet B) :
    G ≤ namedPreimage (namedRepeatedMap X Y f r) (namedIidCarrier r X)
      (namedIidCylinderEvent r (namedIidCarrier r Y) E) =ᴮ
        namedIidCylinderEvent r (namedIidCarrier r X) (fun i => namedPreimage f X (E i)) := by
  let S := namedIidCarrier r X
  let T := namedIidCarrier r Y
  let F := namedRepeatedMap X Y f r
  let U := namedIidCylinderEvent r T E
  let V := namedIidCylinderEvent r S (fun i => namedPreimage f X (E i))
  let W := namedPreimage F S U
  apply namedEvent_eq_of_mem
  intro z
  change G ⊓ (z ∈ᴮ W) = G ⊓ (z ∈ᴮ V)
  let D := G ⊓ (z ∈ᴮ S)
  have hD : D ≤ G := inf_le_left
  have hz : D ≤ z ∈ᴮ S := inf_le_right
  obtain ⟨a,ha,eA⟩ := namedIidCylinder_exists_tuple r (fun _ => X) z hz
  have hRows (i : Fin r) : ∃ b : bSet B, (D ≤ b ∈ᴮ Y) ∧ D ≤ bSet.pair (a i) b ∈ᴮ f :=
    namedFunction_value_exists (hD.trans hf) (ha i)
  choose b hb hB using hRows
  let u := atomicTupleName r a
  let v := atomicTupleName r b
  have hV : D ≤ v ∈ᴮ T :=
    (le_iInf hb).trans_eq (namedIidCylinder_mem_tuple r (fun _ => Y) b).symm
  have hG : D ≤ bSet.pair z v ∈ᴮ F := bSet.mem_congr
    (bSet.pair_congr (bSet.bv_symm eA) bSet.bv_refl) bSet.bv_refl
    (namedRepeatedMap_evaluates r a b ha hb hB)
  have hw : (z ∈ᴮ W) ≤ z ∈ᴮ S := (namedPreimage_mem F S U z).le.trans inf_le_left
  have hsub : (z ∈ᴮ V) ≤ z ∈ᴮ S := by
    rw [namedRelativeInter_mem]
    exact inf_le_left
  have hRead : D ⊓ (z ∈ᴮ W) = D ⊓ (v ∈ᴮ U) :=
    namedPreimage_value_on ((hD.trans (namedRepeatedMap_is_function r hf)).trans
      (inf_le_left.trans inf_le_left)) hz hG
  have hSource : D ⊓ (z ∈ᴮ V) = D ⊓ (u ∈ᴮ V) :=
    le_antisymm (le_inf inf_le_left (bSet.mem_congr (inf_le_left.trans eA) bSet.bv_refl inf_le_right))
      (le_inf inf_le_left (bSet.mem_congr (bSet.bv_symm (inf_le_left.trans eA)) bSet.bv_refl inf_le_right))
  have hU : D ≤ u ∈ᴮ S := bSet.mem_congr eA bSet.bv_refl hz
  have hPoint (i : Fin r) : D ⊓ (a i ∈ᴮ namedPreimage f X (E i)) = D ⊓ (b i ∈ᴮ E i) :=
    namedPreimage_value_on ((hD.trans hf).trans (inf_le_left.trans inf_le_left)) (ha i) (hB i)
  calc
    G ⊓ (z ∈ᴮ W) = D ⊓ (z ∈ᴮ W) := by rw [inf_assoc, inf_eq_right.mpr hw]
    _ = D ⊓ ⨅ i, b i ∈ᴮ E i := hRead.trans (cylinder_mem_on r Y E b hV)
    _ = D ⊓ ⨅ i, a i ∈ᴮ namedPreimage f X (E i) := (inf_iInf_of_local_eq hPoint).symm
    _ = D ⊓ (z ∈ᴮ V) := ((cylinder_mem_on r X _ a hU).symm).trans hSource.symm
    _ = G ⊓ (z ∈ᴮ V) := by rw [inf_assoc, inf_eq_right.mpr hsub]

open private iidCylinderGeneratorValue_ext from A4CHNamedIidMeasureGraph in
theorem namedRepeatedMap_preimage_borel {G : B} {X Y f σ τ : bSet B}
    (hf : G ≤ bSet.is_function X Y f)
    (hP : ∀ U : bSet B, G ⊓ (U ∈ᴮ τ) ≤ namedPreimage f X U ∈ᴮ σ)
    (r : ℕ) (U : bSet B) :
    G ⊓ (U ∈ᴮ namedIidCylinderSigma r (namedIidCarrier r Y) τ) ≤
      namedPreimage (namedRepeatedMap X Y f r) (namedIidCarrier r X) U ∈ᴮ
        namedIidCylinderSigma r (namedIidCarrier r X) σ := by
  let S := namedIidCarrier r X
  let T := namedIidCarrier r Y
  let C := namedIidCylinderGenerators r T τ
  let F := namedRepeatedMap X Y f r
  apply namedPreimage_mem_of_generatedPreimages (namedRepeatedMap_is_function r hf)
    (le_top.trans (namedIidCylinderSigma_sigma r S σ)) (le_top.trans bSet.subset.mk_subset) _ U
  intro W
  change G ⊓ (W ∈ᴮ C) ≤ _
  unfold C namedIidCylinderGenerators
  rw [comprehension_mem_value _ _ (iidCylinderGeneratorValue_ext r T τ), ← inf_assoc]
  unfold iidCylinderGeneratorValue
  rw [inf_iSup_eq']
  apply iSup_le
  intro E
  let D := (G ⊓ (W ∈ᴮ bSet.bv_powerset T)) ⊓ ((⨅ i, E i ∈ᴮ τ) ⊓
    (W =ᴮ namedIidCylinderEvent r T E))
  have hD : D ≤ G := inf_le_left.trans inf_le_left
  have hEq : D ≤ W =ᴮ namedIidCylinderEvent r T E := inf_le_right.trans inf_le_right
  have hMeas (i : Fin r) : D ≤ namedPreimage f X (E i) ∈ᴮ σ :=
    (le_inf hD (inf_le_right.trans (inf_le_left.trans (iInf_le _ i)))).trans (hP (E i))
  have hPull : D ≤ namedPreimage F S W =ᴮ namedIidCylinderEvent r S (fun i => namedPreimage f X (E i)) :=
    bSet.bv_trans (namedBorelPreimage_congr F S hEq) (hD.trans (namedRepeatedMap_preimage_cylinder hf r E))
  exact bSet.mem_congr (bSet.bv_symm hPull) bSet.bv_refl
    (namedIidCylinder_mem_namedIidCylinderSigma r S σ _ hMeas)

#print axioms namedRepeatedMap_preimage_cylinder
#print axioms namedRepeatedMap_preimage_borel

end A4CH