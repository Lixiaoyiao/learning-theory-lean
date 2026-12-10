import A4CHNamedIidMeasureGraph
import A4CHNamedProductBorelScores
import A4CHNamedDiracMeasure

/-! The genuine finite tuple carrier and the product algebra needed
for induction from the binary named probability construction. -/

open A4BooleanReal A4Borel Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def namedIidCarrier (r : ℕ) (X : bSet B) : bSet B :=
  namedIidCylinder r (fun _ => X)

theorem namedIidCylinder_subset_carrier {G : B} (r : ℕ) (X : bSet B) (E : Fin r → bSet B)
    (h : ∀ i, G ≤ E i ⊆ᴮ X) : G ≤ namedIidCylinder r E ⊆ᴮ namedIidCarrier r X := by
  induction r with
  | zero => exact bSet.subset_self
  | succ r ih => exact bSet.prod_subset (h 0) (ih (E ∘ Fin.succ) (fun i => h i.succ))

theorem namedIidCylinderEvent_eq {G : B} (r : ℕ) (X : bSet B) (E : Fin r → bSet B)
    (h : ∀ i, G ≤ E i ⊆ᴮ X) :
    G ≤ namedIidCylinderEvent r (namedIidCarrier r X) E =ᴮ namedIidCylinder r E := by
  apply namedEvent_eq_of_mem
  intro z
  rw [namedRelativeInter_mem]
  have hAt : G ⊓ (z ∈ᴮ namedIidCylinder r E) ≤ z ∈ᴮ namedIidCarrier r X :=
    bSet.mem_of_mem_subset (inf_le_left.trans (namedIidCylinder_subset_carrier r X E h)) inf_le_right
  exact le_antisymm (le_inf inf_le_left (inf_le_right.trans (inf_le_right.trans inf_le_right)))
    (le_inf inf_le_left (le_inf hAt (le_inf hAt inf_le_right)))

private theorem namedIidCylinderGenerators_mem_value (r : ℕ) (Z σ H : bSet B) :
    (H ∈ᴮ namedIidCylinderGenerators r Z σ) =
      (H ∈ᴮ bSet.bv_powerset Z) ⊓ iidCylinderGeneratorValue r Z σ H := by
  unfold namedIidCylinderGenerators
  exact comprehension_mem_value _ _ (bSet.B_ext_iSup
    (h := fun _ => bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_bv_eq_left)) H

set_option maxHeartbeats 1050000 in
/-- The actual cylinder-generated sigma algebra of the longer tuple is
contained in the product of the base law and the shorter cylinder law. -/
theorem namedIidCylinderSigma_succ_subset {G : B} (r : ℕ) {X σ : bSet B}
    (hσ : G ≤ sigmaFamilyValue X σ) :
    let Y := namedIidCarrier r X
    let τ := namedIidCylinderSigma r Y σ
    let Z := namedIidCarrier (r+1) X
    G ≤ namedIidCylinderSigma (r+1) Z σ ⊆ᴮ
      generatedBorelName Z (namedRectangleGenerators X Y σ τ) := by
  let Y := namedIidCarrier r X
  let τ := namedIidCylinderSigma r Y σ
  let Z := namedIidCarrier (r+1) X
  let V := generatedBorelName Z (namedRectangleGenerators X Y σ τ)
  have hτ : G ≤ sigmaFamilyValue Y τ := le_top.trans (namedIidCylinderSigma_sigma r Y σ)
  apply generatedBorelName_minimal _ (le_top.trans (generatedBorelName_sigmaFamily _ _))
  apply namedEvent_subset_of_mem
  intro H
  rw [namedIidCylinderGenerators_mem_value]
  simp only [iidCylinderGeneratorValue,inf_iSup_eq']
  apply iSup_le
  intro E
  rw [← inf_assoc]
  let D := (G ⊓ (H ∈ᴮ bSet.bv_powerset Z)) ⊓
    ((⨅ i, E i ∈ᴮ σ) ⊓ (H =ᴮ namedIidCylinderEvent (r+1) Z E))
  change D ≤ H ∈ᴮ V
  have hDG : D ≤ G := inf_le_left.trans inf_le_left
  have hE (i : Fin (r+1)) : D ≤ E i ∈ᴮ σ :=
    inf_le_right.trans (inf_le_left.trans (iInf_le _ i))
  have hSub (i : Fin (r+1)) : D ≤ E i ⊆ᴮ X := sigmaEvent_subset (hDG.trans hσ) (hE i)
  have htail := namedIidCylinderEvent_eq r X (E ∘ Fin.succ) (fun i => hSub i.succ)
  have htailMeas : D ≤ namedIidCylinder r (E ∘ Fin.succ) ∈ᴮ τ :=
    bSet.mem_congr htail bSet.bv_refl (namedIidCylinder_mem_namedIidCylinderSigma r Y σ _ (fun i => hE i.succ))
  have hRect : D ≤ namedIidCylinder (r+1) E ∈ᴮ V :=
    namedProductBorel_rectangle_measurable (hDG.trans hσ) (hDG.trans hτ) (hE 0) htailMeas
  have hEq : D ≤ H =ᴮ namedIidCylinder (r+1) E :=
    bSet.bv_trans (inf_le_right.trans inf_le_right) (namedIidCylinderEvent_eq (r+1) X E hSub)
  exact bSet.mem_congr (bSet.bv_symm hEq) bSet.bv_refl hRect

/-- Restrict an actual named probability to a smaller sigma algebra on
the same space, retaining the exact value name for every event. -/
theorem NamedProbabilityCutReading.exists_restrict_sigma {G : B} {X σ τ graph nulls : bSet B}
    (P : NamedProbabilityCutReading G X τ graph nulls)
    (hσ : G ≤ sigmaFamilyValue X σ) (hSub : G ≤ σ ⊆ᴮ τ) :
    ∃ measure zero : bSet B, ∃ Q : NamedProbabilityCutReading G X σ measure zero,
      (∀ H, Q.mass H = P.mass H) ∧ NamedProbabilityCutGraph G X σ measure zero := by
  have hm (U : bSet B) : G ⊓ (U ∈ᴮ σ) ≤ G ⊓ (U ∈ᴮ τ) :=
    le_inf inf_le_left (bSet.mem_of_mem_subset (inf_le_left.trans hSub) inf_le_right)
  have hf : NamedFiniteCutLaw G X σ P.mass := by
    refine ⟨hσ,fun U => (hm U).trans (P.finite.typed U), fun U => (hm U).trans (P.finite.nonnegative U),
      fun U => (hm U).trans (P.finite.bounded U),P.finite.congr,P.finite.empty,?_⟩
    intro U V
    have hIncl (W : bSet B) :
        G ⊓ ((U ∈ᴮ σ) ⊓ (V ∈ᴮ σ)) ⊓ namedDisjointValue U V ≤ G ⊓ (W ∈ᴮ σ) →
          G ⊓ ((U ∈ᴮ σ) ⊓ (V ∈ᴮ σ)) ⊓ namedDisjointValue U V ≤ W ∈ᴮ τ :=
      fun h => (h.trans (hm W)).trans inf_le_right
    exact (le_inf
      (le_inf (inf_le_left.trans inf_le_left) (le_inf
        (hIncl U (le_inf (inf_le_left.trans inf_le_left) (inf_le_left.trans (inf_le_right.trans inf_le_left))))
        (hIncl V (le_inf (inf_le_left.trans inf_le_left) (inf_le_left.trans (inf_le_right.trans inf_le_right))))))
      inf_le_right).trans (P.finite.disjointAdd U V)
  have hc := hf.toNamedCountablyAdditiveCutCharge (fun D E hDG hE hD =>
    P.countable.addCountable D E hDG (fun n => bSet.mem_of_mem_subset (hDG.trans hSub) (hE n)) hD)
  let M := namedProbabilityGraphOfMass G σ P.mass
  let N := namedProbabilityZeroFamily σ M
  have hg := namedProbabilityGraphOfMass_is_probability hf hc P.one
  refine ⟨M,N,⟨P.mass,hf,hc,namedProbabilityGraphOfMass_lookup hf,P.one,?_⟩,fun _ => rfl,hg⟩
  intro U
  exact (le_inf inf_le_left (namedProbabilityGraphOfMass_lookup hf U)).trans (hg.null_iff U (P.mass U))

#print axioms namedIidCylinderSigma_succ_subset
#print axioms NamedProbabilityCutReading.exists_restrict_sigma

end A4CH
