import A4CHNamedHahnPartitions
import A4CHNamedScoreSup
import A4CHConceptNames
import A4CHDiffuseFallbackTestFirst

/-! Singletons and label fibres in countably separated named Borel spaces. -/

open Lattice A4Borel
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private def namedPointCoordinateMatch (X U y : bSet B) : bSet B :=
  let q := y ∈ᴮ U
  bSet.two_term_mixture q qᶜ inf_compl_eq_bot U (namedRelativeComplement X U)

private theorem namedPointCoordinateMatch_eq {X U y : bSet B} :
    ((y ∈ᴮ U) ≤ namedPointCoordinateMatch X U y =ᴮ U) ∧
      ((y ∈ᴮ U)ᶜ ≤ namedPointCoordinateMatch X U y =ᴮ namedRelativeComplement X U) :=
  bSet.mixing_lemma_two_term _ _ inf_compl_eq_bot _ _

private theorem namedPointCoordinateMatch_measurable {G : B} {X σ U y : bSet B}
    (hσ : G ≤ sigmaFamilyValue X σ) (hU : G ≤ U ∈ᴮ σ) :
    G ≤ namedPointCoordinateMatch X U y ∈ᴮ σ := by
  let q := y ∈ᴮ U
  have h : G = (G ⊓ q) ⊔ (G ⊓ qᶜ) := by rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
  rw [h]
  exact sup_le (bSet.mem_congr (bSet.bv_symm (inf_le_right.trans namedPointCoordinateMatch_eq.1))
    bSet.bv_refl (inf_le_left.trans hU))
    (bSet.mem_congr (bSet.bv_symm (inf_le_right.trans namedPointCoordinateMatch_eq.2))
      bSet.bv_refl (inf_le_left.trans (namedRelativeComplement_sigma hσ hU)))

private theorem namedPointCoordinateMatch_mem_on {D : B} {X U y z : bSet B} (hz : D ≤ z ∈ᴮ X) :
    D ⊓ (z ∈ᴮ namedPointCoordinateMatch X U y) = D ⊓ biimp (z ∈ᴮ U) (y ∈ᴮ U) := by
  let q := y ∈ᴮ U
  let u := z ∈ᴮ U
  let v := z ∈ᴮ namedPointCoordinateMatch X U y
  have hEq₁ : q ⊓ v = q ⊓ u :=
    le_antisymm (le_inf inf_le_left (bSet.mem_congr bSet.bv_refl
      (inf_le_left.trans namedPointCoordinateMatch_eq.1) inf_le_right))
      (le_inf inf_le_left (bSet.mem_congr bSet.bv_refl
        (bSet.bv_symm (inf_le_left.trans namedPointCoordinateMatch_eq.1)) inf_le_right))
  have hEq₂ : qᶜ ⊓ v = qᶜ ⊓ (z ∈ᴮ namedRelativeComplement X U) :=
    le_antisymm (le_inf inf_le_left (bSet.mem_congr bSet.bv_refl
      (inf_le_left.trans namedPointCoordinateMatch_eq.2) inf_le_right))
      (le_inf inf_le_left (bSet.mem_congr bSet.bv_refl
        (bSet.bv_symm (inf_le_left.trans namedPointCoordinateMatch_eq.2)) inf_le_right))
  have hV : v = (q ⊓ v) ⊔ (qᶜ ⊓ v) := by rw [← inf_sup_right,sup_compl_eq_top,top_inf_eq]
  change D ⊓ v = D ⊓ biimp u q
  rw [hV,hEq₁,hEq₂,namedRelativeComplement_mem]
  have hR : D ⊓ (qᶜ ⊓ ((z ∈ᴮ X) ⊓ uᶜ)) = D ⊓ (qᶜ ⊓ uᶜ) := by
    rw [← inf_assoc qᶜ,inf_comm qᶜ (z ∈ᴮ X),inf_assoc,← inf_assoc D,inf_eq_left.mpr hz]
  have hBool : (q ⊓ u) ⊔ (qᶜ ⊓ uᶜ) = biimp u q := by
    rw [biimp,imp,imp,inf_sup_left,inf_sup_right,inf_sup_right,
      inf_compl_eq_bot,compl_inf_self,bot_sup_eq,sup_bot_eq]
    ac_rfl
  rw [inf_sup_left,hR,← inf_sup_left,hBool]

set_option maxHeartbeats 1000000 in
/-- Every actual point of a named space with countably many measurable
separating tests has a measurable singleton. -/
theorem namedSingleton_measurable_of_countable_separation {G : B} {Y σ y : bSet B}
    (C : ℕ → bSet B) (hσ : G ≤ sigmaFamilyValue Y σ) (hC : ∀ n, G ≤ C n ∈ᴮ σ)
    (hSep : ∀ z w : bSet B, ((G ⊓ (z ∈ᴮ Y)) ⊓ (w ∈ᴮ Y)) ⊓
      (⨅ i : ℕ, biimp (z ∈ᴮ C i) (w ∈ᴮ C i)) ≤ z =ᴮ w)
    (hy : G ≤ y ∈ᴮ Y) :
    G ≤ ({y} : bSet B) ∈ᴮ σ := by
  let E (n : ℕ) := namedPointCoordinateMatch Y (C n) y
  let H := namedHahnIntersection Y E
  have hH := namedHahnIntersection_sigma E hσ (fun i => namedPointCoordinateMatch_measurable hσ (hC i))
  refine bSet.mem_congr ?_ bSet.bv_refl hH
  apply namedEvent_eq_of_mem
  intro z
  change G ⊓ (z ∈ᴮ H) = G ⊓ (z ∈ᴮ ({y} : bSet B))
  rw [namedHahnIntersection_mem,← inf_assoc]
  let D := G ⊓ (z ∈ᴮ Y)
  change D ⊓ (⨅ n, z ∈ᴮ E n) = _
  rw [inf_iInf_of_local_eq (fun n => namedPointCoordinateMatch_mem_on
    (show D ≤ z ∈ᴮ Y from inf_le_right))]
  apply le_antisymm
  · have he : D ⊓ (⨅ i, biimp (z ∈ᴮ C i) (y ∈ᴮ C i)) ≤ z =ᴮ y :=
      (le_inf (le_inf inf_le_left (inf_le_left.trans (inf_le_left.trans hy))) inf_le_right).trans (hSep z y)
    exact le_inf (inf_le_left.trans inf_le_left) (bSet.mem_singleton_of_eq (bSet.bv_symm he))
  · have he : G ⊓ (z ∈ᴮ ({y} : bSet B)) ≤ z =ᴮ y := bSet.eq_mem_singleton inf_le_right
    refine le_inf (le_inf inf_le_left (bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl (inf_le_left.trans hy))) ?_
    exact le_iInf fun n =>
      le_inf (deduction.mp (bSet.mem_congr (inf_le_left.trans he) bSet.bv_refl inf_le_right))
        (deduction.mp (bSet.mem_congr (bSet.bv_symm (inf_le_left.trans he)) bSet.bv_refl inf_le_right))

private theorem namedLabelFiber_preimage_singleton (Y label y : bSet B) :
    (⊤ : B) ≤ conceptPreimageValue label Y ({y} : bSet B) (namedLabelFiber Y label y) := by
  apply le_iInf
  intro x
  rw [namedLabelFiber_mem]
  apply le_inf
  · rw [← deduction,top_inf_eq]
    exact le_inf inf_le_left (le_iSup_of_le y (le_inf (bSet.mem_singleton_of_eq bSet.bv_refl) inf_le_right))
  · rw [← deduction,top_inf_eq]
    refine le_inf inf_le_left (inf_le_right.trans (iSup_le fun w => ?_))
    exact bSet.mem_congr (bSet.pair_congr bSet.bv_refl (bSet.eq_mem_singleton inf_le_left)) bSet.bv_refl inf_le_right

/-- A literal label fibre of a measurable concept is Borel whenever
the target label's singleton is Borel. -/
theorem namedLabelFiber_measurable_of_concept {G : B} {X σ τ f y : bSet B}
    (hf : G ≤ conceptMeasurableValue f X σ τ) (hy : G ≤ ({y} : bSet B) ∈ᴮ τ) :
    G ≤ namedLabelFiber X f y ∈ᴮ σ := by
  have hh := (le_inf (hf.trans (iInf_le _ ({y} : bSet B))) hy).trans bv_imp_elim
  refine hh.trans (iSup_le fun A => ?_)
  let D := (A ∈ᴮ σ) ⊓ conceptPreimageValue f X ({y} : bSet B) A
  have he : D ≤ A =ᴮ namedLabelFiber X f y := by
    apply bSet.subset_ext
    · apply namedEvent_subset_of_mem
      intro x
      have hu := (le_inf (inf_le_left.trans (inf_le_right.trans (iInf_le _ x) |>.trans biimp_mp))
        (inf_le_right : D ⊓ (x ∈ᴮ A) ≤ x ∈ᴮ A)).trans bv_imp_elim
      exact (le_inf (le_top.trans ((namedLabelFiber_preimage_singleton X f y).trans (iInf_le _ x) |>.trans biimp_mpr))
        hu).trans bv_imp_elim
    · apply namedEvent_subset_of_mem
      intro x
      have hu := (le_inf (le_top.trans ((namedLabelFiber_preimage_singleton X f y).trans (iInf_le _ x) |>.trans biimp_mp))
        (inf_le_right : D ⊓ (x ∈ᴮ namedLabelFiber X f y) ≤ x ∈ᴮ namedLabelFiber X f y)).trans bv_imp_elim
      exact (le_inf (inf_le_left.trans (inf_le_right.trans (iInf_le _ x) |>.trans biimp_mpr)) hu).trans bv_imp_elim
  exact bSet.mem_congr he bSet.bv_refl inf_le_left

#print axioms namedSingleton_measurable_of_countable_separation
#print axioms namedLabelFiber_measurable_of_concept
end A4CH
