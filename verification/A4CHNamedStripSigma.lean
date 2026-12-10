import A4CHNamedTrainingGraphEventOps

/-! Actual inverse images under the projections of a named product.
For either coordinate the sets with measurable strips form a named sigma algebra. -/

open Lattice A4Borel
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def namedStripCarrier (left : Bool) (S X : bSet B) : bSet B := if left then S else X

def namedRawStrip (left : Bool) (S X U : bSet B) : bSet B :=
  if left then bSet.prod U X else bSet.prod S U

def namedClippedStrip (left : Bool) (S X U : bSet B) : bSet B :=
  namedEventIntersection (bSet.prod S X) (namedRawStrip left S X U)

private theorem namedStrip_mem_pair {S X u v : bSet B} :
    (bSet.pair u v ∈ᴮ bSet.prod S X) = (u ∈ᴮ S) ⊓ (v ∈ᴮ X) :=
  le_antisymm (le_inf (bSet.mem_left_of_prod_mem le_rfl) (bSet.mem_right_of_prod_mem le_rfl))
    (bSet.prod_mem inf_le_left inf_le_right)

theorem namedClippedStrip_exists_lookup (left : Bool) (S X w : bSet B) :
    ∃ a : bSet B, ((w ∈ᴮ bSet.prod S X) ≤ a ∈ᴮ namedStripCarrier left S X) ∧
      ∀ U : bSet B, (w ∈ᴮ namedClippedStrip left S X U) =
        (w ∈ᴮ bSet.prod S X) ⊓ (a ∈ᴮ U) := by
  let D := w ∈ᴮ bSet.prod S X
  obtain ⟨u,hu,v,hv,he⟩ := bSet.mem_prod_iff₂.mp (show D ≤ w ∈ᴮ bSet.prod S X from le_rfl)
  let a := if left then u else v
  have hAt : D ≤ a ∈ᴮ namedStripCarrier left S X := by cases left <;> exact (by first | exact hu | exact hv)
  refine ⟨a,hAt,fun U => ?_⟩
  have hP : D ⊓ (w ∈ᴮ namedRawStrip left S X U) = D ⊓ (bSet.pair u v ∈ᴮ namedRawStrip left S X U) :=
    le_antisymm (le_inf inf_le_left (bSet.mem_congr (inf_le_left.trans he) bSet.bv_refl inf_le_right))
      (le_inf inf_le_left (bSet.mem_congr (bSet.bv_symm (inf_le_left.trans he)) bSet.bv_refl inf_le_right))
  rw [namedClippedStrip,namedEventIntersection_mem,hP]
  cases left
  · simp only [namedRawStrip,Bool.false_eq_true,if_false,a,namedStrip_mem_pair]
    exact le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_right))
      (le_inf inf_le_left (le_inf (inf_le_left.trans hu) inf_le_right))
  · simp only [namedRawStrip,if_true,a,namedStrip_mem_pair]
    exact le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_left))
      (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans hv)))

theorem namedClippedStrip_eq_raw {D : B} (left : Bool) {S X U : bSet B}
    (hU : D ≤ U ⊆ᴮ namedStripCarrier left S X) :
    D ≤ namedClippedStrip left S X U =ᴮ namedRawStrip left S X U := by
  apply namedEvent_eq_of_mem
  intro w
  rw [namedClippedStrip,namedEventIntersection_mem]
  apply le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_right))
  refine le_inf inf_le_left (le_inf ?_ inf_le_right)
  cases left
  · change D ⊓ (w ∈ᴮ bSet.prod S U) ≤ w ∈ᴮ bSet.prod S X
    let H := D ⊓ (w ∈ᴮ bSet.prod S U)
    obtain ⟨s,hs,x,hx,he⟩ := bSet.mem_prod_iff₂.mp (inf_le_right : H ≤ w ∈ᴮ bSet.prod S U)
    exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl
      (bSet.prod_mem hs (bSet.mem_of_mem_subset (inf_le_left.trans hU) hx))
  · change D ⊓ (w ∈ᴮ bSet.prod U X) ≤ w ∈ᴮ bSet.prod S X
    let H := D ⊓ (w ∈ᴮ bSet.prod U X)
    obtain ⟨s,hs,x,hx,he⟩ := bSet.mem_prod_iff₂.mp (inf_le_right : H ≤ w ∈ᴮ bSet.prod U X)
    exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl
      (bSet.prod_mem (bSet.mem_of_mem_subset (inf_le_left.trans hU) hs) hx)

theorem namedClippedStrip_congr {D : B} (left : Bool) (S X : bSet B) {U V : bSet B}
    (he : D ≤ U =ᴮ V) : D ≤ namedClippedStrip left S X U =ᴮ namedClippedStrip left S X V := by
  apply namedEvent_eq_of_mem
  intro w
  obtain ⟨a,_,ha⟩ := namedClippedStrip_exists_lookup left S X w
  rw [ha,ha]
  apply le_antisymm
  · exact le_inf inf_le_left (le_inf (inf_le_right.trans inf_le_left)
      (bSet.mem_congr bSet.bv_refl (inf_le_left.trans he) (inf_le_right.trans inf_le_right)))
  · exact le_inf inf_le_left (le_inf (inf_le_right.trans inf_le_left)
      (bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans he)) (inf_le_right.trans inf_le_right)))

theorem namedClippedStrip_empty (left : Bool) (S X : bSet B) :
    (⊤ : B) ≤ namedClippedStrip left S X ∅ =ᴮ (∅ : bSet B) := by
  apply namedEvent_eq_of_mem
  intro w
  obtain ⟨a,_,ha⟩ := namedClippedStrip_exists_lookup left S X w
  have h (z : bSet B) : (z ∈ᴮ (∅ : bSet B)) = (⊥ : B) :=
    le_antisymm (bSet.bot_of_mem_empty le_rfl) bot_le
  rw [ha,h a,h w,inf_bot_eq]

theorem namedClippedStrip_complement (left : Bool) (S X U : bSet B) :
    (⊤ : B) ≤ namedClippedStrip left S X (namedRelativeComplement (namedStripCarrier left S X) U) =ᴮ
      namedRelativeComplement (bSet.prod S X) (namedClippedStrip left S X U) := by
  apply namedEvent_eq_of_mem
  intro w
  obtain ⟨a,h,ha⟩ := namedClippedStrip_exists_lookup left S X w
  simp only [top_inf_eq,ha,namedRelativeComplement_mem]
  rw [← inf_assoc,inf_eq_left.mpr h,compl_inf,inf_sup_left,inf_compl_eq_bot,bot_sup_eq]

theorem namedClippedStrip_indexedUnion {I : Type} (left : Bool) (S X : bSet B) (E : I → bSet B) :
    (⊤ : B) ≤ namedClippedStrip left S X (namedIndexedUnion E) =ᴮ
      namedIndexedUnion (fun i => namedClippedStrip left S X (E i)) := by
  apply namedEvent_eq_of_mem
  intro w
  obtain ⟨a,_,ha⟩ := namedClippedStrip_exists_lookup left S X w
  simp only [top_inf_eq,ha,namedIndexedUnion_mem]
  rw [inf_iSup_eq']

def namedMeasurableStripFamily (left : Bool) (S X J : bSet B) : bSet B :=
  let P := bSet.bv_powerset (namedStripCarrier left S X)
  bSet.subset.mk (u := P) (fun i => namedClippedStrip left S X (P.func i) ∈ᴮ J)

theorem namedMeasurableStripFamily_mem (left : Bool) (S X J U : bSet B) :
    (U ∈ᴮ namedMeasurableStripFamily left S X J) =
      (U ∈ᴮ bSet.bv_powerset (namedStripCarrier left S X)) ⊓ (namedClippedStrip left S X U ∈ᴮ J) :=
  comprehension_mem_value _ _ (bSet.B_ext_term _ _ bSet.B_ext_mem_left
    (fun h => namedClippedStrip_congr left S X h)) U

private theorem namedStripRelativeComplement_of_value {G : B} {X U V : bSet B}
    (hV : G ≤ relativeComplementValue X U V) : G ≤ V =ᴮ namedRelativeComplement X U := by
  apply bSet.subset_ext
  · apply namedEvent_subset_of_mem
    intro z
    rw [namedRelativeComplement_mem]
    have hX : G ⊓ (z ∈ᴮ V) ≤ z ∈ᴮ X :=
      bSet.mem_of_mem_subset (inf_le_left.trans (hV.trans inf_le_left)) inf_le_right
    have h := (le_inf (inf_le_left.trans (hV.trans (inf_le_right.trans (iInf_le _ z)))) hX).trans bv_imp_elim
    exact le_inf hX ((le_inf (h.trans biimp_mp) inf_le_right).trans bv_imp_elim)
  · apply namedEvent_subset_of_mem
    intro z
    rw [namedRelativeComplement_mem]
    have hX : G ⊓ ((z ∈ᴮ X) ⊓ (z ∈ᴮ U)ᶜ) ≤ z ∈ᴮ X := inf_le_right.trans inf_le_left
    have h := (le_inf (inf_le_left.trans (hV.trans (inf_le_right.trans (iInf_le _ z)))) hX).trans bv_imp_elim
    exact (le_inf (h.trans biimp_mpr) (inf_le_right.trans inf_le_right)).trans bv_imp_elim

set_option maxHeartbeats 900000 in
/-- Pulling an arbitrary named joint sigma algebra back along either
projection's strip map gives an actual sigma algebra on that factor. -/
theorem namedMeasurableStripFamily_sigma {G : B} (left : Bool) {S X J : bSet B}
    (hJ : G ≤ sigmaFamilyValue (bSet.prod S X) J) :
    G ≤ sigmaFamilyValue (namedStripCarrier left S X) (namedMeasurableStripFamily left S X J) := by
  let C := namedStripCarrier left S X
  let W := namedMeasurableStripFamily left S X J
  let Z := bSet.prod S X
  let P := namedClippedStrip left S X
  have he (U : bSet B) : (U ∈ᴮ W) = (U ∈ᴮ bSet.bv_powerset C) ⊓ (P U ∈ᴮ J) :=
    namedMeasurableStripFamily_mem left S X J U
  refine le_inf (le_inf (le_inf bSet.subset.mk_subset ?_) ?_) ?_
  · rw [he ∅]
    exact le_inf (bSet.bv_powerset_spec.mp bSet.empty_subset)
      (bSet.mem_congr (bSet.bv_symm (le_top.trans (namedClippedStrip_empty left S X))) bSet.bv_refl
        (hJ.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))))
  · apply le_iInf
    intro U
    apply le_iInf
    intro V
    rw [← deduction]
    let D := G ⊓ ((U ∈ᴮ W) ⊓ relativeComplementValue C U V)
    have hV : D ≤ relativeComplementValue C U V := inf_le_right.trans inf_le_right
    have hU : D ≤ P U ∈ᴮ J := ((inf_le_right.trans inf_le_left : D ≤ U ∈ᴮ W).trans_eq (he U)).trans inf_le_right
    have hEq : D ≤ P V =ᴮ namedRelativeComplement Z (P U) :=
      bSet.bv_trans (namedClippedStrip_congr left S X (namedStripRelativeComplement_of_value hV))
        (le_top.trans (namedClippedStrip_complement left S X U))
    rw [he V]
    exact le_inf (bSet.bv_powerset_spec.mp (hV.trans inf_le_left))
      (bSet.mem_congr (bSet.bv_symm hEq) bSet.bv_refl (namedRelativeComplement_sigma (inf_le_left.trans hJ) hU))
  · apply le_iInf
    intro f
    apply le_iInf
    intro U
    rw [← deduction]
    let D := G ⊓ (bSet.is_func' bSet.omega W f ⊓ seqUnionValue W f U)
    have hF : D ≤ bSet.is_func' bSet.omega W f := inf_le_right.trans inf_le_left
    have hU : D ≤ seqUnionValue W f U := inf_le_right.trans inf_le_right
    obtain ⟨E,hE⟩ := read_named_sequence hF
    have hE' (i : ℕ) : D ≤ (E i ∈ᴮ bSet.bv_powerset C) ⊓ (P (E i) ∈ᴮ J) :=
      ((hE i).trans inf_le_left).trans_eq (he _)
    have hUe := namedSeqUnion_lookup E hE hF hU
    have hUS : D ≤ U ⊆ᴮ C := by
      apply namedEvent_subset_of_mem
      intro z
      have hz := bSet.mem_congr bSet.bv_refl (inf_le_left.trans hUe)
        (inf_le_right : D ⊓ (z ∈ᴮ U) ≤ z ∈ᴮ U)
      rw [namedIndexedUnion_mem] at hz
      refine (le_inf inf_le_left hz).trans ?_
      rw [inf_iSup_eq']
      exact iSup_le fun i => bSet.mem_of_mem_subset (inf_le_left.trans (bSet.bv_powerset_spec.mpr
        ((hE' i).trans inf_le_left))) inf_le_right
    have hePU : D ≤ P U =ᴮ namedIndexedUnion (fun i => P (E i)) :=
      bSet.bv_trans (namedClippedStrip_congr left S X hUe)
        (le_top.trans (namedClippedStrip_indexedUnion left S X E))
    rw [he U]
    exact le_inf (bSet.bv_powerset_spec.mp hUS)
      (bSet.mem_congr (bSet.bv_symm hePU) bSet.bv_refl
        (namedIndexedUnion_sigma (fun i => P (E i)) (inf_le_left.trans hJ) (fun i => (hE' i).trans inf_le_right)))

#print axioms namedClippedStrip_eq_raw
#print axioms namedMeasurableStripFamily_sigma
end A4CH
