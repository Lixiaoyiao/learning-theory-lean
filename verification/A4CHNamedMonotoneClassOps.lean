import A4CHNamedHahnPartitions
import A4CHNamedProductSections

/-! Actual Boolean-valued monotone classes. The order and limit
operations are on named measurable sets, not on ground sets. -/

open Lattice A4Borel
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def namedIncreasingValue (E : ℕ → bSet B) : B := ⨅ n : ℕ, E n ⊆ᴮ E (n+1)
def namedDecreasingValue (E : ℕ → bSet B) : B := ⨅ n : ℕ, E (n+1) ⊆ᴮ E n

def namedIncreasingClosureValue (M : bSet B) : B :=
  ⨅ E : ℕ → bSet B, ((⨅ n : ℕ, E n ∈ᴮ M) ⊓ namedIncreasingValue E) ⟹
    (namedIndexedUnion E ∈ᴮ M)

def namedDecreasingClosureValue (X M : bSet B) : B :=
  ⨅ E : ℕ → bSet B, ((⨅ n : ℕ, E n ∈ᴮ M) ⊓ namedDecreasingValue E) ⟹
    (namedHahnIntersection X E ∈ᴮ M)

def namedMonotoneClassValue (X M : bSet B) : B :=
  (M ⊆ᴮ bSet.bv_powerset X) ⊓ namedIncreasingClosureValue M ⊓ namedDecreasingClosureValue X M

def namedMonotoneComplementValue (X M : bSet B) : B :=
  ⨅ U : bSet B, (U ∈ᴮ M) ⟹ (namedRelativeComplement X U ∈ᴮ M)

def namedMonotoneIntersectionValue (M : bSet B) : B :=
  ⨅ U : bSet B, ⨅ V : bSet B, ((U ∈ᴮ M) ⊓ (V ∈ᴮ M)) ⟹
    (namedEventIntersection U V ∈ᴮ M)

theorem namedIncreasingClosure_apply {G : B} {M : bSet B} (E : ℕ → bSet B)
    (h : G ≤ namedIncreasingClosureValue M) (hE : ∀ n, G ≤ E n ∈ᴮ M)
    (hInc : G ≤ namedIncreasingValue E) :
    G ≤ namedIndexedUnion E ∈ᴮ M :=
  (le_inf (h.trans (iInf_le _ E)) (le_inf (le_iInf hE) hInc)).trans bv_imp_elim

theorem namedDecreasingClosure_apply {G : B} {X M : bSet B} (E : ℕ → bSet B)
    (h : G ≤ namedDecreasingClosureValue X M) (hE : ∀ n, G ≤ E n ∈ᴮ M)
    (hDec : G ≤ namedDecreasingValue E) :
    G ≤ namedHahnIntersection X E ∈ᴮ M :=
  (le_inf (h.trans (iInf_le _ E)) (le_inf (le_iInf hE) hDec)).trans bv_imp_elim

theorem namedMonotoneComplement_apply {G : B} {X M U : bSet B}
    (h : G ≤ namedMonotoneComplementValue X M) (hU : G ≤ U ∈ᴮ M) :
    G ≤ namedRelativeComplement X U ∈ᴮ M :=
  (le_inf (h.trans (iInf_le _ U)) hU).trans bv_imp_elim

theorem namedMonotoneIntersection_apply {G : B} {M U V : bSet B}
    (h : G ≤ namedMonotoneIntersectionValue M) (hU : G ≤ U ∈ᴮ M) (hV : G ≤ V ∈ᴮ M) :
    G ≤ namedEventIntersection U V ∈ᴮ M :=
  (le_inf ((h.trans (iInf_le _ U)).trans (iInf_le _ V)) (le_inf hU hV)).trans bv_imp_elim

theorem namedComplement_anti {G : B} {X U V : bSet B} (h : G ≤ U ⊆ᴮ V) :
    G ≤ namedRelativeComplement X V ⊆ᴮ namedRelativeComplement X U := by
  apply namedEvent_subset_of_mem
  intro z
  rw [namedRelativeComplement_mem,namedRelativeComplement_mem]
  apply le_inf (inf_le_right.trans inf_le_left)
  rw [le_compl_iff_disjoint_right,disjoint_iff_inf_le]
  have hV := bSet.mem_of_mem_subset (inf_le_left.trans (inf_le_left.trans h))
    (inf_le_right : (G ⊓ ((z ∈ᴮ X) ⊓ (z ∈ᴮ V)ᶜ)) ⊓ (z ∈ᴮ U) ≤ z ∈ᴮ U)
  exact (le_inf hV (inf_le_left.trans (inf_le_right.trans inf_le_right))).trans inf_compl_eq_bot.le

theorem namedComplement_congr {G : B} {X U V : bSet B} (h : G ≤ U =ᴮ V) :
    G ≤ namedRelativeComplement X U =ᴮ namedRelativeComplement X V := by
  have hh := h.trans (bSet.subset_subset_of_eq U V)
  exact bSet.subset_ext (namedComplement_anti (hh.trans inf_le_right)) (namedComplement_anti (hh.trans inf_le_left))

theorem namedIntersection_mono {G : B} {A U V : bSet B} (h : G ≤ U ⊆ᴮ V) :
    G ≤ namedEventIntersection A U ⊆ᴮ namedEventIntersection A V := by
  apply namedEvent_subset_of_mem
  intro z
  rw [namedEventIntersection_mem,namedEventIntersection_mem]
  exact le_inf (inf_le_right.trans inf_le_left)
    (bSet.mem_of_mem_subset (inf_le_left.trans h) (inf_le_right.trans inf_le_right))

theorem namedIntersection_congr {G : B} {A U V : bSet B} (h : G ≤ U =ᴮ V) :
    G ≤ namedEventIntersection A U =ᴮ namedEventIntersection A V :=
  bSet.subset_ext (namedIntersection_mono (h.trans ((bSet.subset_subset_of_eq U V).trans inf_le_left)))
    (namedIntersection_mono (h.trans ((bSet.subset_subset_of_eq U V).trans inf_le_right)))

theorem namedIntersection_comm (A U : bSet B) :
    (⊤ : B) ≤ namedEventIntersection A U =ᴮ namedEventIntersection U A := by
  apply namedEvent_eq_of_mem
  intro z
  rw [namedEventIntersection_mem,namedEventIntersection_mem,inf_comm (z ∈ᴮ A) (z ∈ᴮ U)]

theorem namedIntersection_countableUnion (A : bSet B) (E : ℕ → bSet B) :
    (⊤ : B) ≤ namedEventIntersection A (namedIndexedUnion E) =ᴮ
      namedIndexedUnion (fun n => namedEventIntersection A (E n)) := by
  apply namedEvent_eq_of_mem
  intro z
  simp only [namedEventIntersection_mem,namedIndexedUnion_mem,inf_iSup_eq',top_inf_eq]

theorem namedIntersection_countableInter (X A : bSet B) (E : ℕ → bSet B) :
    (⊤ : B) ≤ namedEventIntersection A (namedHahnIntersection X E) =ᴮ
      namedHahnIntersection X (fun n => namedEventIntersection A (E n)) := by
  apply namedEvent_eq_of_mem
  intro z
  simp only [namedEventIntersection_mem,namedHahnIntersection_mem,top_inf_eq]
  apply le_antisymm
  · exact le_inf (inf_le_right.trans inf_le_left) (le_iInf fun n =>
      le_inf inf_le_left (inf_le_right.trans (inf_le_right.trans (iInf_le _ n))))
  · exact le_inf (inf_le_right.trans ((iInf_le _ 0).trans inf_le_left)) (le_inf inf_le_left
      (le_iInf fun n => inf_le_right.trans ((iInf_le _ n).trans inf_le_right)))

theorem namedComplement_countableInter (X : bSet B) (E : ℕ → bSet B) :
    (⊤ : B) ≤ namedRelativeComplement X (namedHahnIntersection X E) =ᴮ
      namedIndexedUnion (fun n => namedRelativeComplement X (E n)) := by
  apply namedEvent_eq_of_mem
  intro z
  simp only [namedRelativeComplement_mem,namedHahnIntersection_mem,namedIndexedUnion_mem,top_inf_eq]
  rw [compl_inf,inf_sup_left,inf_compl_eq_bot,bot_sup_eq,compl_iInf,inf_iSup_eq']

theorem namedComplement_countableUnion (X : bSet B) (E : ℕ → bSet B) :
    (⊤ : B) ≤ namedRelativeComplement X (namedIndexedUnion E) =ᴮ
      namedHahnIntersection X (fun n => namedRelativeComplement X (E n)) := by
  apply namedEvent_eq_of_mem
  intro z
  simp only [namedRelativeComplement_mem,namedHahnIntersection_mem,namedIndexedUnion_mem,top_inf_eq,compl_iSup]
  apply le_antisymm
  · exact le_inf inf_le_left (le_iInf fun n => le_inf inf_le_left (inf_le_right.trans (iInf_le _ n)))
  · exact le_inf inf_le_left (le_iInf fun n => inf_le_right.trans ((iInf_le _ n).trans inf_le_right))

/-- Complement closure and increasing limits already supply both
directions of the ordinary monotone-class closure conditions. -/
theorem namedMonotoneClass_of_complement_increasing {G : B} {X M : bSet B}
    (hSub : G ≤ M ⊆ᴮ bSet.bv_powerset X)
    (hCompl : G ≤ namedMonotoneComplementValue X M)
    (hInc : G ≤ namedIncreasingClosureValue M) :
    G ≤ namedMonotoneClassValue X M := by
  refine le_inf (le_inf hSub hInc) (le_iInf fun E => ?_)
  rw [← deduction]
  let D := G ⊓ ((⨅ n : ℕ, E n ∈ᴮ M) ⊓ namedDecreasingValue E)
  have hDG : D ≤ G := inf_le_left
  have hE (n : ℕ) : D ≤ E n ∈ᴮ M := inf_le_right.trans (inf_le_left.trans (iInf_le _ n))
  have hs : D ≤ namedIncreasingValue (fun n => namedRelativeComplement X (E n)) :=
    le_iInf fun n => namedComplement_anti (inf_le_right.trans (inf_le_right.trans (iInf_le _ n)))
  have hC := namedIncreasingClosure_apply (fun n => namedRelativeComplement X (E n))
    (hDG.trans hInc) (fun n => namedMonotoneComplement_apply (hDG.trans hCompl) (hE n)) hs
  exact namedMonotoneComplement_apply (hDG.trans hCompl) hC

#print axioms namedMonotoneClass_of_complement_increasing
end A4CH

