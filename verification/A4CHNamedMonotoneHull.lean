import A4CHNamedMonotoneClassOps

/-! The smallest actual named monotone class and its closed
subfamilies under a fixed complement or intersection map. -/

open Lattice A4Borel
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private def inAllMonotoneClasses (X A U : bSet B) : B :=
  ⨅ M : bSet B, ((A ⊆ᴮ M) ⊓ namedMonotoneClassValue X M) ⟹ (U ∈ᴮ M)

def namedMonotoneHull (X A : bSet B) : bSet B :=
  bSet.subset.mk (u := bSet.bv_powerset X) (fun k => inAllMonotoneClasses X A ((bSet.bv_powerset X).func k))

private theorem namedMonotoneHull_mem (X A U : bSet B) :
    (U ∈ᴮ namedMonotoneHull X A) = (U ⊆ᴮ X) ⊓ inAllMonotoneClasses X A U := by
  unfold namedMonotoneHull
  have he : bSet.B_ext (inAllMonotoneClasses X A) :=
    bSet.B_ext_iInf (h := fun _ => bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := bSet.B_ext_mem_left))
  rw [comprehension_mem_value _ _ he]
  exact le_antisymm (le_inf (bSet.bv_powerset_spec.mpr inf_le_left) inf_le_right)
    (le_inf (bSet.bv_powerset_spec.mp inf_le_left) inf_le_right)

theorem namedMonotoneHull_contains {G : B} {X A : bSet B} (hA : G ≤ A ⊆ᴮ bSet.bv_powerset X) :
    G ≤ A ⊆ᴮ namedMonotoneHull X A := by
  apply namedEvent_subset_of_mem
  intro U
  rw [namedMonotoneHull_mem]
  refine le_inf (bSet.bv_powerset_spec.mpr (bSet.mem_of_mem_subset (inf_le_left.trans hA) inf_le_right)) ?_
  apply le_iInf
  intro M
  rw [← deduction]
  exact bSet.mem_of_mem_subset (inf_le_right.trans inf_le_left) (inf_le_left.trans inf_le_right)

theorem namedMonotoneHull_minimal {G : B} {X A M : bSet B}
    (hA : G ≤ A ⊆ᴮ M) (hM : G ≤ namedMonotoneClassValue X M) :
    G ≤ namedMonotoneHull X A ⊆ᴮ M := by
  apply namedEvent_subset_of_mem
  intro U
  rw [namedMonotoneHull_mem]
  exact (le_inf (inf_le_right.trans (inf_le_right.trans (iInf_le _ M)))
    (le_inf (inf_le_left.trans hA) (inf_le_left.trans hM))).trans bv_imp_elim

theorem namedMonotoneHull_monotone (X A : bSet B) :
    (⊤ : B) ≤ namedMonotoneClassValue X (namedMonotoneHull X A) := by
  let R := namedMonotoneHull X A
  have hSub : (⊤ : B) ≤ R ⊆ᴮ bSet.bv_powerset X := bSet.subset.mk_subset
  refine le_inf (le_inf hSub ?_) ?_
  · apply le_iInf
    intro E
    rw [← deduction,top_inf_eq]
    let D := (⨅ n : ℕ, E n ∈ᴮ R) ⊓ namedIncreasingValue E
    change D ≤ namedIndexedUnion E ∈ᴮ R
    have hE (n : ℕ) : D ≤ E n ∈ᴮ R := inf_le_left.trans (iInf_le _ n)
    rw [namedMonotoneHull_mem]
    refine le_inf ?_ (le_iInf fun M => ?_)
    · apply namedEvent_subset_of_mem
      intro z
      rw [namedIndexedUnion_mem,inf_iSup_eq']
      exact iSup_le fun n => bSet.mem_of_mem_subset
        (inf_le_left.trans (((hE n).trans_eq (namedMonotoneHull_mem X A (E n))).trans inf_le_left)) inf_le_right
    · rw [← deduction]
      let L := D ⊓ ((A ⊆ᴮ M) ⊓ namedMonotoneClassValue X M)
      have hAM : L ≤ A ⊆ᴮ M := inf_le_right.trans inf_le_left
      have hM : L ≤ namedMonotoneClassValue X M := inf_le_right.trans inf_le_right
      have hU (n : ℕ) : L ≤ E n ∈ᴮ M :=
        bSet.mem_of_mem_subset (namedMonotoneHull_minimal hAM hM) (inf_le_left.trans (hE n))
      exact namedIncreasingClosure_apply E (hM.trans (inf_le_left.trans inf_le_right)) hU
        (inf_le_left.trans inf_le_right)
  · apply le_iInf
    intro E
    rw [← deduction,top_inf_eq]
    let D := (⨅ n : ℕ, E n ∈ᴮ R) ⊓ namedDecreasingValue E
    change D ≤ namedHahnIntersection X E ∈ᴮ R
    have hE (n : ℕ) : D ≤ E n ∈ᴮ R := inf_le_left.trans (iInf_le _ n)
    rw [namedMonotoneHull_mem]
    refine le_inf bSet.subset.mk_subset (le_iInf fun M => ?_)
    rw [← deduction]
    let L := D ⊓ ((A ⊆ᴮ M) ⊓ namedMonotoneClassValue X M)
    have hAM : L ≤ A ⊆ᴮ M := inf_le_right.trans inf_le_left
    have hM : L ≤ namedMonotoneClassValue X M := inf_le_right.trans inf_le_right
    have hU (n : ℕ) : L ≤ E n ∈ᴮ M :=
      bSet.mem_of_mem_subset (namedMonotoneHull_minimal hAM hM) (inf_le_left.trans (hE n))
    exact namedDecreasingClosure_apply E (hM.trans inf_le_right) hU
      (inf_le_left.trans inf_le_right)

def namedMonotoneStablePart (M : bSet B) (F : bSet B → bSet B) : bSet B :=
  bSet.subset.mk (u := M) (fun i => F (M.func i) ∈ᴮ M)

theorem namedMonotoneStablePart_mem (M : bSet B) (F : bSet B → bSet B) (U : bSet B)
    (hF : bSet.B_congr F) :
    (U ∈ᴮ namedMonotoneStablePart M F) = ((U ∈ᴮ M) ⊓ (F U ∈ᴮ M)) :=
  comprehension_mem_value M _ (bSet.B_ext_term (fun V => V ∈ᴮ M) F bSet.B_ext_mem_left hF) U

private theorem stableHull_subset {G : B} {X M : bSet B} {F : bSet B → bSet B}
    (hM : G ≤ namedMonotoneClassValue X M) :
    G ≤ namedMonotoneStablePart M F ⊆ᴮ bSet.bv_powerset X :=
  (le_inf bSet.subset.mk_subset (hM.trans (inf_le_left.trans inf_le_left))).trans bSet.subset_trans

theorem namedStablePart_complement_monotone {G : B} {X M : bSet B}
    (hM : G ≤ namedMonotoneClassValue X M) :
    G ≤ namedMonotoneClassValue X (namedMonotoneStablePart M (namedRelativeComplement X)) := by
  let F := namedRelativeComplement X
  let R := namedMonotoneStablePart M F
  have hR (U : bSet B) : (U ∈ᴮ R) = (U ∈ᴮ M) ⊓ (F U ∈ᴮ M) :=
    namedMonotoneStablePart_mem M F U (fun h => namedComplement_congr h)
  have hInc := hM.trans (inf_le_left.trans inf_le_right)
  have hDec := hM.trans inf_le_right
  refine le_inf (le_inf (stableHull_subset hM) ?_) ?_
  · apply le_iInf
    intro E
    rw [← deduction,hR]
    let D := G ⊓ ((⨅ n : ℕ, E n ∈ᴮ R) ⊓ namedIncreasingValue E)
    have hDG : D ≤ G := inf_le_left
    have hE (n : ℕ) : D ≤ (E n ∈ᴮ M) ⊓ (F (E n) ∈ᴮ M) :=
      (inf_le_right.trans (inf_le_left.trans (iInf_le _ n))).trans_eq (hR (E n))
    have hS : D ≤ namedIncreasingValue E := inf_le_right.trans inf_le_right
    have hFs : D ≤ namedDecreasingValue (fun n => F (E n)) :=
      le_iInf fun n => namedComplement_anti (hS.trans (iInf_le _ n))
    have hL := namedDecreasingClosure_apply (fun n => F (E n)) (hDG.trans hDec)
      (fun n => (hE n).trans inf_le_right) hFs
    exact le_inf (namedIncreasingClosure_apply E (hDG.trans hInc) (fun n => (hE n).trans inf_le_left) hS)
      (bSet.mem_congr (bSet.bv_symm (le_top.trans (namedComplement_countableUnion X E))) bSet.bv_refl hL)
  · apply le_iInf
    intro E
    rw [← deduction,hR]
    let D := G ⊓ ((⨅ n : ℕ, E n ∈ᴮ R) ⊓ namedDecreasingValue E)
    have hDG : D ≤ G := inf_le_left
    have hE (n : ℕ) : D ≤ (E n ∈ᴮ M) ⊓ (F (E n) ∈ᴮ M) :=
      (inf_le_right.trans (inf_le_left.trans (iInf_le _ n))).trans_eq (hR (E n))
    have hS : D ≤ namedDecreasingValue E := inf_le_right.trans inf_le_right
    have hFs : D ≤ namedIncreasingValue (fun n => F (E n)) :=
      le_iInf fun n => namedComplement_anti (hS.trans (iInf_le _ n))
    have hL := namedIncreasingClosure_apply (fun n => F (E n)) (hDG.trans hInc)
      (fun n => (hE n).trans inf_le_right) hFs
    exact le_inf (namedDecreasingClosure_apply E (hDG.trans hDec) (fun n => (hE n).trans inf_le_left) hS)
      (bSet.mem_congr (bSet.bv_symm (le_top.trans (namedComplement_countableInter X E))) bSet.bv_refl hL)

theorem namedStablePart_intersection_monotone {G : B} {X M : bSet B} (U : bSet B)
    (hM : G ≤ namedMonotoneClassValue X M) :
    G ≤ namedMonotoneClassValue X (namedMonotoneStablePart M (namedEventIntersection U)) := by
  let F := namedEventIntersection U
  let R := namedMonotoneStablePart M F
  have hR (V : bSet B) : (V ∈ᴮ R) = (V ∈ᴮ M) ⊓ (F V ∈ᴮ M) :=
    namedMonotoneStablePart_mem M F V (fun h => namedIntersection_congr h)
  have hInc := hM.trans (inf_le_left.trans inf_le_right)
  have hDec := hM.trans inf_le_right
  refine le_inf (le_inf (stableHull_subset hM) ?_) ?_
  · apply le_iInf
    intro E
    rw [← deduction,hR]
    let D := G ⊓ ((⨅ n : ℕ, E n ∈ᴮ R) ⊓ namedIncreasingValue E)
    have hDG : D ≤ G := inf_le_left
    have hE (n : ℕ) : D ≤ (E n ∈ᴮ M) ⊓ (F (E n) ∈ᴮ M) :=
      (inf_le_right.trans (inf_le_left.trans (iInf_le _ n))).trans_eq (hR (E n))
    have hS : D ≤ namedIncreasingValue E := inf_le_right.trans inf_le_right
    have hFs : D ≤ namedIncreasingValue (fun n => F (E n)) :=
      le_iInf fun n => namedIntersection_mono (hS.trans (iInf_le _ n))
    have hL := namedIncreasingClosure_apply (fun n => F (E n)) (hDG.trans hInc)
      (fun n => (hE n).trans inf_le_right) hFs
    exact le_inf (namedIncreasingClosure_apply E (hDG.trans hInc) (fun n => (hE n).trans inf_le_left) hS)
      (bSet.mem_congr (bSet.bv_symm (le_top.trans (namedIntersection_countableUnion U E))) bSet.bv_refl hL)
  · apply le_iInf
    intro E
    rw [← deduction,hR]
    let D := G ⊓ ((⨅ n : ℕ, E n ∈ᴮ R) ⊓ namedDecreasingValue E)
    have hDG : D ≤ G := inf_le_left
    have hE (n : ℕ) : D ≤ (E n ∈ᴮ M) ⊓ (F (E n) ∈ᴮ M) :=
      (inf_le_right.trans (inf_le_left.trans (iInf_le _ n))).trans_eq (hR (E n))
    have hS : D ≤ namedDecreasingValue E := inf_le_right.trans inf_le_right
    have hFs : D ≤ namedDecreasingValue (fun n => F (E n)) :=
      le_iInf fun n => namedIntersection_mono (hS.trans (iInf_le _ n))
    have hL := namedDecreasingClosure_apply (fun n => F (E n)) (hDG.trans hDec)
      (fun n => (hE n).trans inf_le_right) hFs
    exact le_inf (namedDecreasingClosure_apply E (hDG.trans hDec) (fun n => (hE n).trans inf_le_left) hS)
      (bSet.mem_congr (bSet.bv_symm (le_top.trans (namedIntersection_countableInter X U E))) bSet.bv_refl hL)

#print axioms namedMonotoneHull_monotone
#print axioms namedStablePart_complement_monotone
#print axioms namedStablePart_intersection_monotone
end A4CH

