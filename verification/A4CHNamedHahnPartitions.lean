import A4CHNamedHahnCountableSlack

/-! Countable Boolean covers can be refined into measurable, disjoint
named pieces, in their natural order. -/

open Lattice A4Borel
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem prefixBits_succ (f : ℕ → B) (n : ℕ) :
    (⨆ j : Fin (n+1), f j.val) = (⨆ j : Fin n, f j.val) ⊔ f n := by
  apply le_antisymm
  · apply iSup_le
    intro i
    exact Fin.lastCases le_sup_right (fun j => (le_iSup (fun j : Fin n => f j.val) j).trans le_sup_left) i
  · exact sup_le (iSup_le fun i => le_iSup (fun j : Fin (n+1) => f j.val) i.castSucc)
      (le_iSup (fun j : Fin (n+1) => f j.val) (Fin.last n))

private theorem firstTrueBits (f : ℕ → B) :
    (⨆ j : ℕ, f j) ≤ ⨆ j : ℕ, f j ⊓ (⨆ i : Fin j, f i.val)ᶜ := by
  let d := ⨆ j : ℕ, f j ⊓ (⨆ i : Fin j, f i.val)ᶜ
  have hP (n : ℕ) : (⨆ j : Fin n, f j.val) ≤ d := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [prefixBits_succ]
      apply sup_le ih
      let p := ⨆ j : Fin n, f j.val
      have hEq : f n = (f n ⊓ p) ⊔ (f n ⊓ pᶜ) := by
        rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
      rw [hEq]
      exact sup_le (inf_le_right.trans ih) (le_iSup_of_le n le_rfl)
  exact iSup_le fun n => (le_iSup (fun j : Fin (n+1) => f j.val) (Fin.last n)).trans (hP (n+1))

/-- The pieces are explicit differences between the current covering event
and the union of its predecessors, all restricted to the set being covered. -/
theorem exists_named_disjoint_refinement_of_cover {G : B} {X σ U : bSet B} (F : ℕ → bSet B)
    (hS : G ≤ sigmaFamilyValue X σ) (hU : G ≤ U ∈ᴮ σ)
    (hF : ∀ n, G ≤ F n ∈ᴮ σ) (hCover : G ≤ U ⊆ᴮ namedIndexedUnion F) :
    ∃ E : ℕ → bSet B, (∀ n, G ≤ E n ∈ᴮ σ) ∧
      (∀ n, G ≤ E n ⊆ᴮ F n) ∧
      (∀ n, G ≤ E n ⊆ᴮ U) ∧
      (∀ i j, i ≠ j → G ≤ namedDisjointValue (E i) (E j)) ∧
      G ≤ namedIndexedUnion E =ᴮ U := by
  let E (n : ℕ) := namedRelativeComplement (namedEventIntersection U (F n)) (namedChargePrefix F n)
  have he (z : bSet B) (n : ℕ) :
      (z ∈ᴮ E n) = ((z ∈ᴮ U) ⊓ (z ∈ᴮ F n)) ⊓ (⨆ i : Fin n, z ∈ᴮ F i.val)ᶜ := by
    unfold E
    rw [namedRelativeComplement_mem,namedEventIntersection_mem,namedChargePrefix_mem]
  refine ⟨E,?_,?_,?_,?_,?_⟩
  · intro n
    exact namedEventDifference_sigma hS (namedEventIntersection_sigma hS hU (hF n))
      (namedChargePrefix_sigma F n hS hF)
  · intro n
    exact namedEvent_subset_of_mem fun z => by rw [he]; exact inf_le_right.trans (inf_le_left.trans inf_le_right)
  · intro n
    exact namedEvent_subset_of_mem fun z => by rw [he]; exact inf_le_right.trans (inf_le_left.trans inf_le_left)
  · intro i j hij
    unfold namedDisjointValue
    apply le_iInf
    intro z
    rw [← deduction,he,he]
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have ha : (z ∈ᴮ F i) ≤ ⨆ k : Fin j, z ∈ᴮ F k.val := le_iSup_of_le (⟨i,hlt⟩ : Fin j) le_rfl
      exact (le_inf (inf_le_right.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)) |>.trans ha)
        (inf_le_right.trans (inf_le_right.trans inf_le_right))).trans inf_compl_eq_bot.le
    · have ha : (z ∈ᴮ F j) ≤ ⨆ k : Fin i, z ∈ᴮ F k.val := le_iSup_of_le (⟨j,hlt⟩ : Fin i) le_rfl
      exact (le_inf (inf_le_right.trans (inf_le_right.trans (inf_le_left.trans inf_le_right)) |>.trans ha)
        (inf_le_right.trans (inf_le_left.trans inf_le_right))).trans inf_compl_eq_bot.le
  · apply bSet.subset_ext
    · apply namedEvent_subset_of_mem
      intro z
      rw [namedIndexedUnion_mem,inf_iSup_eq']
      exact iSup_le fun n => by rw [he]; exact inf_le_right.trans (inf_le_left.trans inf_le_left)
    · apply namedEvent_subset_of_mem
      intro z
      have hAt : G ⊓ (z ∈ᴮ U) ≤ ⨆ n : ℕ, z ∈ᴮ F n := by
        rw [← namedIndexedUnion_mem]
        exact bSet.mem_of_mem_subset (inf_le_left.trans hCover) inf_le_right
      refine (le_inf le_rfl (hAt.trans (firstTrueBits (fun n => z ∈ᴮ F n)))).trans ?_
      rw [inf_iSup_eq',namedIndexedUnion_mem]
      apply iSup_le
      intro n
      rw [← inf_assoc]
      apply le_iSup_of_le n
      rw [he]
      exact le_inf
        (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_right)) (inf_le_left.trans inf_le_right))
        inf_le_right

/-- The named intersection of a countable family, relative to its
measurable ambient set. -/
def namedHahnIntersection (X : bSet B) (F : ℕ → bSet B) : bSet B :=
  namedRelativeComplement X (namedIndexedUnion fun n => namedRelativeComplement X (F n))

theorem namedHahnIntersection_sigma {G : B} {X σ : bSet B} (F : ℕ → bSet B)
    (hS : G ≤ sigmaFamilyValue X σ) (hF : ∀ n, G ≤ F n ∈ᴮ σ) :
    G ≤ namedHahnIntersection X F ∈ᴮ σ :=
  namedRelativeComplement_sigma hS (namedIndexedUnion_sigma _ hS
    (fun n => namedRelativeComplement_sigma hS (hF n)))

theorem namedHahnIntersection_mem (X : bSet B) (F : ℕ → bSet B) (z : bSet B) :
    (z ∈ᴮ namedHahnIntersection X F) = (z ∈ᴮ X) ⊓ (⨅ n : ℕ, z ∈ᴮ F n) := by
  unfold namedHahnIntersection
  rw [namedRelativeComplement_mem,namedIndexedUnion_mem,compl_iSup]
  simp only [namedRelativeComplement_mem,compl_inf,compl_compl]
  rw [← sup_iInf_eq',inf_sup_left,inf_compl_eq_bot,bot_sup_eq]

#print axioms exists_named_disjoint_refinement_of_cover
end A4CH

