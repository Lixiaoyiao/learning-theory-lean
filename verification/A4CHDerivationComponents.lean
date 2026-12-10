import A4CHWellFoundedDerivation

/-! Countable derivation grafting uses disjoint named dependency components.
The same lemma applies to any ground indexing type. -/

open Lattice
open scoped Flypitch bSet

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- The actual named union of a ground-indexed family of named sets. -/
def namedIndexedUnion {α : Type} (family : α → bSet B) : bSet B :=
  bSet.bv_union (bSet.check'' family)

theorem namedIndexedUnion_mem {α : Type} (family : α → bSet B) (z : bSet B) :
    (z ∈ᴮ namedIndexedUnion family) = ⨆ i : α, z ∈ᴮ family i := by
  unfold namedIndexedUnion
  have he : (z ∈ᴮ bSet.bv_union (bSet.check'' family)) =
      ⨆ C : bSet B, (C ∈ᴮ bSet.check'' family) ⊓ (z ∈ᴮ C) :=
    le_antisymm (bSet.mem_bv_union_iff.mp le_rfl) (bSet.mem_bv_union_iff.mpr le_rfl)
  rw [he,← bSet.bounded_exists (v := bSet.check'' family) (ϕ := fun C => z ∈ᴮ C)
    (h_congr := bSet.B_ext_mem_right)]
  simp only [bSet.check''_type,bSet.check''_bval,bSet.check''_func,top_inf_eq]

private def minimalPoint (S edges a : bSet B) : B :=
  ⨅ b : bSet B, (b ∈ᴮ S) ⟹ (bSet.pair b a ∈ᴮ edges)ᶜ

private theorem force_negated {a p : B} (h : a ⊓ p ≤ ⊥) : a ≤ pᶜ := by
  rw [le_compl_iff_disjoint_right,disjoint_iff_inf_le]
  exact h

/-- Well-founded components can be combined as long as a predecessor
of a node stays in its component and uses that component's edge. -/
theorem wellFoundedDependency_of_components {α : Type} {Γ : B} {nodes edges : bSet B}
    (N E : α → bSet B) (hWF : ∀ i, Γ ≤ wellFoundedDependencyValue (N i) (E i))
    (hCover : ∀ z : bSet B, Γ ⊓ (z ∈ᴮ nodes) ≤ ⨆ i : α, z ∈ᴮ N i)
    (hEdge : ∀ (i : α) (b a : bSet B),
      Γ ⊓ (a ∈ᴮ N i) ⊓ (bSet.pair b a ∈ᴮ edges) ≤ (b ∈ᴮ N i) ⊓ (bSet.pair b a ∈ᴮ E i)) :
    Γ ≤ wellFoundedDependencyValue nodes edges := by
  unfold wellFoundedDependencyValue
  apply le_iInf
  intro S
  rw [← deduction,← deduction]
  let Δ := Γ ⊓ (S ⊆ᴮ nodes) ⊓ (⨆ z : bSet B, z ∈ᴮ S)
  change Δ ≤ ⨆ a : bSet B, (a ∈ᴮ S) ⊓ minimalPoint S edges a
  have hΓ : Δ ≤ Γ := inf_le_left.trans inf_le_left
  have hS : Δ ≤ S ⊆ᴮ nodes := inf_le_left.trans inf_le_right
  refine (le_inf le_rfl (show Δ ≤ ⨆ z : bSet B, z ∈ᴮ S from inf_le_right)).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro z
  let Ζ := Δ ⊓ (z ∈ᴮ S)
  have hz : Ζ ≤ z ∈ᴮ nodes := bSet.mem_of_mem_subset (inf_le_left.trans hS) inf_le_right
  have hi : Ζ ≤ ⨆ i : α, z ∈ᴮ N i := (le_inf (inf_le_left.trans hΓ) hz).trans (hCover z)
  refine (le_inf le_rfl hi).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro i
  let Θ := Ζ ⊓ (z ∈ᴮ N i)
  let S' := S ∩ᴮ N i
  have hΓθ : Θ ≤ Γ := inf_le_left.trans (inf_le_left.trans hΓ)
  have hz' : Θ ≤ z ∈ᴮ S' := bSet.mem_binary_inter_iff.mpr ⟨inf_le_left.trans inf_le_right,inf_le_right⟩
  have hAt : Θ ≤ (S' ⊆ᴮ N i) ⟹ ((⨆ b : bSet B, b ∈ᴮ S') ⟹
      (⨆ a : bSet B, (a ∈ᴮ S') ⊓ minimalPoint S' (E i) a)) :=
    hΓθ.trans ((hWF i).trans (iInf_le _ S'))
  have hMin : Θ ≤ ⨆ a : bSet B, (a ∈ᴮ S') ⊓ minimalPoint S' (E i) a :=
    (le_inf ((le_inf hAt bSet.binary_inter_subset_right).trans bv_imp_elim)
      (le_iSup_of_le z hz')).trans bv_imp_elim
  refine (le_inf le_rfl hMin).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro a
  let Ξ := Θ ⊓ ((a ∈ᴮ S') ⊓ minimalPoint S' (E i) a)
  have ha : Ξ ≤ a ∈ᴮ S' := inf_le_right.trans inf_le_left
  have haS : Ξ ≤ a ∈ᴮ S := (bSet.mem_binary_inter_iff.mp ha).1
  have haN : Ξ ≤ a ∈ᴮ N i := (bSet.mem_binary_inter_iff.mp ha).2
  apply le_iSup_of_le a
  apply le_inf haS
  apply le_iInf
  intro b
  rw [← deduction]
  apply force_negated
  let Ω := (Ξ ⊓ (b ∈ᴮ S)) ⊓ (bSet.pair b a ∈ᴮ edges)
  have hLow : Ω ≤ (b ∈ᴮ N i) ⊓ (bSet.pair b a ∈ᴮ E i) :=
    (le_inf (le_inf (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans hΓθ)))
      (inf_le_left.trans (inf_le_left.trans haN))) inf_le_right).trans (hEdge i b a)
  have hbS' : Ω ≤ b ∈ᴮ S' := bSet.mem_binary_inter_iff.mpr ⟨inf_le_left.trans inf_le_right,hLow.trans inf_le_left⟩
  have hAt' : minimalPoint S' (E i) a ≤ (b ∈ᴮ S') ⟹ (bSet.pair b a ∈ᴮ E i)ᶜ :=
    iInf_le (fun b : bSet B => (b ∈ᴮ S') ⟹ (bSet.pair b a ∈ᴮ E i)ᶜ) b
  have hCond : Ω ≤ (b ∈ᴮ S') ⟹ (bSet.pair b a ∈ᴮ E i)ᶜ :=
    (inf_le_left.trans (inf_le_left.trans (inf_le_right.trans inf_le_right))).trans hAt'
  exact bv_absurd _ (hLow.trans inf_le_right) ((le_inf hCond hbS').trans bv_imp_elim)

/-- The actual disjoint sum of typed internally well-founded dependency
relations is internally well-founded. -/
theorem wellFoundedDependency_disjoint_union {α : Type} {Γ : B} (N E : α → bSet B)
    (hWF : ∀ i, Γ ≤ wellFoundedDependencyValue (N i) (E i))
    (hTyped : ∀ i, Γ ≤ E i ⊆ᴮ bSet.prod (N i) (N i))
    (hDisjoint : ∀ i j, i ≠ j → ∀ a : bSet B, Γ ⊓ (a ∈ᴮ N i) ⊓ (a ∈ᴮ N j) ≤ ⊥) :
    Γ ≤ wellFoundedDependencyValue (namedIndexedUnion N) (namedIndexedUnion E) := by
  apply wellFoundedDependency_of_components N E hWF
  · intro z
    rw [namedIndexedUnion_mem]
    exact inf_le_right
  · intro i b a
    rw [namedIndexedUnion_mem,inf_iSup_eq']
    apply iSup_le
    intro j
    let Δ := (Γ ⊓ (a ∈ᴮ N i)) ⊓ (bSet.pair b a ∈ᴮ E j)
    have hp : Δ ≤ bSet.pair b a ∈ᴮ bSet.prod (N j) (N j) :=
      bSet.mem_of_mem_subset (inf_le_left.trans (inf_le_left.trans (hTyped j))) inf_le_right
    have hTypedPair := bSet.mem_prod_iff.mp hp
    by_cases hij : i = j
    · subst j
      exact le_inf hTypedPair.1 inf_le_right
    · exact ((le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right))
        hTypedPair.2).trans (hDisjoint i j hij a)).trans bot_le

/-- Adding roots preserves well-foundedness when all predecessors still
lie in the old carrier, and every dependency ending at an old node is old. -/
theorem wellFoundedDependency_extension_above {Γ : B} {N E nodes edges : bSet B}
    (hWF : Γ ≤ wellFoundedDependencyValue N E)
    (hSource : ∀ b a : bSet B, Γ ⊓ (bSet.pair b a ∈ᴮ edges) ≤ b ∈ᴮ N)
    (hOld : ∀ b a : bSet B, Γ ⊓ (a ∈ᴮ N) ⊓ (bSet.pair b a ∈ᴮ edges) ≤ bSet.pair b a ∈ᴮ E) :
    Γ ≤ wellFoundedDependencyValue nodes edges := by
  unfold wellFoundedDependencyValue
  apply le_iInf
  intro S
  rw [← deduction,← deduction]
  let Δ := Γ ⊓ (S ⊆ᴮ nodes) ⊓ (⨆ z : bSet B, z ∈ᴮ S)
  let S' := S ∩ᴮ N
  let hasOld : B := ⨆ b : bSet B, b ∈ᴮ S'
  have hΓ : Δ ≤ Γ := inf_le_left.trans inf_le_left
  change Δ ≤ ⨆ a : bSet B, (a ∈ᴮ S) ⊓ minimalPoint S edges a
  have hTop : Δ ≤ hasOld ⊔ hasOldᶜ := by rw [sup_compl_eq_top]; exact le_top
  refine (le_inf le_rfl hTop).trans ?_
  rw [inf_sup_left]
  apply sup_le
  · let Θ := Δ ⊓ hasOld
    have hΓθ : Θ ≤ Γ := inf_le_left.trans hΓ
    have hAt : Θ ≤ (S' ⊆ᴮ N) ⟹ (hasOld ⟹ (⨆ a : bSet B, (a ∈ᴮ S') ⊓ minimalPoint S' E a)) :=
      hΓθ.trans (hWF.trans (iInf_le _ S'))
    have hMin : Θ ≤ ⨆ a : bSet B, (a ∈ᴮ S') ⊓ minimalPoint S' E a :=
      (le_inf ((le_inf hAt bSet.binary_inter_subset_right).trans bv_imp_elim) inf_le_right).trans bv_imp_elim
    refine (le_inf le_rfl hMin).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro a
    let Ξ := Θ ⊓ ((a ∈ᴮ S') ⊓ minimalPoint S' E a)
    have ha : Ξ ≤ a ∈ᴮ S' := inf_le_right.trans inf_le_left
    have haS : Ξ ≤ a ∈ᴮ S := (bSet.mem_binary_inter_iff.mp ha).1
    have haN : Ξ ≤ a ∈ᴮ N := (bSet.mem_binary_inter_iff.mp ha).2
    apply le_iSup_of_le a
    apply le_inf haS
    apply le_iInf
    intro b
    rw [← deduction]
    apply force_negated
    let Ω := (Ξ ⊓ (b ∈ᴮ S)) ⊓ (bSet.pair b a ∈ᴮ edges)
    have hΓΩ : Ω ≤ Γ := inf_le_left.trans (inf_le_left.trans (inf_le_left.trans hΓθ))
    have hN : Ω ≤ b ∈ᴮ N := (le_inf hΓΩ inf_le_right).trans (hSource b a)
    have hE : Ω ≤ bSet.pair b a ∈ᴮ E := (le_inf
      (le_inf hΓΩ (inf_le_left.trans (inf_le_left.trans haN))) inf_le_right).trans (hOld b a)
    have hb : Ω ≤ b ∈ᴮ S' := bSet.mem_binary_inter_iff.mpr ⟨inf_le_left.trans inf_le_right,hN⟩
    have ht : minimalPoint S' E a ≤ (b ∈ᴮ S') ⟹ (bSet.pair b a ∈ᴮ E)ᶜ :=
      iInf_le (fun b : bSet B => (b ∈ᴮ S') ⟹ (bSet.pair b a ∈ᴮ E)ᶜ) b
    have hCond : Ω ≤ (b ∈ᴮ S') ⟹ (bSet.pair b a ∈ᴮ E)ᶜ :=
      (inf_le_left.trans (inf_le_left.trans (inf_le_right.trans inf_le_right))).trans ht
    exact bv_absurd _ hE ((le_inf hCond hb).trans bv_imp_elim)
  · let Θ := Δ ⊓ hasOldᶜ
    have hn : Θ ≤ ⨆ a : bSet B, a ∈ᴮ S := inf_le_left.trans inf_le_right
    refine (le_inf le_rfl hn).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro a
    apply le_iSup_of_le a
    apply le_inf inf_le_right
    apply le_iInf
    intro b
    rw [← deduction]
    apply force_negated
    let Ω := ((Θ ⊓ (a ∈ᴮ S)) ⊓ (b ∈ᴮ S)) ⊓ (bSet.pair b a ∈ᴮ edges)
    have hΘ : Ω ≤ Θ := inf_le_left.trans (inf_le_left.trans inf_le_left)
    have hOldB : Ω ≤ b ∈ᴮ N := (le_inf (hΘ.trans (inf_le_left.trans hΓ)) inf_le_right).trans (hSource b a)
    have hb : Ω ≤ b ∈ᴮ S' := bSet.mem_binary_inter_iff.mpr ⟨inf_le_left.trans inf_le_right,hOldB⟩
    exact bv_absurd _ (hb.trans (le_iSup (fun b : bSet B => b ∈ᴮ S') b)) (hΘ.trans inf_le_right)

/-- The dependency relation obtained by adding the selected children
of a fresh root to an existing derivation. -/
def namedAdjoinedRootEdges (E children root : bSet B) : bSet B :=
  namedIndexedUnion (fun b : Bool => cond b (bSet.prod children ({root} : bSet B)) E)

theorem namedAdjoinedRootEdges_mem (E children root p : bSet B) :
    (p ∈ᴮ namedAdjoinedRootEdges E children root) =
      (p ∈ᴮ E) ⊔ (p ∈ᴮ bSet.prod children ({root} : bSet B)) := by
  rw [namedAdjoinedRootEdges,namedIndexedUnion_mem,iSup_bool_eq]
  first | rfl | exact sup_comm _ _

/-- Adjoining a fresh root with any subset of the old nodes as its
children produces an actual internally well-founded graph. -/
theorem wellFoundedDependency_adjoin_root {Γ : B} {N E children r : bSet B}
    (hWF : Γ ≤ wellFoundedDependencyValue N E) (hTyped : Γ ≤ E ⊆ᴮ bSet.prod N N)
    (hChildren : Γ ≤ children ⊆ᴮ N) (hFresh : Γ ≤ (r ∈ᴮ N)ᶜ) :
    Γ ≤ wellFoundedDependencyValue (bSet.insert1 r N) (namedAdjoinedRootEdges E children r) := by
  apply wellFoundedDependency_extension_above hWF
  · intro b a
    rw [namedAdjoinedRootEdges_mem,inf_sup_left]
    apply sup_le
    · exact (bSet.mem_prod_iff.mp (bSet.mem_of_mem_subset (inf_le_left.trans hTyped) inf_le_right)).1
    · exact bSet.mem_of_mem_subset (inf_le_left.trans hChildren) (bSet.mem_prod_iff.mp inf_le_right).1
  · intro b a
    rw [namedAdjoinedRootEdges_mem,inf_sup_left]
    apply sup_le inf_le_right
    let Δ := Γ ⊓ (a ∈ᴮ N) ⊓ (bSet.pair b a ∈ᴮ bSet.prod children ({r} : bSet B))
    have hΓ : Δ ≤ Γ := inf_le_left.trans inf_le_left
    have ha : Δ ≤ a ∈ᴮ N := inf_le_left.trans inf_le_right
    have hPair : Δ ≤ bSet.pair b a ∈ᴮ bSet.prod children ({r} : bSet B) := inf_le_right
    have har : Δ ≤ a =ᴮ r := bSet.bv_symm (bSet.eq_of_mem_singleton (bSet.mem_prod_iff.mp hPair).2)
    have hMem : Δ ≤ r ∈ᴮ N := bSet.mem_congr har bSet.bv_refl ha
    exact (bv_absurd (r ∈ᴮ N) hMem (hΓ.trans hFresh)).trans bot_le

#print axioms namedIndexedUnion_mem
#print axioms wellFoundedDependency_disjoint_union
#print axioms wellFoundedDependency_extension_above
#print axioms wellFoundedDependency_adjoin_root

end A4CH
