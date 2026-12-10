import A4CHNamedOmegaScoreTable

/-! Graphs of actual named injections from separated checked indices.
The output names may be mixed, provided their separation is forced on
the condition in question. -/

open Lattice
open scoped bSet Flypitch

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private def atomicPairList {I : Type} (k v : I → bSet B) : bSet B :=
  namedSetTable k (fun i => ({v i} : bSet B))

private theorem atomicPairList_pair {I : Type} (k v : I → bSet B) (x y : bSet B) :
    (bSet.pair x y ∈ᴮ atomicPairList k v) = ⨆ i : I, (x =ᴮ k i) ⊓ (y =ᴮ v i) := by
  rw [atomicPairList,namedSetTable_pair]
  apply iSup_congr
  intro i
  have he : (y ∈ᴮ (∅ : bSet B)) = ⊥ := bot_unique (bSet.bot_of_mem_empty le_rfl)
  rw [bSet.mem_singleton_bSet,he,sup_bot_eq]

private theorem indexedRelation_respects {Γ : B} {I : Type} (k v : I → bSet B) (x x' y y' : bSet B)
    (sep : ∀ i j, i ≠ j → Γ ≤ (k i =ᴮ k j)ᶜ) :
    (Γ ⊓ ((⨆ i, (x =ᴮ k i) ⊓ (y =ᴮ v i)) ⊓ (⨆ i, (x' =ᴮ k i) ⊓ (y' =ᴮ v i)))) ⊓ (x =ᴮ x') ≤ y =ᴮ y' := by
  simp only [iSup_inf_eq',inf_iSup_eq']
  apply iSup_le
  intro i
  apply iSup_le
  intro j
  let D := (Γ ⊓ (((x =ᴮ k j) ⊓ (y =ᴮ v j)) ⊓ ((x' =ᴮ k i) ⊓ (y' =ᴮ v i)))) ⊓ (x =ᴮ x')
  change D ≤ y =ᴮ y'
  have h₁ : D ≤ (x =ᴮ k j) ⊓ (y =ᴮ v j) := inf_le_left.trans (inf_le_right.trans inf_le_left)
  have h₂ : D ≤ (x' =ᴮ k i) ⊓ (y' =ᴮ v i) := inf_le_left.trans (inf_le_right.trans inf_le_right)
  by_cases he : j = i
  · subst i
    exact bSet.bv_trans (h₁.trans inf_le_right) (bSet.bv_symm (h₂.trans inf_le_right))
  · have hk : D ≤ k j =ᴮ k i := bSet.bv_trans (bSet.bv_symm (h₁.trans inf_le_left))
      (bSet.bv_trans inf_le_right (h₂.trans inf_le_left))
    exact ((le_inf hk (inf_le_left.trans (inf_le_left.trans (sep j i he)))).trans_eq inf_compl_eq_bot).trans bot_le

/-- Materialize an actual injective function from a family of local
point names on a fixed Boolean condition. -/
theorem exists_namedInjection_of_indexed_separated {Γ : B} {I : Type} {X Y : bSet B}
    (k v : I → bSet B)
    (hX : ∀ i, Γ ≤ k i ∈ᴮ X) (hY : ∀ i, Γ ≤ v i ∈ᴮ Y)
    (hCover : ∀ x : bSet B, Γ ⊓ (x ∈ᴮ X) ≤ ⨆ i : I, x =ᴮ k i)
    (hK : ∀ i j, i ≠ j → Γ ≤ (k i =ᴮ k j)ᶜ)
    (hV : ∀ i j, i ≠ j → Γ ≤ (v i =ᴮ v j)ᶜ) :
    ∃ f : bSet B, Γ ≤ bSet.is_injective_function X Y f := by
  let F := atomicPairList k v
  refine ⟨F,le_inf (le_inf (le_inf ?_ ?_) ?_) ?_⟩
  · apply le_iInf
    intro x
    apply le_iInf
    intro x'
    apply le_iInf
    intro y
    apply le_iInf
    intro y'
    rw [← deduction,← deduction,atomicPairList_pair,atomicPairList_pair]
    exact indexedRelation_respects k v x x' y y' hK
  · apply le_iInf
    intro x
    rw [← deduction]
    refine (le_inf le_rfl (hCover x)).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro i
    apply le_iSup_of_le (v i)
    rw [atomicPairList_pair]
    exact le_inf (inf_le_left.trans (inf_le_left.trans (hY i)))
      (le_iSup_of_le i (le_inf inf_le_right bSet.bv_refl))
  · have hm (z : bSet B) : Γ ⊓ (z ∈ᴮ F) ≤ z ∈ᴮ bSet.prod X Y := by
      rw [show F = namedIndexedUnion (fun i => bSet.prod ({k i} : bSet B) ({v i} : bSet B)) from rfl,
        namedIndexedUnion_mem,inf_iSup_eq']
      apply iSup_le
      intro i
      let D := Γ ⊓ (z ∈ᴮ bSet.prod ({k i} : bSet B) ({v i} : bSet B))
      obtain ⟨a,ha,b,hb,he⟩ := bSet.mem_prod_iff₂.mp
        (show D ≤ z ∈ᴮ bSet.prod ({k i} : bSet B) ({v i} : bSet B) from inf_le_right)
      have hEq := bSet.bv_trans he (bSet.pair_congr (bSet.eq_mem_singleton ha) (bSet.eq_mem_singleton hb))
      exact bSet.mem_congr (bSet.bv_symm hEq) bSet.bv_refl
        (bSet.prod_mem (inf_le_left.trans (hX i)) (inf_le_left.trans (hY i)))
    rw [bSet.subset_unfold']
    exact le_iInf (fun z => deduction.mp (hm z))
  · apply le_iInf
    intro x
    apply le_iInf
    intro x'
    apply le_iInf
    intro y
    apply le_iInf
    intro y'
    rw [← deduction,atomicPairList_pair,atomicPairList_pair,← inf_assoc,← inf_assoc]
    simp only [inf_comm (x =ᴮ _) (y =ᴮ _),inf_comm (x' =ᴮ _) (y' =ᴮ _)]
    rw [inf_assoc Γ]
    exact indexedRelation_respects v k y y' x x' hV

#print axioms exists_namedInjection_of_indexed_separated

end A4CH
