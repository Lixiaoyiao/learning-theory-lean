import A4CHDerivationIndexed

/-! An exact Nat-indexed normal form for well-foundedness of a decoded
derivation. Test subsets are arbitrary Boolean weight functions. -/

open Lattice
open scoped Flypitch bSet

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def indexedWellFoundedDependency (W : ℕ → B) (E : ℕ → ℕ → B) : B :=
  ⨅ S : ℕ → B, (⨅ i : ℕ, S i ⟹ W i) ⟹ ((⨆ i : ℕ, S i) ⟹
    (⨆ i : ℕ, S i ⊓ ⨅ j : ℕ, S j ⟹ (E j i)ᶜ))

private def indexedMinimalNamed (S E a : bSet B) : B :=
  ⨅ b : bSet B, (b ∈ᴮ S) ⟹ (bSet.pair b a ∈ᴮ E)ᶜ

private theorem indexedMinimalNamed_ext (S E : bSet B) : bSet.B_ext (indexedMinimalNamed S E) :=
  bSet.B_ext_iInf (h := fun _ => bSet.B_ext_imp (h₁ := bSet.B_ext_const)
    (h₂ := bSet.B_ext_neg (h := bSet.B_ext_pair_mem_right)))

private theorem weightedNat_subset_at (w s : ℕ → B) :
    ((⨅ z : bSet B, (z ∈ᴮ weightedNatName s) ⟹ (z ∈ᴮ weightedNatName w)) : B) =
      ⨅ i : ℕ, s i ⟹ w i := by
  rw [weightedNatName_forall s _ bSet.B_ext_mem_left]
  simp only [weightedNatName_mem]

private theorem weightedNat_nonempty_at (s : ℕ → B) :
    (⨆ z : bSet B, z ∈ᴮ weightedNatName s) = ⨆ i : ℕ, s i := by
  have he : (⨆ z : bSet B, z ∈ᴮ weightedNatName s) =
      ⨆ z : bSet B, (z ∈ᴮ weightedNatName s) ⊓ (⊤ : B) := by simp only [inf_top_eq]
  rw [he,weightedNatName_exists s _ bSet.B_ext_const]
  simp only [inf_top_eq]

private theorem codedMinimal_at (code : bSet B) (s : ℕ → B) (i : ℕ) :
    indexedMinimalNamed (weightedNatName s) (codedEdges code) (bSet.of_nat i) =
      ⨅ j : ℕ, s j ⟹ (codedDerivationBit code 1 j i)ᶜ := by
  unfold indexedMinimalNamed
  rw [weightedNatName_forall s _ (bSet.B_ext_neg (h := bSet.B_ext_pair_mem_left))]
  simp only [codedDerivationBinary_mem]

theorem codedWellFounded_to_indexed (code : bSet B) :
    wellFoundedDependencyValue (codedNodes code) (codedEdges code) ≤
      indexedWellFoundedDependency (fun i => codedDerivationBit code 0 i 0)
        (fun j i => codedDerivationBit code 1 j i) := by
  let N := codedNodes code
  let E := codedEdges code
  let w (i : ℕ) := codedDerivationBit code 0 i 0
  let Γ := wellFoundedDependencyValue N E
  apply le_iInf
  intro s
  rw [← deduction,← deduction]
  let S := weightedNatName s
  let Δ := Γ ⊓ (⨅ i : ℕ, s i ⟹ w i) ⊓ (⨆ i : ℕ, s i)
  have hΓ : Δ ≤ Γ := inf_le_left.trans inf_le_left
  have hSubset : Δ ≤ S ⊆ᴮ N := by
    rw [bSet.subset_unfold']
    change Δ ≤ ⨅ z : bSet B, (z ∈ᴮ weightedNatName s) ⟹ (z ∈ᴮ weightedNatName w)
    rw [weightedNat_subset_at]
    exact inf_le_left.trans inf_le_right
  have hNonempty : Δ ≤ ⨆ a : bSet B, a ∈ᴮ S := (weightedNat_nonempty_at s).symm ▸ inf_le_right
  have hAt : Δ ≤ (S ⊆ᴮ N) ⟹ ((⨆ a : bSet B, a ∈ᴮ S) ⟹ (⨆ a : bSet B, (a ∈ᴮ S) ⊓ indexedMinimalNamed S E a)) :=
    hΓ.trans (iInf_le _ S)
  have hMin : Δ ≤ ⨆ a : bSet B, (a ∈ᴮ S) ⊓ indexedMinimalNamed S E a :=
    (le_inf ((le_inf hAt hSubset).trans bv_imp_elim) hNonempty).trans bv_imp_elim
  change Δ ≤ ⨆ i : ℕ, s i ⊓ ⨅ j : ℕ, s j ⟹ (codedDerivationBit code 1 j i)ᶜ
  change Δ ≤ ⨆ a : bSet B, (a ∈ᴮ weightedNatName s) ⊓ indexedMinimalNamed (weightedNatName s) (codedEdges code) a at hMin
  rw [weightedNatName_exists s _ (indexedMinimalNamed_ext _ _)] at hMin
  simpa only [codedMinimal_at] using hMin

theorem indexedWellFounded_to_coded (code : bSet B) :
    indexedWellFoundedDependency (fun i => codedDerivationBit code 0 i 0)
      (fun j i => codedDerivationBit code 1 j i) ≤ wellFoundedDependencyValue (codedNodes code) (codedEdges code) := by
  let N := codedNodes code
  let E := codedEdges code
  let w (i : ℕ) := codedDerivationBit code 0 i 0
  let e (j i : ℕ) := codedDerivationBit code 1 j i
  let Γ := indexedWellFoundedDependency w e
  apply le_iInf
  intro S
  rw [← deduction,← deduction]
  let s (i : ℕ) := (bSet.of_nat i : bSet B) ∈ᴮ S
  let Δ := Γ ⊓ (S ⊆ᴮ N) ⊓ (⨆ b : bSet B, b ∈ᴮ S)
  have hΓ : Δ ≤ Γ := inf_le_left.trans inf_le_left
  have hSubset : Δ ≤ S ⊆ᴮ N := inf_le_left.trans inf_le_right
  have hSω : Δ ≤ S ⊆ᴮ bSet.omega := bSet.subset_trans' hSubset (le_top.trans (weightedNatName_subset_omega w))
  have hs : Δ ≤ ⨅ i : ℕ, s i ⟹ w i := by
    apply le_iInf
    intro i
    rw [← deduction]
    exact (bSet.mem_of_mem_subset (inf_le_left.trans hSubset) inf_le_right).trans_eq
      (codedDerivationUnary_mem code 0 i)
  have hNonempty : Δ ≤ ⨆ i : ℕ, s i := by
    rw [← omega_indexed_exists _ bSet.B_ext_mem_left]
    refine (le_inf le_rfl (show Δ ≤ ⨆ b : bSet B, b ∈ᴮ S from inf_le_right)).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro b
    exact le_iSup_of_le b (le_inf (bSet.mem_of_mem_subset (inf_le_left.trans hSω) inf_le_right) inf_le_right)
  have hAt : Δ ≤ (⨅ i : ℕ, s i ⟹ w i) ⟹ ((⨆ i : ℕ, s i) ⟹ (⨆ i : ℕ, s i ⊓ ⨅ j : ℕ, s j ⟹ (e j i)ᶜ)) :=
    hΓ.trans (iInf_le _ s)
  have hMin : Δ ≤ ⨆ i : ℕ, s i ⊓ ⨅ j : ℕ, s j ⟹ (e j i)ᶜ :=
    (le_inf ((le_inf hAt hs).trans bv_imp_elim) hNonempty).trans bv_imp_elim
  change Δ ≤ ⨆ a : bSet B, (a ∈ᴮ S) ⊓ indexedMinimalNamed S E a
  refine (le_inf le_rfl hMin).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro i
  let Ξ := Δ ⊓ (s i ⊓ ⨅ j : ℕ, s j ⟹ (e j i)ᶜ)
  apply le_iSup_of_le (bSet.of_nat i)
  apply le_inf (inf_le_right.trans inf_le_left)
  apply le_iInf
  intro b
  rw [← deduction]
  let Ω := Ξ ⊓ (b ∈ᴮ S)
  have hΩ : Ω ≤ b ∈ᴮ bSet.omega :=
    bSet.mem_of_mem_subset (inf_le_left.trans (inf_le_left.trans hSω)) inf_le_right
  rw [bSet.mem_unfold] at hΩ
  simp only [bSet.omega_bval,bSet.omega_func,top_inf_eq] at hΩ
  refine (le_inf le_rfl hΩ).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro j
  let Φ := Ω ⊓ (b =ᴮ bSet.of_nat j.down)
  have hj : Φ ≤ s j.down := bSet.mem_congr inf_le_right bSet.bv_refl (inf_le_left.trans inf_le_right)
  have hCond : Φ ≤ s j.down ⟹ (e j.down i)ᶜ :=
    (inf_le_left.trans (inf_le_left.trans (inf_le_right.trans inf_le_right))).trans (iInf_le _ j.down)
  have hCode : Φ ≤ (bSet.pair (bSet.of_nat j.down) (bSet.of_nat i) ∈ᴮ E)ᶜ := by
    change Φ ≤ (bSet.pair (bSet.of_nat j.down) (bSet.of_nat i) ∈ᴮ codedEdges code)ᶜ
    rw [codedDerivationBinary_mem]
    exact (le_inf hCond hj).trans bv_imp_elim
  exact (le_inf (bSet.bv_symm inf_le_right) hCode).trans
    (bSet.B_ext_neg (h := bSet.B_ext_pair_mem_left) (bSet.of_nat j.down) b)

theorem codedWellFounded_indexed (code : bSet B) :
    wellFoundedDependencyValue (codedNodes code) (codedEdges code) =
      indexedWellFoundedDependency (fun i => codedDerivationBit code 0 i 0)
        (fun j i => codedDerivationBit code 1 j i) :=
  le_antisymm (codedWellFounded_to_indexed code) (indexedWellFounded_to_coded code)

#print axioms codedWellFounded_indexed

end A4CH

