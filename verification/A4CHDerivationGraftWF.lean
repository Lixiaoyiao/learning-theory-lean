import A4CHDerivationGraftCode
import A4CHDerivationIndexedWF

/-! The concrete grafted real is a valid well-founded derivation shape. -/

open Lattice
open scoped Flypitch bSet

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- The new root and the disjoint union of countably many well-founded
Boolean dependency relations is well-founded. -/
theorem graftedDerivation_wellFounded {Γ : B} (codes : ℕ → bSet B) (neg : Bool)
    (hWF : ∀ k, Γ ≤ wellFoundedDependencyValue (codedNodes (codes k)) (codedEdges (codes k))) :
    Γ ≤ wellFoundedDependencyValue (codedNodes (graftedDerivationCode codes neg))
      (codedEdges (graftedDerivationCode codes neg)) := by
  rw [codedWellFounded_indexed]
  unfold indexedWellFoundedDependency
  let C := graftedDerivationCode codes neg
  let W (i : ℕ) := codedDerivationBit C 0 i 0
  let E (j i : ℕ) := codedDerivationBit C 1 j i
  apply le_iInf
  intro S
  rw [← deduction,← deduction]
  let Δ := Γ ⊓ (⨅ i : ℕ, S i ⟹ W i)
  let Q (i : ℕ) := S i ⊓ ⨅ j : ℕ, S j ⟹ (E j i)ᶜ
  change Δ ⊓ (⨆ i : ℕ, S i) ≤ ⨆ i : ℕ, Q i
  have oldMin : (Δ ⊓ ⨆ k : ℕ, ⨆ i : ℕ, S (graftedNode k i)) ≤ ⨆ i : ℕ, Q i := by
    simp only [inf_iSup_eq']
    apply iSup_le
    intro k
    rw [← inf_iSup_eq']
    let Sₖ (i : ℕ) := S (graftedNode k i)
    let Ξ := Δ ⊓ (⨆ i : ℕ, Sₖ i)
    have hS : Ξ ≤ ⨅ i : ℕ, Sₖ i ⟹ codedDerivationBit (codes k) 0 i 0 := by
      apply le_iInf
      intro i
      rw [← graftedCode_components_nonedge codes neg 0 k i 0 (by decide)]
      exact (inf_le_left.trans inf_le_right).trans (iInf_le _ (graftedNode k i))
    have hw := ((codedWellFounded_to_indexed (codes k)).trans' (hWF k)).trans (iInf_le _ Sₖ)
    have hm : Ξ ≤ ⨆ i : ℕ, Sₖ i ⊓ ⨅ j : ℕ, Sₖ j ⟹ (codedDerivationBit (codes k) 1 j i)ᶜ :=
      (le_inf ((le_inf (inf_le_left.trans (inf_le_left.trans hw)) hS).trans bv_imp_elim) inf_le_right).trans
        bv_imp_elim
    refine hm.trans (iSup_le fun i => ?_)
    apply le_iSup_of_le (graftedNode k i)
    apply le_inf inf_le_left
    conv_rhs => rw [iInf_graftedNodes]
    apply le_inf
    · simp [E,C,graftedCode_root_noParent,imp_top_iff_le.mpr le_top]
    · apply le_iInf
      intro l
      apply le_iInf
      intro j
      by_cases hkl : l = k
      · subst l
        simpa [E,C,graftedCode_components_edge,Sₖ] using
          (inf_le_right.trans (iInf_le (fun j => Sₖ j ⟹ (codedDerivationBit (codes k) 1 j i)ᶜ) j) :
            (Sₖ i ⊓ ⨅ j : ℕ, Sₖ j ⟹ (codedDerivationBit (codes k) 1 j i)ᶜ) ≤ _)
      · simp [E,C,graftedCode_components_edge,hkl,imp_top_iff_le.mpr le_top]
  rw [iSup_graftedNodes S,inf_sup_left]
  apply sup_le
  · let Ω := Δ ⊓ S 0
    let O : B := ⨆ k : ℕ, ⨆ i : ℕ, S (graftedNode k i)
    have hEq : Ω = (Ω ⊓ O) ⊔ (Ω ⊓ Oᶜ) := by
      rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
    change Ω ≤ _
    rw [hEq]
    apply sup_le
    · exact (le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans oldMin
    · apply le_iSup_of_le 0
      apply le_inf (inf_le_left.trans inf_le_right)
      conv_rhs => rw [iInf_graftedNodes]
      apply le_inf
      · simp [E,C,graftedCode_root_noParent,imp_top_iff_le.mpr le_top]
      · apply le_iInf
        intro k
        apply le_iInf
        intro i
        rw [← deduction]
        have hsO : S (graftedNode k i) ≤ O := le_iSup_of_le k (le_iSup (fun i : ℕ => S (graftedNode k i)) i)
        exact ((le_inf (inf_le_right.trans hsO) (inf_le_left.trans inf_le_right)).trans_eq
          (inf_compl_eq_bot : O ⊓ Oᶜ = ⊥)).trans bot_le
  · exact oldMin

theorem graftedDerivation_shape {Γ : B} (codes : ℕ → bSet B) (neg : Bool)
    (hWF : ∀ k, Γ ≤ wellFoundedDependencyValue (codedNodes (codes k)) (codedEdges (codes k))) :
    Γ ≤ codedDerivationShape (graftedDerivationCode codes neg) := by
  refine le_inf (le_inf (le_top.trans (graftedDerivationCode_real codes neg))
    (graftedDerivation_wellFounded codes neg hWF)) ?_
  rw [codedDerivationUnary_mem,graftedCode_root_node]
  exact le_top

#print axioms graftedDerivation_wellFounded
#print axioms graftedDerivation_shape

end A4CH

