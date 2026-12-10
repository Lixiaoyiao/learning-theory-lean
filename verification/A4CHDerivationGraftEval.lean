import A4CHDerivationGraftWF

/-! The graft is evaluated by copying the old valuations and computing
the new root with union or relative complement. -/

open Lattice
open scoped Flypitch bSet

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem graftCtx_compl {Γ a b : B} (h : Γ ⊓ a = Γ ⊓ b) : Γ ⊓ aᶜ = Γ ⊓ bᶜ := by
  have hc (z : B) : Γ ⊓ (Γ ⊓ z)ᶜ = Γ ⊓ zᶜ := by
    rw [compl_inf,inf_sup_left,inf_compl_eq_bot,bot_sup_eq]
  rw [← hc a,← hc b,h]

private theorem graftCtx_inf {Γ a b c : B} (h : Γ ⊓ a = Γ ⊓ b) :
    Γ ⊓ (c ⊓ a) = Γ ⊓ (c ⊓ b) := by
  simp only [inf_left_comm Γ c,h]

private theorem graftCtx_sup {Γ a b c d : B}
    (ha : Γ ⊓ a = Γ ⊓ c) (hb : Γ ⊓ b = Γ ⊓ d) :
    Γ ⊓ (a ⊔ b) = Γ ⊓ (c ⊔ d) := by
  simp only [inf_sup_left,ha,hb]

private theorem graftCtx_trim {Γ a b : B} (ha : Γ ≤ a) : Γ ⊓ (a ⊓ b) = Γ ⊓ b := by
  rw [← inf_assoc,inf_eq_left.mpr ha]

private theorem graftCtx_biimp {Γ a b : B} :
    Γ ≤ biimp a b ↔ Γ ⊓ a = Γ ⊓ b := by
  constructor
  · intro h
    exact le_antisymm (le_inf inf_le_left (deduction.mpr (h.trans biimp_mp)))
      (le_inf inf_le_left (deduction.mpr (h.trans biimp_mpr)))
  · intro h
    exact le_inf (deduction.mp (h.le.trans inf_le_right)) (deduction.mp (h.symm.le.trans inf_le_right))

private def indexedChild (code F : bSet B) (i : ℕ) (x : bSet B) : B :=
  ⨆ j : ℕ, (codedDerivationBit code 0 j 0 ⊓ codedDerivationBit code 1 j i) ⊓
    derivationBit F (bSet.of_nat j) x

private theorem branch_children (X : bSet B) (codes F : ℕ → bSet B) (neg : Bool)
    (k i : ℕ) (x : bSet B) :
    indexedChild (graftedDerivationCode codes neg) (graftedDerivationValuation X F neg)
      (graftedNode k i) x = (x ∈ᴮ X) ⊓ indexedChild (codes k) (F k) i x := by
  unfold indexedChild
  rw [iSup_graftedNodes]
  simp only [graftedCode_root_noParent,inf_bot_eq,bot_inf_eq,bot_sup_eq,graftedCode_components_edge]
  simp only [graftedCode_components_nonedge _ _ 0 _ _ _ (by decide),graftedValuation_bit,
    graftedValuation_component,inf_iSup_eq']
  apply le_antisymm
  · apply iSup_le
    intro l
    by_cases hk : l = k
    · subst l
      simp only [ite_true]
      apply iSup_le
      intro j
      apply le_iSup_of_le j
      exact le_of_eq (by ac_rfl)
    · simp only [if_neg hk,inf_bot_eq,bot_inf_eq,iSup_bot,bot_le]
  · apply le_iSup_of_le k
    simp only [ite_true]
    apply iSup_le
    intro j
    apply le_iSup_of_le j
    exact le_of_eq (by ac_rfl)

private theorem root_children (X : bSet B) (codes F : ℕ → bSet B) (neg : Bool) (x : bSet B) :
    indexedChild (graftedDerivationCode codes neg) (graftedDerivationValuation X F neg) 0 x =
      ⨆ k : ℕ, codedDerivationBit (codes k) 0 0 0 ⊓
        ((x ∈ᴮ X) ⊓ derivationBit (F k) (bSet.of_nat 0) x) := by
  unfold indexedChild
  rw [iSup_graftedNodes]
  simp only [graftedCode_root_noParent,inf_bot_eq,bot_inf_eq,bot_sup_eq,graftedCode_components_root]
  simp only [graftedCode_components_nonedge _ _ 0 _ _ _ (by decide),graftedValuation_bit,
    graftedValuation_component]
  apply iSup_congr
  intro k
  apply le_antisymm
  · apply iSup_le
    intro j
    by_cases hj : j = 0
    · subst j
      simp
    · simp [hj]
  · exact le_iSup_of_le 0 (by simp)

private theorem root_children_local {Γ : B} (X : bSet B) (codes F : ℕ → bSet B)
    (neg : Bool) (x : bSet B) (hX : Γ ≤ x ∈ᴮ X)
    (hr : ∀ k, Γ ≤ codedDerivationBit (codes k) 0 0 0) :
    Γ ⊓ indexedChild (graftedDerivationCode codes neg) (graftedDerivationValuation X F neg) 0 x =
      Γ ⊓ ⨆ k : ℕ, derivationBit (F k) (bSet.of_nat 0) x := by
  rw [root_children]
  simp only [inf_iSup_eq']
  apply iSup_congr
  intro k
  rw [graftCtx_trim (hr k),graftCtx_trim hX]

theorem graftedDerivation_evaluates {Γ : B} (X generators : bSet B)
    (codes F : ℕ → bSet B) (neg : Bool)
    (hRoot : ∀ k, Γ ≤ codedDerivationBit (codes k) 0 0 0)
    (hF : ∀ k, Γ ≤ codedDerivationEvaluation X generators (codes k) (F k)) :
    Γ ≤ codedDerivationEvaluation X generators (graftedDerivationCode codes neg)
      (graftedDerivationValuation X F neg) := by
  let C := graftedDerivationCode codes neg
  let G := graftedDerivationValuation X F neg
  let w (i : ℕ) := codedDerivationBit C 0 i 0
  let U (i : ℕ) (x : bSet B) := indexedDerivationNodeValue X generators C
    (fun j => derivationBit G (bSet.of_nat j)) i x
  rw [codedDerivationEvaluation_indexed]
  change Γ ≤ ⨅ i : ℕ, w i ⟹ ⨅ x : bSet B, (x ∈ᴮ X) ⟹
    biimp (derivationBit G (bSet.of_nat i) x) (U i x)
  rw [iInf_graftedNodes]
  apply le_inf
  · change Γ ≤ codedDerivationBit C 0 0 0 ⟹ ⨅ x : bSet B, (x ∈ᴮ X) ⟹
      biimp (derivationBit G (bSet.of_nat 0) x) (U 0 x)
    rw [graftedCode_root_node,top_imp]
    apply le_iInf
    intro x
    rw [← deduction,graftCtx_biimp,graftedValuation_bit]
    let Δ := Γ ⊓ (x ∈ᴮ X)
    have hx : Δ ≤ x ∈ᴮ X := inf_le_right
    have hc := root_children_local X codes F neg x hx (fun k => inf_le_left.trans (hRoot k))
    change Δ ⊓ ((x ∈ᴮ X) ⊓ graftedValuationRow F neg 0 x) = Δ ⊓ U 0 x
    rw [graftCtx_trim hx]
    unfold U indexedDerivationNodeValue
    change Δ ⊓ graftedValuationRow F neg 0 x = Δ ⊓
      ((codedDerivationBit C 2 0 0 ⊓ _) ⊔ ((codedDerivationBit C 2 0 0)ᶜ ⊓
        ((codedDerivationBit C 3 0 0 ⊓ (indexedChild C G 0 x)ᶜ) ⊔
          ((codedDerivationBit C 3 0 0)ᶜ ⊓ indexedChild C G 0 x))))
    cases neg
    · simpa [C,G,graftedCode_root_leaf,graftedCode_root_neg,graftedValuationRow] using hc.symm
    · simpa [C,G,graftedCode_root_leaf,graftedCode_root_neg,graftedValuationRow] using (graftCtx_compl hc).symm
  · apply le_iInf
    intro k
    apply le_iInf
    intro i
    change Γ ≤ codedDerivationBit C 0 (graftedNode k i) 0 ⟹ ⨅ x : bSet B, (x ∈ᴮ X) ⟹
      biimp (derivationBit G (bSet.of_nat (graftedNode k i)) x) (U (graftedNode k i) x)
    rw [graftedCode_components_nonedge _ _ 0 _ _ _ (by decide),← deduction]
    apply le_iInf
    intro x
    rw [← deduction,graftCtx_biimp,graftedValuation_bit,graftedValuation_component]
    let Δ := Γ ⊓ codedDerivationBit (codes k) 0 i 0 ⊓ (x ∈ᴮ X)
    have hx : Δ ≤ x ∈ᴮ X := inf_le_right
    rw [graftCtx_trim hx]
    have hi := (hF k).trans ((codedDerivationEvaluation_indexed X generators _ _).le.trans (iInf_le _ i))
    have hix : Δ ≤ biimp (derivationBit (F k) (bSet.of_nat i) x)
        (indexedDerivationNodeValue X generators (codes k) (fun j => derivationBit (F k) (bSet.of_nat j)) i x) :=
      ((le_inf (inf_le_left.trans (((le_inf (inf_le_left.trans hi) inf_le_right).trans bv_imp_elim).trans (iInf_le _ x))) hx).trans bv_imp_elim)
    refine (graftCtx_biimp.mp hix).trans ?_
    have hc : Δ ⊓ indexedChild C G (graftedNode k i) x =
        Δ ⊓ indexedChild (codes k) (F k) i x := by
      rw [branch_children,graftCtx_trim hx]
    have hgen : codedGeneratorOutput generators C (graftedNode k i) x =
        codedGeneratorOutput generators (codes k) i x := by
      unfold codedGeneratorOutput
      simp only [C,graftedCode_components_nonedge _ _ 4 _ _ _ (by decide)]
    unfold U indexedDerivationNodeValue
    simp only [C,graftedCode_components_nonedge _ _ 0 _ _ _ (by decide),
      graftedCode_components_nonedge _ _ 2 _ _ _ (by decide),
      graftedCode_components_nonedge _ _ 3 _ _ _ (by decide)]
    rw [show codedGeneratorOutput generators (graftedDerivationCode codes neg) (graftedNode k i) x =
      codedGeneratorOutput generators (codes k) i x from hgen]
    exact graftCtx_sup rfl (graftCtx_inf (graftCtx_sup (graftCtx_inf (graftCtx_compl hc.symm))
      (graftCtx_inf hc.symm)))

#print axioms graftedDerivation_evaluates

end A4CH


