import A4CHWellFoundedDerivation

/-! A Boolean derivation is evaluated by generator leaves, unions, and
complements relative to the named source. The result of an internally
well-founded derivation is unique, independently of its valuation witness. -/

open Lattice A4Borel
open scoped Flypitch bSet

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- A valuation is a set of pairs of a node and a point in its event. -/
def derivationBit (valuation node point : bSet B) : B :=
  bSet.pair node point ∈ᴮ valuation

def derivationChildUnion (nodes edges valuation a x : bSet B) : B :=
  ⨆ b : bSet B, ((b ∈ᴮ nodes) ⊓ (bSet.pair b a ∈ᴮ edges)) ⊓ derivationBit valuation b x

/-- Leaves use their assigned generators. Other nodes take their child
union, or the complement of that union when marked as negative. -/
def derivationNodeValue (leaves negative leafBits a x : bSet B) (childUnion : B) : B :=
  ((a ∈ᴮ leaves) ⊓ derivationBit leafBits a x) ⊔
    ((a ∈ᴮ leaves)ᶜ ⊓ (((a ∈ᴮ negative) ⊓ childUnionᶜ) ⊔ ((a ∈ᴮ negative)ᶜ ⊓ childUnion)))

def derivationEvaluationValue (X nodes edges leaves negative leafBits valuation : bSet B) : B :=
  ⨅ a : bSet B, (a ∈ᴮ nodes) ⟹ ⨅ x : bSet B, (x ∈ᴮ X) ⟹
    biimp (derivationBit valuation a x)
      (derivationNodeValue leaves negative leafBits a x (derivationChildUnion nodes edges valuation a x))

private theorem biimp_of_ctx_eq {Γ a b : B} (h : Γ ⊓ a = Γ ⊓ b) : Γ ≤ biimp a b :=
  le_inf (deduction.mp (h.le.trans inf_le_right)) (deduction.mp (h.symm.le.trans inf_le_right))

private theorem ctx_eq_of_biimp {Γ a b : B} (h : Γ ≤ biimp a b) : Γ ⊓ a = Γ ⊓ b := by
  apply le_antisymm
  · exact le_inf inf_le_left (deduction.mpr (h.trans biimp_mp))
  · exact le_inf inf_le_left (deduction.mpr (h.trans biimp_mpr))

private theorem ctx_compl {Γ a b : B} (h : Γ ⊓ a = Γ ⊓ b) : Γ ⊓ aᶜ = Γ ⊓ bᶜ := by
  have hstep (a : B) : Γ ⊓ (Γ ⊓ a)ᶜ = Γ ⊓ aᶜ := by
    rw [compl_inf,inf_sup_left,inf_compl_eq_bot,bot_sup_eq]
  rw [← hstep a,← hstep b,h]

private theorem ctx_inf_const {Γ a b : B} (c : B) (h : Γ ⊓ a = Γ ⊓ b) :
    Γ ⊓ (c ⊓ a) = Γ ⊓ (c ⊓ b) := by
  simp only [inf_left_comm Γ c,h]

private theorem ctx_sup {Γ a b c d : B} (h₁ : Γ ⊓ a = Γ ⊓ c) (h₂ : Γ ⊓ b = Γ ⊓ d) :
    Γ ⊓ (a ⊔ b) = Γ ⊓ (c ⊔ d) := by
  simp only [inf_sup_left,h₁,h₂]

private theorem derivationNodeValue_congr {Γ a b : B} (L C V n x : bSet B)
    (h : Γ ⊓ a = Γ ⊓ b) :
    Γ ⊓ derivationNodeValue L C V n x a = Γ ⊓ derivationNodeValue L C V n x b := by
  unfold derivationNodeValue
  exact ctx_sup rfl (ctx_inf_const _ (ctx_sup (ctx_inf_const _ (ctx_compl h)) (ctx_inf_const _ h)))

private theorem derivationChildUnion_congr {Γ : B} {nodes edges F G a x : bSet B}
    (h : Γ ≤ dependencyAntecedent nodes edges
      (fun b => biimp (derivationBit F b x) (derivationBit G b x)) a) :
    Γ ⊓ derivationChildUnion nodes edges F a x = Γ ⊓ derivationChildUnion nodes edges G a x := by
  unfold derivationChildUnion
  simp only [inf_iSup_eq']
  apply iSup_congr
  intro b
  have hb : Γ ⊓ ((b ∈ᴮ nodes) ⊓ (bSet.pair b a ∈ᴮ edges)) ≤
      biimp (derivationBit F b x) (derivationBit G b x) :=
    (le_inf (inf_le_left.trans (h.trans (iInf_le _ b))) inf_le_right).trans bv_imp_elim
  simpa only [inf_assoc] using (ctx_eq_of_biimp hb)

private theorem valuationAgreement_ext (F G x : bSet B) :
    bSet.B_ext (fun a => biimp (derivationBit F a x) (derivationBit G a x)) := by
  unfold derivationBit
  exact bSet.B_ext_inf
    (bSet.B_ext_imp (h₁ := bSet.B_ext_pair_mem_left) (h₂ := bSet.B_ext_pair_mem_left))
    (bSet.B_ext_imp (h₁ := bSet.B_ext_pair_mem_left) (h₂ := bSet.B_ext_pair_mem_left))

/-- Evaluation agrees at every node and source point for any two
well-founded valuation witnesses. -/
theorem derivationEvaluation_unique {Γ : B} {X nodes edges leaves negative leafBits F G : bSet B}
    (hWF : Γ ≤ wellFoundedDependencyValue nodes edges)
    (hF : Γ ≤ derivationEvaluationValue X nodes edges leaves negative leafBits F)
    (hG : Γ ≤ derivationEvaluationValue X nodes edges leaves negative leafBits G) :
    Γ ≤ ⨅ x : bSet B, (x ∈ᴮ X) ⟹ ⨅ a : bSet B, (a ∈ᴮ nodes) ⟹
      biimp (derivationBit F a x) (derivationBit G a x) := by
  apply le_iInf
  intro x
  rw [← deduction]
  let P (a : bSet B) : B := biimp (derivationBit F a x) (derivationBit G a x)
  apply wellFoundedDependency_induction P (valuationAgreement_ext F G x) (inf_le_left.trans hWF)
  intro a
  let Δ := (Γ ⊓ (x ∈ᴮ X)) ⊓ (a ∈ᴮ nodes) ⊓ dependencyAntecedent nodes edges P a
  have hΓ : Δ ≤ Γ := inf_le_left.trans (inf_le_left.trans inf_le_left)
  have hx : Δ ≤ x ∈ᴮ X := inf_le_left.trans (inf_le_left.trans inf_le_right)
  have ha : Δ ≤ a ∈ᴮ nodes := inf_le_left.trans inf_le_right
  have step (W : bSet B) (hW : Γ ≤ derivationEvaluationValue X nodes edges leaves negative leafBits W) :
      Δ ≤ biimp (derivationBit W a x)
        (derivationNodeValue leaves negative leafBits a x (derivationChildUnion nodes edges W a x)) := by
    have hw : Δ ≤ (a ∈ᴮ nodes) ⟹ ⨅ x : bSet B, (x ∈ᴮ X) ⟹
        biimp (derivationBit W a x)
          (derivationNodeValue leaves negative leafBits a x (derivationChildUnion nodes edges W a x)) :=
      hΓ.trans (hW.trans (iInf_le _ a))
    have hRow := (le_inf hw ha).trans bv_imp_elim
    exact (le_inf (hRow.trans (iInf_le _ x)) hx).trans bv_imp_elim
  apply biimp_of_ctx_eq
  exact (ctx_eq_of_biimp (step F hF)).trans
    ((derivationNodeValue_congr _ _ _ _ _ (derivationChildUnion_congr (show Δ ≤ dependencyAntecedent nodes edges P a from
      inf_le_right))).trans (ctx_eq_of_biimp (step G hG)).symm)

/-- The result at a node is an actual named subset of the source. -/
def namedDerivationResult (X valuation root : bSet B) : bSet B :=
  bSet.subset.mk (u := X) (fun i => derivationBit valuation root (X.func i))

theorem namedDerivationResult_mem (X valuation root x : bSet B) :
    (x ∈ᴮ namedDerivationResult X valuation root) = (x ∈ᴮ X) ⊓ derivationBit valuation root x :=
  comprehension_mem_value X _ bSet.B_ext_pair_mem_right x

theorem namedDerivationResult_unique {Γ : B} {X nodes edges leaves negative leafBits F G root : bSet B}
    (hWF : Γ ≤ wellFoundedDependencyValue nodes edges) (hr : Γ ≤ root ∈ᴮ nodes)
    (hF : Γ ≤ derivationEvaluationValue X nodes edges leaves negative leafBits F)
    (hG : Γ ≤ derivationEvaluationValue X nodes edges leaves negative leafBits G) :
    Γ ≤ namedDerivationResult X F root =ᴮ namedDerivationResult X G root := by
  have hAgree := derivationEvaluation_unique hWF hF hG
  have step {F G : bSet B} (h : Γ ≤ ⨅ x : bSet B, (x ∈ᴮ X) ⟹ ⨅ a : bSet B, (a ∈ᴮ nodes) ⟹
      biimp (derivationBit F a x) (derivationBit G a x)) :
      Γ ≤ namedDerivationResult X F root ⊆ᴮ namedDerivationResult X G root := by
    rw [bSet.subset_unfold']
    apply le_iInf
    intro x
    rw [← deduction,namedDerivationResult_mem,namedDerivationResult_mem]
    let Δ := Γ ⊓ ((x ∈ᴮ X) ⊓ derivationBit F root x)
    have hx : Δ ≤ x ∈ᴮ X := inf_le_right.trans inf_le_left
    have hRow : Δ ≤ ⨅ a : bSet B, (a ∈ᴮ nodes) ⟹ biimp (derivationBit F a x) (derivationBit G a x) :=
      (le_inf (inf_le_left.trans (h.trans (iInf_le _ x))) hx).trans bv_imp_elim
    have hc : Δ ≤ biimp (derivationBit F root x) (derivationBit G root x) :=
      (le_inf (hRow.trans (iInf_le _ root)) (inf_le_left.trans hr)).trans bv_imp_elim
    exact le_inf hx ((le_inf (hc.trans biimp_mp) (inf_le_right.trans inf_le_right)).trans bv_imp_elim)
  apply bSet.subset_ext (step hAgree)
  apply step
  apply le_iInf
  intro x
  rw [← deduction]
  have hRow : Γ ⊓ (x ∈ᴮ X) ≤ ⨅ a : bSet B, (a ∈ᴮ nodes) ⟹
      biimp (derivationBit F a x) (derivationBit G a x) :=
    (le_inf (inf_le_left.trans (hAgree.trans (iInf_le _ x))) inf_le_right).trans bv_imp_elim
  apply le_iInf
  intro a
  rw [biimp_comm]
  exact hRow.trans (iInf_le _ a)

#print axioms derivationEvaluation_unique
#print axioms namedDerivationResult_unique

end A4CH
