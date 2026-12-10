import A4RiskCutRelabeling
import A4CHNamedGraphOfValues

/-! Pull a legal rule back along an actual internal conversion of its
decision keys. The output label is unchanged. -/

open Lattice A4SectionRisk
open scoped bSet Flypitch Classical

noncomputable section
namespace A4SectionRisk
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def decisionCarrier (S X A : bSet B) : bSet B := bSet.prod (bSet.prod S X) A

theorem ruleGraphValue_eq_is_func' (f S X A Y : bSet B) :
    ruleGraphValue f S X A Y = bSet.is_func' (decisionCarrier S X A) Y f := by
  unfold ruleGraphValue bSet.is_func'
  congr 1
  apply le_antisymm
  · apply le_iInf
    intro z
    rw [← _root_.deduction]
    let bound := ⨅ s : bSet B, (s ∈ᴮ S) ⟹ ⨅ x : bSet B, (x ∈ᴮ X) ⟹
      ⨅ a : bSet B, (a ∈ᴮ A) ⟹ ⨆ y : bSet B, (y ∈ᴮ Y) ⊓
        (bSet.pair (bSet.pair (bSet.pair s x) a) y ∈ᴮ f)
    let D := bound ⊓ (z ∈ᴮ decisionCarrier S X A)
    obtain ⟨u,hu,a,ha,hza⟩ := bSet.mem_prod_iff₂.mp
      (show D ≤ z ∈ᴮ bSet.prod (bSet.prod S X) A from inf_le_right)
    obtain ⟨s,hs,x,hx,hux⟩ := bSet.mem_prod_iff₂.mp hu
    have hEq : D ≤ z =ᴮ bSet.pair (bSet.pair s x) a :=
      bSet.bv_trans hza (bSet.pair_congr hux bSet.bv_refl)
    have hS : D ≤ ⨅ x : bSet B, (x ∈ᴮ X) ⟹ ⨅ a : bSet B, (a ∈ᴮ A) ⟹
        ⨆ y : bSet B, (y ∈ᴮ Y) ⊓ (bSet.pair (bSet.pair (bSet.pair s x) a) y ∈ᴮ f) :=
      (le_inf (inf_le_left.trans (iInf_le _ s)) hs).trans bv_imp_elim
    have hX := (le_inf (hS.trans (iInf_le _ x)) hx).trans bv_imp_elim
    have he := (le_inf (hX.trans (iInf_le _ a)) ha).trans bv_imp_elim
    refine (le_inf le_rfl he).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro y
    apply le_iSup_of_le y
    exact le_inf (inf_le_right.trans inf_le_left)
      (bSet.mem_congr (bSet.pair_congr (bSet.bv_symm (inf_le_left.trans hEq)) bSet.bv_refl) bSet.bv_refl
        (inf_le_right.trans inf_le_right))
  · apply le_iInf
    intro s
    rw [← _root_.deduction]
    apply le_iInf
    intro x
    rw [← _root_.deduction]
    apply le_iInf
    intro a
    rw [← _root_.deduction]
    let D := ((bSet.is_total (decisionCarrier S X A) Y f ⊓ (s ∈ᴮ S)) ⊓ (x ∈ᴮ X)) ⊓ (a ∈ᴮ A)
    have hz : D ≤ bSet.pair (bSet.pair s x) a ∈ᴮ decisionCarrier S X A :=
      bSet.prod_mem (bSet.prod_mem (inf_le_left.trans (inf_le_left.trans inf_le_right))
        (inf_le_left.trans inf_le_right)) inf_le_right
    exact (le_inf (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans
      (iInf_le _ (bSet.pair (bSet.pair s x) a))))) hz).trans bv_imp_elim

def namedDecisionRulePullback {G : B} {U W f g Y : bSet B}
    (convert : G ≤ bSet.is_func' U W f) (rule : G ≤ bSet.is_func' W Y g) : bSet B :=
  bSet.is_func'_comp convert rule

theorem namedDecisionRulePullback_typed {G : B} {U W f g Y : bSet B}
    (convert : G ≤ bSet.is_func' U W f) (rule : G ≤ bSet.is_func' W Y g) :
    G ≤ bSet.is_func' U Y (namedDecisionRulePullback convert rule) :=
  bSet.is_func'_comp_is_func' convert rule

theorem namedDecisionRulePullback_forward {G D : B} {U W f g Y : bSet B}
    (convert : G ≤ bSet.is_func' U W f) (rule : G ≤ bSet.is_func' W Y g)
    (hDG : D ≤ G) {u w y : bSet B} (hw : D ≤ bSet.pair u w ∈ᴮ f)
    (hy : D ≤ bSet.pair u y ∈ᴮ namedDecisionRulePullback convert rule) :
    D ≤ bSet.pair w y ∈ᴮ g := by
  have he := ((bSet.mem_is_func'_comp_iff convert rule).mp hy).2.2
  refine (le_inf le_rfl he).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro z
  let E := D ⊓ ((z ∈ᴮ W) ⊓ ((bSet.pair u z ∈ᴮ f) ⊓ (bSet.pair z y ∈ᴮ g)))
  have hz : E ≤ z =ᴮ w := bSet.eq_of_is_func_of_eq (inf_le_left.trans (hDG.trans (convert.trans inf_le_left)))
    bSet.bv_refl (inf_le_right.trans (inf_le_right.trans inf_le_left)) (inf_le_left.trans hw)
  exact bSet.mem_congr (bSet.pair_congr hz bSet.bv_refl) bSet.bv_refl
    (inf_le_right.trans (inf_le_right.trans inf_le_right))

theorem namedDecisionRulePullback_reverse {G D : B} {U W f g Y : bSet B}
    (convert : G ≤ bSet.is_func' U W f) (rule : G ≤ bSet.is_func' W Y g)
    {u w y : bSet B} (hu : D ≤ u ∈ᴮ U) (hw : D ≤ w ∈ᴮ W) (hy : D ≤ y ∈ᴮ Y)
    (hLink : D ≤ bSet.pair u w ∈ᴮ f) (hRule : D ≤ bSet.pair w y ∈ᴮ g) :
    D ≤ bSet.pair u y ∈ᴮ namedDecisionRulePullback convert rule :=
  (bSet.mem_is_func'_comp_iff convert rule).mpr ⟨hu,hy,
    le_iSup_of_le w (le_inf hw (le_inf hLink hRule))⟩

#print axioms ruleGraphValue_eq_is_func'
#print axioms namedDecisionRulePullback_typed
#print axioms namedDecisionRulePullback_forward
end A4SectionRisk
