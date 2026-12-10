import A4CHAtomicFiberLift
import A4CHMixedAdmissibility

/-! Composition of the atomic table and the actual diffuse prefix
predictor into a single section-risk rule graph. -/

open Lattice A4Borel A4SectionRisk
open scoped Flypitch bSet

noncomputable section

namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem modelMixedRule_ruleGraph_of_components {Γ : B} (d : ModelRiskCutNames B) (At A D : bSet B)
    (hA : Γ ≤ bSet.is_func A) (hD : Γ ≤ bSet.is_func D)
    (hA_total : Γ ≤ ⨅ q : bSet B, ((q ∈ᴮ modelDecisionDomain d) ⊓ atomicDecisionCase At q) ⟹
      ⨆ y : bSet B, (y ∈ᴮ d.labelCarrier) ⊓ (bSet.pair q y ∈ᴮ A))
    (hD_total : Γ ≤ ⨅ q : bSet B, ((q ∈ᴮ modelDecisionDomain d) ⊓ (atomicDecisionCase At q)ᶜ) ⟹
      ⨆ y : bSet B, (y ∈ᴮ d.labelCarrier) ⊓ (bSet.pair q y ∈ᴮ D)) :
    Γ ≤ ruleGraphValue (modelMixedRule d At A D) d.training d.testing d.obsCarrier d.labelCarrier := by
  have hF := namedMixedPredictor_is_function (modelDecisionDomain d) d.labelCarrier At A D hA hD hA_total hD_total
  refine le_inf (hF.trans (inf_le_left.trans inf_le_left)) ?_
  apply le_iInf
  intro s
  rw [← deduction]
  apply le_iInf
  intro x
  rw [← deduction]
  apply le_iInf
  intro a
  rw [← deduction]
  let Δ := ((Γ ⊓ (s ∈ᴮ d.training)) ⊓ (x ∈ᴮ d.testing)) ⊓ (a ∈ᴮ d.obsCarrier)
  let q := bSet.pair (bSet.pair s x) a
  have hΓ : Δ ≤ Γ := inf_le_left.trans (inf_le_left.trans inf_le_left)
  have hq : Δ ≤ q ∈ᴮ modelDecisionDomain d := bSet.prod_mem
    (bSet.prod_mem (inf_le_left.trans (inf_le_left.trans inf_le_right)) (inf_le_left.trans inf_le_right))
    inf_le_right
  exact (le_inf (hΓ.trans ((hF.trans (inf_le_left.trans inf_le_right)).trans (iInf_le _ q))) hq).trans bv_imp_elim

/-- Choose the whole atomic test-fiber rule before seeing the test point,
evaluate it on the atomic branch, and otherwise use the explicitly
named prefix rule. The result is an actual total internal graph. -/
theorem exists_namedMixedAtomicPrefixRule {Γ : B} (d : ModelRiskCutNames B) (At U E H L : bSet B)
    (P : bSet B → bSet B → B)
    (hPX : ∀ y, bSet.B_ext (fun x => P x y)) (hPY : ∀ x, bSet.B_ext (P x))
    (hEach : Γ ≤ ⨅ k : bSet B, (k ∈ᴮ bSet.prod At d.obsCarrier) ⟹
      ⨆ f : bSet B, (f ∈ᴮ bSet.functions d.testing d.labelCarrier) ⊓ P k f)
    (fallback : bSet B → bSet B) (hOrd : Γ ≤ bSet.Ord U)
    (hF : Γ ≤ ⨅ q : bSet B, (q ∈ᴮ modelDecisionDomain d) ⟹ (fallback q ∈ᴮ d.labelCarrier))
    (hf : ∀ q r, (q =ᴮ r) ≤ fallback q =ᴮ fallback r) (hLabel : Γ ≤ bSet.is_func L) :
    ∃ T : bSet B, (Γ ≤ bSet.is_function (bSet.prod At d.obsCarrier)
        (bSet.functions d.testing d.labelCarrier) T) ∧
      (Γ ≤ ⨅ k : bSet B, ⨅ f : bSet B, (bSet.pair k f ∈ᴮ T) ⟹ P k f) ∧
      let atomic := namedAtomicFiberLift (modelDecisionDomain d) d.labelCarrier T
      let diffuse := namedPrefixRule (modelDecisionDomain d) U d.labelCarrier E H L fallback
      Γ ≤ ruleGraphValue (modelMixedRule d At atomic diffuse) d.training d.testing d.obsCarrier d.labelCarrier := by
  obtain ⟨T,hT,hP,hA,hATotal⟩ := exists_namedAtomicFiberComponent P hPX hPY hEach
  refine ⟨T,hT,hP,?_⟩
  have hD := namedPrefixRule_is_function (modelDecisionDomain d) U d.labelCarrier E H L fallback hOrd hF hf hLabel
  apply modelMixedRule_ruleGraph_of_components d At _ _ hA (hD.trans (inf_le_left.trans inf_le_left)) hATotal
  apply le_iInf
  intro q
  rw [← deduction]
  exact (le_inf (inf_le_left.trans ((hD.trans (inf_le_left.trans inf_le_right)).trans (iInf_le _ q)))
    (inf_le_right.trans inf_le_left)).trans bv_imp_elim

#print axioms exists_namedMixedAtomicPrefixRule

end A4CH
