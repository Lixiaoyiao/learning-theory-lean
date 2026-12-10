import A4LearningCutFormula
import A4SectionRiskCuts

/-! The exact risk formula and its checked window arithmetic in any
Boolean-valued set model, including the CH collapse. -/

open Fol Lattice A4SectionRisk
open scoped bSet Flypitch Classical

noncomputable section

namespace A4LearningCuts

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def booleanSectionLearningRelations (product marginal : ℕ → ModelRiskCutNames B) (r : ℕ → ℕ) :
    ModelCutRelations B :=
  booleanModelCutRelations
    (fun n u => riskUpperValue (product n) (modelRationalNameTag u))
    (fun n l => riskLowerValue (marginal n) (modelRationalNameTag l)) r

theorem booleanSectionLearningFormula_realize (product marginal : ℕ → ModelRiskCutNames B) (r : ℕ → ℕ) :
    let d := booleanSectionLearningRelations product marginal r
    boolean_realize_bounded_formula (S := V B)
      (DVec.cons d.margin (DVec.cons d.lower (DVec.cons d.upper (DVec.cons d.order
        (DVec.cons d.rationals (DVec.cons d.positiveRationals DVec.nil)))))) learningCutFormula DVec.nil =
      ⨅ e : {e : ℚ // 0 < e}, ⨆ m : ℕ, ⨅ n : ℕ,
        ((if m ≤ n then ⊤ else ⊥) : B) ⟹
          ⨆ (u : ℚ) (l : ℚ), riskUpperValue (product n) (modelRationalNameTag u) ⊓
            riskLowerValue (marginal n) (modelRationalNameTag l) ⊓
            (if u < e.val * min 1 ((r n : ℚ)*l) then ⊤ else ⊥) :=
  (learningCutFormula_realize _).trans
    (booleanModelLearningCutValue_explicit
      (fun n u => riskUpperValue (product n) (modelRationalNameTag u))
      (fun n l => riskLowerValue (marginal n) (modelRationalNameTag l)) r)

/-- A uniform positive comparison of the actual cuts refutes the same
first-order asymptotic comparator used for the random example. -/
theorem booleanSectionLearningFormula_false_of_cutGap (product marginal : ℕ → ModelRiskCutNames B) (r : ℕ → ℕ)
    (c : ℚ) (hc : 0 < c) {Γ : B}
    (hGap : ∀ n u l, u < c * min 1 ((r n : ℚ)*l) →
      Γ ⊓ riskUpperValue (product n) (modelRationalNameTag u) ⊓
        riskLowerValue (marginal n) (modelRationalNameTag l) ≤ ⊥) :
    let d := booleanSectionLearningRelations product marginal r
    Γ ≤ (boolean_realize_bounded_formula (S := V B)
      (DVec.cons d.margin (DVec.cons d.lower (DVec.cons d.upper (DVec.cons d.order
        (DVec.cons d.rationals (DVec.cons d.positiveRationals DVec.nil)))))) learningCutFormula DVec.nil)ᶜ := by
  dsimp only
  rw [booleanSectionLearningFormula_realize]
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff_inf_le.mpr
  refine (inf_le_inf_left _ (iInf_le _ (⟨c,hc⟩ : {e : ℚ // 0 < e}))).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro m
  refine (inf_le_inf_left _ (iInf_le _ m)).trans ?_
  rw [if_pos le_rfl,top_imp,inf_iSup_eq']
  apply iSup_le
  intro u
  rw [inf_iSup_eq']
  apply iSup_le
  intro l
  by_cases h : u < c * min 1 ((r m : ℚ)*l)
  · simp only [h,if_pos,inf_top_eq]
    rw [← inf_assoc]
    exact hGap m u l h
  · simp [h]

#print axioms booleanSectionLearningFormula_realize
#print axioms booleanSectionLearningFormula_false_of_cutGap

end A4LearningCuts
