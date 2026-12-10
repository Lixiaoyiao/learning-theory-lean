import A4CHNamedBayesPatternInjection
import A4CHNamedBayesTensorRational
import A4CHNamedRectangleBayesCap
import A4CHNamedScoreRiskWitness

/-! Transfer the exact finite iid Bayes expectation from its coordinate
rectangle partition to the recoded equality partition. -/

open A4BooleanReal Lattice
open scoped bSet Flypitch Classical BigOperators

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem weightedNamedCut_congr_terms {P : Type} [Fintype P] {Γ : B}
    (u v : P → ℚ) (C D : P → bSet B)
    (h : ∀ p, Γ ≤ scaleCut (u p) (C p) =ᴮ scaleCut (v p) (D p)) :
    Γ ≤ finiteWeightedCut u C =ᴮ finiteWeightedCut v D :=
  finiteCutSum_congr _ _ _ (fun i => h ((Fintype.equivFin P).symm i))

private theorem scaleCut_eq_zero_of_value_zero {Γ : B} (q : ℚ) (hq : 0 ≤ q) {C : bSet B}
    (h : Γ ≤ C =ᴮ checkedCut 0) :
    Γ ≤ scaleCut q C =ᴮ checkedCut 0 :=
  bSet.bv_trans (scaleCut_congr q h) (le_top.trans
    (by simpa only [mul_zero] using (scaleCut_checked (B := B) q 0 hq)))

set_option maxHeartbeats 1600000 in
/-- The two finite sums are identical when the kept cells correspond
one-to-one and every discarded cell has zero probability. -/
theorem finiteWeightedCut_recode_support {P Q : Type} [Fintype P] [Fintype Q] {Γ : B}
    (valid : P → Prop) (code : P → Q) (w : P → ℚ) (v : Q → ℚ)
    (A : P → bSet B) (C : Q → bSet B)
    (hInj : Set.InjOn code {p | valid p})
    (hw : ∀ p, 0 ≤ w p) (hv : ∀ q, 0 ≤ v q)
    (hC : ∀ q, Γ ≤ C q ∈ᴮ roundedCutCarrier B)
    (hValue : ∀ p, valid p → Γ ≤ A p =ᴮ C (code p))
    (hCoeff : ∀ p, valid p → w p = v (code p))
    (hBad : ∀ p, ¬valid p → Γ ≤ A p =ᴮ checkedCut 0)
    (hMissing : ∀ q, (¬∃ p, valid p ∧ code p = q) → Γ ≤ C q =ᴮ checkedCut 0) :
    Γ ≤ finiteWeightedCut w A =ᴮ finiteWeightedCut v C := by
  let W (p : P) := if valid p then w p else 0
  let E (p : P) (q : Q) : ℚ := if q = code p then 1 else 0
  let V (q : Q) := ∑ p, W p * E p q
  have hW (p : P) : 0 ≤ W p := by
    unfold W
    split_ifs <;> first | exact hw p | exact le_rfl
  have hE (p : P) (q : Q) : 0 ≤ E p q := by
    unfold E
    split_ifs <;> norm_num
  have hV (q : Q) : 0 ≤ V q := Finset.sum_nonneg (fun p _ => mul_nonneg (hW p) (hE p q))
  have hA : Γ ≤ finiteWeightedCut w A =ᴮ finiteWeightedCut W (fun p => C (code p)) := by
    apply weightedNamedCut_congr_terms
    intro p
    by_cases hp : valid p
    · simpa only [W,if_pos hp] using scaleCut_congr (w p) (hValue p hp)
    · simp only [W,if_neg hp, scaleCut, lt_irrefl, if_false] at *
      exact scaleCut_eq_zero_of_value_zero (w p) (hw p) (hBad p hp)
  have hSingle (p : P) : Γ ≤ finiteWeightedCut (E p) C =ᴮ C (code p) :=
    bSet.bv_trans (finiteWeightedCut_single (code p) 1 C (hC (code p))) (scaleCut_one (hC (code p)))
  have hB : Γ ≤ finiteWeightedCut W (fun p => C (code p)) =ᴮ finiteWeightedCut V C :=
    bSet.bv_trans (finiteWeightedCut_congr W _ _ (fun p => bSet.bv_symm (hSingle p)))
      (finiteWeightedCut_compose W E C hW hE hC)
  have hD : Γ ≤ finiteWeightedCut V C =ᴮ finiteWeightedCut v C := by
    apply weightedNamedCut_congr_terms
    intro q
    by_cases h : ∃ p, valid p ∧ code p = q
    · obtain ⟨p,hp,he⟩ := h
      have hz (p' : P) (hne : p' ≠ p) : W p' * E p' q = 0 := by
        by_cases hp' : valid p'
        · have he' : q ≠ code p' :=
            fun he' => hne (hInj (show p' ∈ {p | valid p} from hp') (show p ∈ {p | valid p} from hp)
              (he'.symm.trans he.symm))
          simp [E,he']
        · simp [W,hp']
      have hSum : V q = W p * E p q :=
        Finset.sum_eq_single p (fun p' _ hne => hz p' hne) (by simp)
      have hvq : V q = v q := by
        rw [hSum, show W p = w p by simp [W,hp], show E p q = 1 by simp [E,he], mul_one, hCoeff p hp, he]
      rw [hvq]
      exact bSet.bv_refl
    · exact bSet.bv_trans (scaleCut_eq_zero_of_value_zero (V q) (hV q) (hMissing q h))
        (bSet.bv_symm (scaleCut_eq_zero_of_value_zero (v q) (hv q) (hMissing q h)))
  exact bSet.bv_trans hA (bSet.bv_trans hB hD)

variable {Θ : Type} [Fintype Θ]

set_option maxHeartbeats 2000000 in
/-- The actual named joint pattern expectation is the rectangle
expectation if finite cell recoding and zero masses are witnessed. -/
theorem namedIidBayesExpectation_recode {Γ : B} (r : ℕ) (π : RationalPrior Θ)
    (rect : (Fin r → BayesPattern Θ) → bSet B) (joint : BayesPattern (Fin r → Θ) → bSet B)
    (hType : ∀ q, Γ ≤ joint q ∈ᴮ roundedCutCarrier B)
    (hCells : ∀ p, (∀ i, (p i).Valid) → Γ ≤ rect p =ᴮ joint (iidBayesPattern r p))
    (hInvalid : ∀ p, (¬∀ i, (p i).Valid) → Γ ≤ rect p =ᴮ checkedCut 0)
    (hMissing : ∀ q, (¬∃ p, (∀ i, (p i).Valid) ∧ iidBayesPattern r p = q) →
      Γ ≤ joint q =ᴮ checkedCut 0) :
    Γ ≤ finiteWeightedCut (bayesPatternWeight (π.iid r)) joint =ᴮ
      finiteWeightedCut (fun p => ∏ i, bayesPatternWeight π (p i)) rect :=
  bSet.bv_symm (finiteWeightedCut_recode_support _ _ _ _ rect joint (iidBayesPattern_injOn_valid r)
    (fun _ => Finset.prod_nonneg (fun _ _ => bayesPatternWeight_nonnegative _ _))
    (bayesPatternWeight_nonnegative (π.iid r)) hType hCells
    (fun p hp => (bayesPatternWeight_iid r π p hp).symm) hInvalid hMissing)

set_option maxHeartbeats 2000000 in
/-- The exact power cap transfers from named single-pattern probabilities
to the named recoded product-pattern probability graph. -/
theorem namedIidBayesExpectation_cap {Γ : B} (r : ℕ) (π : RationalPrior Θ)
    (single : BayesPattern Θ → bSet B) (rect : (Fin r → BayesPattern Θ) → bSet B)
    (joint : BayesPattern (Fin r → Θ) → bSet B)
    (hRect : NamedRectangleUpperLaw Γ r single rect)
    (hST : ∀ p, Γ ≤ single p ∈ᴮ roundedCutCarrier B)
    (hSL : ∀ p, Γ ≤ checkedCut 0 ⊆ᴮ single p)
    (hSH : ∀ p, Γ ≤ single p ⊆ᴮ checkedCut 1)
    (hRT : ∀ p, Γ ≤ rect p ∈ᴮ roundedCutCarrier B)
    (hType : ∀ q, Γ ≤ joint q ∈ᴮ roundedCutCarrier B)
    (hCells : ∀ p, (∀ i, (p i).Valid) → Γ ≤ rect p =ᴮ joint (iidBayesPattern r p))
    (hInvalid : ∀ p, (¬∀ i, (p i).Valid) → Γ ≤ rect p =ᴮ checkedCut 0)
    (hMissing : ∀ q, (¬∃ p, (∀ i, (p i).Valid) ∧ iidBayesPattern r p = q) →
      Γ ≤ joint q =ᴮ checkedCut 0)
    {c : ℚ} (hSingle : Γ ≤ finiteWeightedCut (bayesPatternWeight π) single ⊆ᴮ checkedCut c) :
    Γ ≤ finiteWeightedCut (bayesPatternWeight (π.iid r)) joint ⊆ᴮ checkedCut (c^r) := by
  have h := namedRectangleUpperLaw_product_cap r single rect hRect hST hSL hSH hRT
    (bayesPatternWeight π) (bayesPatternWeight_nonnegative _) hSingle
  have he := namedIidBayesExpectation_recode r π rect joint hType hCells hInvalid hMissing
  exact bSet.bv_rw'' (bSet.bv_symm he) h bSet.B_ext_subset_left

#print axioms finiteWeightedCut_recode_support
#print axioms namedIidBayesExpectation_recode
#print axioms namedIidBayesExpectation_cap

end A4CH
