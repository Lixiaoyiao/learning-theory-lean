import A4CHFiniteCutLinear

/-! Order comparison of named finite linear expectations. -/

open A4BooleanReal Lattice
open scoped bSet Flypitch Classical BigOperators

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def nestedWeightedCut (w : I → ℚ) (C : I → K → ℚ) (M : K → bSet B) : bSet B :=
  finiteWeightedCut w (fun i => finiteWeightedCut (C i) M)

theorem scaleCut_coeff_le_of_nonnegative {Γ : B} {M : bSet B} {a b : ℚ}
    (hM : Γ ≤ M ∈ᴮ roundedCutCarrier B) (h0 : Γ ≤ checkedCut 0 ⊆ᴮ M)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    Γ ≤ scaleCut a M ⊆ᴮ scaleCut b M := by
  let d := b-a
  have hd : 0 ≤ d := sub_nonneg.mpr hab
  have hD0 : Γ ≤ checkedCut 0 ⊆ᴮ scaleCut d M := by
    have he : Γ ≤ scaleCut d (checkedCut 0) =ᴮ checkedCut 0 := by
      simpa only [mul_zero] using (le_top.trans (scaleCut_checked (B := B) d 0 hd) :
        Γ ≤ scaleCut d (checkedCut 0) =ᴮ checkedCut (d*0))
    have hs : Γ ≤ scaleCut d (checkedCut 0) ⊆ᴮ scaleCut d M := scaleCut_subset_mono d h0
    exact bSet.bv_rw'' he hs (bSet.B_ext_subset_left (y := scaleCut d M))
  have h : Γ ≤ scaleCut b M =ᴮ addCut (scaleCut a M) (scaleCut d M) := by
    have he : a+d = b := by unfold d; ring
    exact (scaleCut_add_scalar a d ha hd hM).trans_eq (by rw [he])
  exact bSet.bv_rw'' (bSet.bv_symm h)
    (le_addCut_of_nonnegative (scaleCut_typed a hM) hD0) bSet.B_ext_subset_right

/-- Coefficientwise comparison allows a wrong-way coefficient on a
piece whose actual named mass is zero. -/
theorem nestedWeightedCut_le_of_coefficients {Γ : B}
    (w : I → ℚ) (v : J → ℚ) (C : I → K → ℚ) (D : J → K → ℚ) (M : K → bSet B)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ j, 0 ≤ v j) (hC : ∀ i k, 0 ≤ C i k) (hD : ∀ j k, 0 ≤ D j k)
    (hM : ∀ k, Γ ≤ M k ∈ᴮ roundedCutCarrier B)
    (hLo : ∀ k, Γ ≤ checkedCut 0 ⊆ᴮ M k)
    (hEach : ∀ k, (∑ i, w i * C i k) ≤ (∑ j, v j * D j k) ∨ Γ ≤ M k =ᴮ checkedCut 0) :
    Γ ≤ nestedWeightedCut w C M ⊆ᴮ nestedWeightedCut v D M := by
  let a (k : K) := ∑ i, w i * C i k
  let b (k : K) := ∑ j, v j * D j k
  have ha (k : K) : 0 ≤ a k := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hC i k))
  have hb (k : K) : 0 ≤ b k := Finset.sum_nonneg (fun j _ => mul_nonneg (hv j) (hD j k))
  have hScale (k : K) : Γ ≤ scaleCut (a k) (M k) ⊆ᴮ scaleCut (b k) (M k) := by
    rcases hEach k with h | h
    · exact scaleCut_coeff_le_of_nonnegative (hM k) (hLo k) (ha k) h
    · have hZero (r : ℚ) (hr : 0 ≤ r) : Γ ≤ scaleCut r (M k) =ᴮ checkedCut 0 := by
        exact bSet.bv_trans (scaleCut_congr r h)
          (le_top.trans (by simpa only [mul_zero] using (scaleCut_checked (B := B) r 0 hr)))
      have hEq := bSet.bv_trans (hZero (a k) (ha k)) (bSet.bv_symm (hZero (b k) (hb k)))
      exact bSet.bv_rw'' hEq bSet.subset_self bSet.B_ext_subset_right
  have hCompare : Γ ≤ finiteWeightedCut a M ⊆ᴮ finiteWeightedCut b M :=
    finiteCutSum_mono _ _ _ (fun i => hScale ((Fintype.equivFin K).symm i))
  have hL : Γ ≤ nestedWeightedCut w C M =ᴮ finiteWeightedCut a M :=
    finiteWeightedCut_compose w C M hw hC hM
  have hR : Γ ≤ nestedWeightedCut v D M =ᴮ finiteWeightedCut b M :=
    finiteWeightedCut_compose v D M hv hD hM
  have h' : Γ ≤ nestedWeightedCut w C M ⊆ᴮ finiteWeightedCut b M :=
    bSet.bv_rw'' (bSet.bv_symm hL) hCompare bSet.B_ext_subset_left
  exact bSet.bv_rw'' (bSet.bv_symm hR) h' bSet.B_ext_subset_right

#print axioms nestedWeightedCut_le_of_coefficients

end A4CH
