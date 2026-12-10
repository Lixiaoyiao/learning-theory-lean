import A4BooleanGridArithmetic

/-! Finite sums and rationally weighted sums of actual rounded cut names. -/

open A4BooleanReal Lattice
open scoped bSet Flypitch Classical BigOperators

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem addCut_subset_mono {Γ : B} {C D C' D' : bSet B}
    (hC : Γ ≤ C ⊆ᴮ C') (hD : Γ ≤ D ⊆ᴮ D') :
    Γ ≤ addCut C D ⊆ᴮ addCut C' D' := by
  apply cutSubset_of_checked (C := addCut C D) (D := addCut C' D') (le_top.trans (cutName_subset _))
  intro q
  rw [addCut_mem,addCut_mem,inf_iSup_eq']
  apply iSup_le
  intro ab
  apply le_iSup_of_le ab
  exact le_inf (bSet.mem_of_mem_subset (inf_le_left.trans hC) (inf_le_right.trans inf_le_left))
    (bSet.mem_of_mem_subset (inf_le_left.trans hD) (inf_le_right.trans inf_le_right))

theorem scaleCut_subset_mono {Γ : B} (w : ℚ) {C D : bSet B} (h : Γ ≤ C ⊆ᴮ D) :
    Γ ≤ scaleCut w C ⊆ᴮ scaleCut w D := by
  by_cases hw : 0 < w
  · have hs : Γ ≤ scaleCut w C ⊆ᴮ modelRationalNameCarrier B := by
      rw [scaleCut,if_pos hw]
      exact le_top.trans (cutName_subset _)
    apply cutSubset_of_checked hs
    intro q
    rw [scaleCut_mem hw,scaleCut_mem hw]
    exact bSet.mem_of_mem_subset (inf_le_left.trans h) inf_le_right
  · simp only [scaleCut,if_neg hw]
    rw [bSet.subset_unfold']
    exact le_iInf (fun _ => deduction.mp inf_le_right)

def finiteCutSum : (n : ℕ) → (Fin n → bSet B) → bSet B
  | 0, _ => checkedCut 0
  | n+1, C => addCut (C 0) (finiteCutSum n (C ∘ Fin.succ))

theorem finiteCutSum_typed {Γ : B} (n : ℕ) (C : Fin n → bSet B)
    (h : ∀ i, Γ ≤ C i ∈ᴮ roundedCutCarrier B) :
    Γ ≤ finiteCutSum n C ∈ᴮ roundedCutCarrier B := by
  induction n with
  | zero => exact le_top.trans (checkedCut_typed 0)
  | succ n ih => exact addCut_typed (h 0) (ih _ (fun i => h i.succ))

theorem finiteCutSum_congr {Γ : B} (n : ℕ) (C D : Fin n → bSet B)
    (h : ∀ i, Γ ≤ C i =ᴮ D i) : Γ ≤ finiteCutSum n C =ᴮ finiteCutSum n D := by
  induction n with
  | zero => exact bSet.bv_refl
  | succ n ih => exact addCut_congr (h 0) (ih _ _ (fun i => h i.succ))

theorem finiteCutSum_mono {Γ : B} (n : ℕ) (C D : Fin n → bSet B)
    (h : ∀ i, Γ ≤ C i ⊆ᴮ D i) : Γ ≤ finiteCutSum n C ⊆ᴮ finiteCutSum n D := by
  induction n with
  | zero =>
    rw [bSet.subset_unfold']
    exact le_iInf (fun _ => deduction.mp inf_le_right)
  | succ n ih => exact addCut_subset_mono (h 0) (ih _ _ (fun i => h i.succ))

theorem finiteCutSum_checked (n : ℕ) (a : Fin n → ℚ) :
    (⊤ : B) ≤ finiteCutSum n (fun i => checkedCut (a i)) =ᴮ checkedCut (∑ i, a i) := by
  induction n with
  | zero =>
    simp only [finiteCutSum,Finset.univ_eq_empty,Finset.sum_empty]
    exact bSet.bv_refl
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact bSet.bv_trans (addCut_congr bSet.bv_refl (ih (fun i => a i.succ))) (addCut_checked _ _)

/-- Weighted sum in the internal rounded-cut representation. -/
def finiteWeightedCut {F : Type} [Fintype F] (w : F → ℚ) (C : F → bSet B) : bSet B :=
  finiteCutSum (Fintype.card F) (fun i =>
    let z := (Fintype.equivFin F).symm i
    scaleCut (w z) (C z))

theorem finiteWeightedCut_typed {F : Type} [Fintype F] {Γ : B} (w : F → ℚ) (C : F → bSet B)
    (h : ∀ i, Γ ≤ C i ∈ᴮ roundedCutCarrier B) :
    Γ ≤ finiteWeightedCut w C ∈ᴮ roundedCutCarrier B :=
  finiteCutSum_typed _ _ (fun _ => scaleCut_typed _ (h _))

theorem finiteWeightedCut_congr {F : Type} [Fintype F] {Γ : B} (w : F → ℚ) (C D : F → bSet B)
    (h : ∀ i, Γ ≤ C i =ᴮ D i) : Γ ≤ finiteWeightedCut w C =ᴮ finiteWeightedCut w D :=
  finiteCutSum_congr _ _ _ (fun _ => scaleCut_congr _ (h _))

theorem finiteWeightedCut_mono {F : Type} [Fintype F] {Γ : B} (w : F → ℚ) (C D : F → bSet B)
    (h : ∀ i, Γ ≤ C i ⊆ᴮ D i) : Γ ≤ finiteWeightedCut w C ⊆ᴮ finiteWeightedCut w D :=
  finiteCutSum_mono _ _ _ (fun _ => scaleCut_subset_mono _ (h _))

theorem finiteWeightedCut_checked {F : Type} [Fintype F] (w a : F → ℚ) (hw : ∀ i, 0 ≤ w i) :
    (⊤ : B) ≤ finiteWeightedCut w (fun i => checkedCut (a i)) =ᴮ checkedCut (∑ i, w i * a i) := by
  let e := (Fintype.equivFin F).symm
  have hSum : (∑ i : Fin (Fintype.card F), w (e i) * a (e i)) = ∑ i, w i * a i :=
    Equiv.sum_comp e (fun i => w i * a i)
  have h := finiteCutSum_congr (Fintype.card F)
    (fun i => scaleCut (w (e i)) (checkedCut (a (e i)) : bSet B))
    (fun i => checkedCut (w (e i) * a (e i)))
    (fun i => scaleCut_checked _ _ (hw (e i)))
  exact bSet.bv_trans h ((finiteCutSum_checked _ _).trans_eq (by rw [hSum]))

#print axioms finiteWeightedCut_mono
#print axioms finiteWeightedCut_checked

end A4CH
