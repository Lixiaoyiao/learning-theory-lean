import A4BooleanDedekindCuts
import A4CHAtomicProbability

/-! The weighted summation graph of the original grid formula. -/

open Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4BooleanReal

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem groundRealCut_checked (a : ℚ) :
    (⊤ : B) ≤ A4CH.groundRealCut B (a : ℝ) =ᴮ checkedCut a := by
  let c := A4CH.groundRealCut B (a : ℝ)
  have hc : (⊤ : B) ≤ c ⊆ᴮ modelRationalNameCarrier B := by
    rw [bSet.subset_unfold']
    apply le_iInf
    intro q
    rw [← deduction,top_inf_eq,bSet.mem_unfold]
    apply iSup_le
    intro t
    let k : ℚ := t.val
    have htag : (⊤ : B) ≤ rationalTag k ∈ᴮ modelRationalNameCarrier B :=
      bSet.mem_mk' (modelRationalNameCarrier B) k
    exact bSet.mem_congr (bSet.bv_symm inf_le_right) bSet.bv_refl (le_top.trans htag)
  have he (q : ℚ) : (rationalTag q ∈ᴮ c) = (rationalTag q ∈ᴮ (checkedCut a : bSet B)) := by
    change (A4CH.groundRatTag B q ∈ᴮ A4CH.groundRealCut B (a : ℝ)) = _
    simp only [A4CH.groundRealCut_mem_rat,checkedCut_mem,Rat.cast_lt]
  apply bSet.subset_ext (cutSubset_of_checked (D := checkedCut a) hc (fun q => ?_))
    (cutSubset_of_checked (C := checkedCut a) (D := c) (cutName_subset _) (fun q => ?_))
  · rw [he,top_inf_eq]
  · rw [he,top_inf_eq]

private def addKey (m j : ℕ) (p u : bSet B) : bSet B :=
  bSet.pair (bSet.of_nat m) (bSet.pair (bSet.of_nat j) (bSet.pair p u))

private def addValue (m j : ℕ) (p u : bSet B) : bSet B :=
  addCut u (scaleCut ((j : ℚ)/m) p)

def modelWeightedAddGraph (B : Type) [NontrivialCompleteBooleanAlgebra B] : bSet B :=
  let R := roundedCutCarrier B
  bSet.mk (ℕ × ℕ × R.type × R.type)
    (fun a => bSet.pair (addKey a.1 a.2.1 (R.func a.2.2.1) (R.func a.2.2.2))
      (addValue a.1 a.2.1 (R.func a.2.2.1) (R.func a.2.2.2)))
    (fun a => R.bval a.2.2.1 ⊓ R.bval a.2.2.2)

theorem modelWeightedAddGraph_unique (m j : ℕ) (p u z : bSet B) :
    (bSet.pair (addKey m j p u) z ∈ᴮ modelWeightedAddGraph B) ≤ z =ᴮ addValue m j p u := by
  rw [modelWeightedAddGraph,bSet.mem_unfold]
  apply iSup_le
  rintro ⟨m',j',i,k⟩
  let R := roundedCutCarrier B
  let X := R.func i
  let Y := R.func k
  let Δ := (R.bval i ⊓ R.bval k) ⊓
    (bSet.pair (addKey m j p u) z =ᴮ bSet.pair (addKey m' j' X Y) (addValue m' j' X Y))
  have hPair := bSet.pair_eq_pair_iff.mp (show Δ ≤ _ from inf_le_right :
    Δ ≤ bSet.pair (addKey m j p u) z =ᴮ bSet.pair (addKey m' j' X Y) (addValue m' j' X Y))
  have h1 := bSet.pair_eq_pair_iff.mp hPair.1
  have h2 := bSet.pair_eq_pair_iff.mp h1.2
  by_cases hm : m = m'
  · subst m'
    by_cases hj : j = j'
    · subst j'
      have h3 := bSet.pair_eq_pair_iff.mp h2.2
      exact bSet.bv_trans hPair.2
        (addCut_congr (bSet.bv_symm h3.2) (scaleCut_congr _ (bSet.bv_symm h3.1)))
    · exact (h2.1.trans_eq (bSet.of_nat_inj' hj)).trans bot_le
  · exact (h1.1.trans_eq (bSet.of_nat_inj' hm)).trans bot_le

set_option maxHeartbeats 1000000 in
theorem modelWeightedAddGraph_eval {Γ : B} (m j : ℕ) (p u : bSet B)
    (hp : Γ ≤ p ∈ᴮ roundedCutCarrier B) (hu : Γ ≤ u ∈ᴮ roundedCutCarrier B) :
    Γ ≤ (addValue m j p u ∈ᴮ roundedCutCarrier B) ⊓
      (bSet.pair (addKey m j p u) (addValue m j p u) ∈ᴮ modelWeightedAddGraph B) := by
  refine le_inf (addCut_typed hu (scaleCut_typed _ hp)) ?_
  let R := roundedCutCarrier B
  rw [bSet.mem_unfold] at hp hu
  refine (le_inf hp hu).trans ?_
  rw [iSup_inf_eq']
  apply iSup_le
  intro i
  rw [inf_iSup_eq']
  apply iSup_le
  intro k
  let Δ := (R.bval i ⊓ (p =ᴮ R.func i)) ⊓ (R.bval k ⊓ (u =ᴮ R.func k))
  have hP : Δ ≤ p =ᴮ R.func i := inf_le_left.trans inf_le_right
  have hU : Δ ≤ u =ᴮ R.func k := inf_le_right.trans inf_le_right
  have hK : Δ ≤ addKey m j p u =ᴮ addKey m j (R.func i) (R.func k) :=
    bSet.pair_congr bSet.bv_refl (bSet.pair_congr bSet.bv_refl (bSet.pair_congr hP hU))
  have hV : Δ ≤ addValue m j p u =ᴮ addValue m j (R.func i) (R.func k) :=
    addCut_congr hU (scaleCut_congr _ hP)
  rw [modelWeightedAddGraph,bSet.mem_unfold]
  exact le_iSup_of_le (m,j,i,k) (le_inf (le_inf (inf_le_left.trans inf_le_left)
    (inf_le_right.trans inf_le_left)) (bSet.pair_congr hK hV))

theorem modelWeightedAddGraph_checked (m j : ℕ) (p u : ℚ) :
    (⊤ : B) ≤ bSet.pair (bSet.pair (bSet.of_nat m) (bSet.pair (bSet.of_nat j)
      (bSet.pair (checkedCut p) (checkedCut u)))) (checkedCut (u + ((j : ℚ)/m)*p)) ∈ᴮ modelWeightedAddGraph B := by
  have h := (modelWeightedAddGraph_eval (B := B) m j (checkedCut p) (checkedCut u)
    (checkedCut_typed p) (checkedCut_typed u)).trans inf_le_right
  exact bSet.mem_congr (bSet.pair_congr bSet.bv_refl (weightedAdd_checked m j u p)) bSet.bv_refl h

#print axioms groundRealCut_checked
#print axioms modelWeightedAddGraph_eval
#print axioms modelWeightedAddGraph_unique
#print axioms modelWeightedAddGraph_checked

end A4BooleanReal
