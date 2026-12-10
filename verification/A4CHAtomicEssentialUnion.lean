import A4CHDisjointTestLayers

/-! The positive earliest layers select an internally countable
essential subfamily of the actual measurable tests. -/

open Lattice A4Borel A4CodedNull
open scoped Flypitch bSet

noncomputable section

namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def namedEssentialTestIndices (X U R N : bSet B) : bSet B :=
  namedNonnullLabels X U (namedEarliestTestGraph X U R) N

def namedEssentialTestUnion (X U R N : bSet B) : bSet B :=
  namedBadUnion X (namedEssentialTestIndices X U R N) R

def namedUncoveredTest (X U R N i : bSet B) : bSet B :=
  bSet.subset.mk (u := X) (fun k =>
    (bSet.pair i (X.func k) ∈ᴮ R) ⊓ ((X.func k ∈ᴮ namedEssentialTestUnion X U R N)ᶜ))

theorem namedUncoveredTest_mem (X U R N i x : bSet B) :
    (x ∈ᴮ namedUncoveredTest X U R N i) = (x ∈ᴮ X) ⊓
      ((bSet.pair i x ∈ᴮ R) ⊓ (x ∈ᴮ namedEssentialTestUnion X U R N)ᶜ) :=
  comprehension_mem_value X _ (bSet.B_ext_inf bSet.B_ext_pair_mem_right
    (bSet.B_ext_neg (h := bSet.B_ext_mem_left))) x

private def guardedNullLayer (X U R N i : bSet B) : bSet B :=
  let L := namedEarliestTestLayer X U R i
  bSet.subset.mk (u := X) (fun k => (L ∈ᴮ N) ⊓ (X.func k ∈ᴮ L))

private theorem guardedNullLayer_mem (X U R N i x : bSet B) :
    (x ∈ᴮ guardedNullLayer X U R N i) =
      (x ∈ᴮ X) ⊓ ((namedEarliestTestLayer X U R i ∈ᴮ N) ⊓ (x ∈ᴮ namedEarliestTestLayer X U R i)) :=
  comprehension_mem_value X _ (bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_mem_left) x

private theorem null_lower_set {Γ : B} {N P Q : bSet B}
    (hN : Γ ≤ sigmaIdealClosureValue N) (hQ : Γ ≤ Q ∈ᴮ N)
    (hSub : Γ ≤ P ⊆ᴮ Q) : Γ ≤ P ∈ᴮ N :=
  (le_inf (((hN.trans inf_le_left).trans (iInf_le _ Q)).trans (iInf_le _ P)) (le_inf hQ hSub)).trans bv_imp_elim

private theorem guardedNullLayer_null {Γ : B} {X U R N i : bSet B}
    (hN : Γ ≤ sigmaIdealClosureValue N) (hEmpty : Γ ≤ (∅ : bSet B) ∈ᴮ N) :
    Γ ≤ guardedNullLayer X U R N i ∈ᴮ N := by
  let L := namedEarliestTestLayer X U R i
  let e := L ∈ᴮ N
  have he : Γ = (Γ ⊓ e) ⊔ (Γ ⊓ eᶜ) := by rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
  rw [he]
  apply sup_le
  · apply null_lower_set (inf_le_left.trans hN) (show Γ ⊓ e ≤ L ∈ᴮ N from inf_le_right)
    rw [bSet.subset_unfold']
    apply le_iInf
    intro x
    rw [← deduction,guardedNullLayer_mem]
    exact inf_le_right.trans (inf_le_right.trans inf_le_right)
  · apply null_lower_set (inf_le_left.trans hN) (inf_le_left.trans hEmpty)
    rw [bSet.subset_unfold']
    apply le_iInf
    intro x
    rw [← deduction,guardedNullLayer_mem]
    exact ((le_inf (inf_le_right.trans (inf_le_right.trans inf_le_left))
      (inf_le_left.trans inf_le_right)).trans_eq inf_compl_eq_bot).trans bot_le

private theorem guardedNullLayer_index_ext (X U R N x : bSet B) :
    bSet.B_ext (fun i => x ∈ᴮ guardedNullLayer X U R N i) := by
  intro i j
  change (i =ᴮ j) ⊓ (x ∈ᴮ guardedNullLayer X U R N i) ≤ x ∈ᴮ guardedNullLayer X U R N j
  rw [guardedNullLayer_mem,guardedNullLayer_mem]
  let L (i : bSet B) := namedEarliestTestLayer X U R i
  let Δ := (i =ᴮ j) ⊓ ((x ∈ᴮ X) ⊓ ((L i ∈ᴮ N) ⊓ (x ∈ᴮ L i)))
  have he : Δ ≤ L i =ᴮ L j := namedEarliestTestLayer_congr X U R inf_le_left
  exact le_inf (inf_le_right.trans inf_le_left) (le_inf
    (bSet.mem_congr he bSet.bv_refl (inf_le_right.trans (inf_le_right.trans inf_le_left)))
    (bSet.mem_congr bSet.bv_refl he (inf_le_right.trans (inf_le_right.trans inf_le_right))))

private def guardedNullLayerRelation (X U R N : bSet B) : bSet B :=
  namedPairRelation U X (fun i x => x ∈ᴮ guardedNullLayer X U R N i)

private theorem guardedNullLayerRelation_pair (X U R N i x : bSet B) :
    (bSet.pair i x ∈ᴮ guardedNullLayerRelation X U R N) =
      ((i ∈ᴮ U) ⊓ (x ∈ᴮ X)) ⊓ (x ∈ᴮ guardedNullLayer X U R N i) :=
  namedPairRelation_mem U X _ (guardedNullLayer_index_ext X U R N)
    (fun _ => bSet.B_ext_mem_left) i x

/-- Every single test loses only a null subset when restricting to the
union of the selected tests. Only that test's countable prefix is used
in the exceptional union. -/
theorem omegaOne_namedUncoveredTest_null {Γ : B} {X R N i : bSet B}
    (hN : Γ ≤ sigmaIdealClosureValue N) (hEmpty : Γ ≤ (∅ : bSet B) ∈ᴮ N)
    (hi : Γ ≤ i ∈ᴮ omegaOne) : Γ ≤ namedUncoveredTest X omegaOne R N i ∈ᴮ N := by
  let U : bSet B := omegaOne
  let J := namedEssentialTestIndices X U R N
  let C := namedEssentialTestUnion X U R N
  let A (j : bSet B) := guardedNullLayer X U R N j
  let Q := guardedNullLayerRelation X U R N
  let Earlier := namedBadUnion X i Q
  have hOrd : Γ ≤ bSet.Ord U := bSet.check_Ord PSet.aleph_one_Ord
  have hBefore : Γ ≤ Earlier ∈ᴮ N := by
    apply omegaOne_prefix_badUnion_null hN hEmpty hi
    apply le_iInf
    intro j
    rw [← deduction]
    apply le_iSup_of_le (A j)
    refine le_inf (inf_le_left.trans (guardedNullLayer_null hN hEmpty)) ?_
    apply le_iInf
    intro x
    rw [← deduction,guardedNullLayerRelation_pair]
    exact inf_le_right.trans (inf_le_right.trans inf_le_right)
  let F (n : ℕ) := if n = 0 then A i else Earlier
  have hOwn : Γ ≤ A i ∈ᴮ N := guardedNullLayer_null hN hEmpty
  have hF (n : ℕ) : Γ ≤ F n ∈ᴮ N := by
    by_cases hn : n = 0 <;> simp [F,hn,hOwn,hBefore]
  apply null_lower_set hN (namedIndexedUnion_null F hN hF)
  rw [bSet.subset_unfold']
  apply le_iInf
  intro x
  rw [← deduction,namedUncoveredTest_mem,namedIndexedUnion_mem]
  let Δ := Γ ⊓ ((x ∈ᴮ X) ⊓ ((bSet.pair i x ∈ᴮ R) ⊓ (x ∈ᴮ C)ᶜ))
  let P (j : bSet B) := bSet.pair j x ∈ᴮ R
  have hX : Δ ≤ x ∈ᴮ X := inf_le_right.trans inf_le_left
  have hC : Δ ≤ (x ∈ᴮ C)ᶜ := inf_le_right.trans (inf_le_right.trans inf_le_right)
  have hEx : Δ ≤ ⨆ j : bSet B, earliestValue U P j := earliestValue_exists P bSet.B_ext_pair_mem_left
    (inf_le_left.trans (hOrd.trans (inf_le_left.trans inf_le_right)))
    (le_iSup_of_le i (le_inf (inf_le_left.trans hi) (inf_le_right.trans (inf_le_right.trans inf_le_left))))
  refine (le_inf le_rfl hEx).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro j
  let Θ := Δ ⊓ earliestValue U P j
  let L := namedEarliestTestLayer X U R j
  have hj : Θ ≤ j ∈ᴮ U := inf_le_right.trans (inf_le_left.trans inf_le_left)
  have hx : Θ ≤ x ∈ᴮ X := inf_le_left.trans hX
  have hL : Θ ≤ x ∈ᴮ L := by
    rw [namedEarliestTestLayer_mem]
    exact le_inf hx inf_le_right
  have hNull : Θ ≤ L ∈ᴮ N := by
    rw [← compl_compl (L ∈ᴮ N)]
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    have hJ : Θ ⊓ (L ∈ᴮ N)ᶜ ≤ j ∈ᴮ J := by
      change _ ≤ j ∈ᴮ namedNonnullLabels X U (namedEarliestTestGraph X U R) N
      rw [namedNonnullLabels_mem]
      exact le_inf (inf_le_left.trans hj) inf_le_right
    have hHit : Θ ⊓ (L ∈ᴮ N)ᶜ ≤ x ∈ᴮ C := by
      change _ ≤ x ∈ᴮ namedBadUnion X J R
      rw [namedBadUnion_mem]
      exact le_inf (inf_le_left.trans hx) (le_iSup_of_le j (le_inf hJ
        (inf_le_left.trans (inf_le_right.trans (inf_le_left.trans inf_le_right)))))
    exact (le_inf hHit (inf_le_left.trans (inf_le_left.trans hC))).trans_eq inf_compl_eq_bot
  have hGuard : Θ ≤ x ∈ᴮ A j := by
    rw [guardedNullLayer_mem]
    exact le_inf hx (le_inf hNull hL)
  have hjle : Θ ≤ (j =ᴮ i) ⊔ (j ∈ᴮ i) := earliestValue_le_candidate
    (inf_le_left.trans (inf_le_left.trans hOrd)) inf_le_right
    (le_inf (inf_le_left.trans (inf_le_left.trans hi))
      (inf_le_left.trans (inf_le_right.trans (inf_le_right.trans inf_le_left))))
  refine (le_inf le_rfl hjle).trans ?_
  rw [inf_sup_left]
  apply sup_le
  · apply le_iSup_of_le 0
    change _ ≤ x ∈ᴮ F 0
    rw [show F 0 = A i from if_pos rfl]
    exact (le_inf inf_le_right (inf_le_left.trans hGuard)).trans (guardedNullLayer_index_ext X U R N x j i)
  · apply le_iSup_of_le 1
    change _ ≤ x ∈ᴮ F 1
    rw [show F 1 = Earlier from if_neg (by decide),namedBadUnion_mem]
    apply le_inf (inf_le_left.trans hx)
    apply le_iSup_of_le j
    rw [guardedNullLayerRelation_pair]
    exact le_inf inf_le_right (le_inf (le_inf (inf_le_left.trans hj) (inf_le_left.trans hx)) (inf_le_left.trans hGuard))

/-- An actual internally countable essential subfamily of the measurable
indexed tests exists under the elementary laws of the named probability.
Its union is measurable and each original test is covered modulo null. -/
theorem omegaOne_essential_test_subfamily {Γ : B} {X S R N measure reals : bSet B}
    (hS : Γ ≤ sigmaFamilyValue X S) (hN : Γ ≤ sigmaIdealClosureValue N)
    (hEmpty : Γ ≤ (∅ : bSet B) ∈ᴮ N)
    (hSec : Γ ≤ ⨅ i : bSet B, (i ∈ᴮ omegaOne) ⟹ (namedRelationSection X R i ∈ᴮ S))
    (hAdd : Γ ≤ namedStrictMeasureAdditive (namedProbabilityAbove measure reals))
    (hBound : Γ ≤ namedStrictMeasureBounded X (namedProbabilityAbove measure reals))
    (hApprox : Γ ≤ ⨅ A : bSet B, (A ∈ᴮ S) ⟹
      ((A ∈ᴮ N)ᶜ ⟹ ⨆ k : ℕ, namedProbabilityAbove measure reals A (labelFiberThreshold k))) :
    let J := namedEssentialTestIndices X omegaOne R N
    (Γ ≤ J ⊆ᴮ omegaOne) ∧
      (Γ ≤ bSet.injects_into J bSet.omega) ∧ (Γ ≤ namedEssentialTestUnion X omegaOne R N ∈ᴮ S) ∧
      (Γ ≤ ⨅ i : bSet B, (i ∈ᴮ omegaOne) ⟹ (namedUncoveredTest X omegaOne R N i ∈ᴮ N)) := by
  let U : bSet B := omegaOne
  let J := namedEssentialTestIndices X U R N
  let G := namedEarliestTestGraph X U R
  let gt := namedProbabilityAbove measure reals
  have hSub : Γ ≤ J ⊆ᴮ U := bSet.subset.mk_subset
  have hExt (r : ℚ) : bSet.B_ext (fun i => gt (namedLabelFiber X G i) r) :=
    bSet.B_ext_term (fun A => gt A r) (namedLabelFiber X G)
      (bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf
        (bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_left) bSet.B_ext_const))
      (namedEarliestTestLayer_congr X U R)
  have hCount : Γ ≤ bSet.injects_into J bSet.omega := by
    apply namedNonnullLabels_countable
      (namedEarliestTestGraph_functional X U R (bSet.check_Ord PSet.aleph_one_Ord)) hAdd hBound hExt
    apply le_iInf
    intro i
    rw [← deduction]
    have hM : Γ ⊓ (i ∈ᴮ U) ≤ namedEarliestTestLayer X U R i ∈ᴮ S :=
      omegaOne_namedEarliestTestLayer_sigma (inf_le_left.trans hS) inf_le_right (inf_le_left.trans hSec)
    exact (le_inf (inf_le_left.trans (hApprox.trans (iInf_le _ (namedEarliestTestLayer X U R i)))) hM).trans bv_imp_elim
  refine ⟨hSub,hCount,?_,?_⟩
  · apply namedSectionUnion_sigma hS hCount
    apply le_iInf
    intro i
    rw [← deduction]
    exact (le_inf (inf_le_left.trans (hSec.trans (iInf_le _ i)))
      (bSet.mem_of_mem_subset (inf_le_left.trans hSub) inf_le_right)).trans bv_imp_elim
  · exact le_iInf fun i => deduction.mp
      (omegaOne_namedUncoveredTest_null (inf_le_left.trans hN) (inf_le_left.trans hEmpty)
        (show Γ ⊓ (i ∈ᴮ U) ≤ i ∈ᴮ omegaOne from inf_le_right))

#print axioms omegaOne_namedUncoveredTest_null
#print axioms omegaOne_essential_test_subfamily

end A4CH

