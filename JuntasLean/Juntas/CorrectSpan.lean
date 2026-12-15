import Juntas.ColumnIndependence
import Juntas.SpanTest

/-! Exact semantics of a positive span test and of all its deletions
on the simultaneous column-independence event. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding
variable {K Y N L : Type} [Field K] [DecidableEq K] [Fintype L]
    [Fintype N] [DecidableEq N] [AddCommGroup Y] [Module K Y]
    (A : N → Y) (Z : N → L → K) (v : L → K) {S T : Finset N}

omit [DecidableEq K] [DecidableEq N] in
theorem column_syndrome :
    columnTest v (syndromeMatrix A Z) = applyRows A (imageVector Z v) := by
  simp only [columnTest,LinearMap.coe_mk,AddHom.coe_mk,syndromeMatrix,applyRows,imageVector,
    smul_sum,smul_smul,smul_eq_mul,sum_smul]
  rw [sum_comm]

omit [DecidableEq K] in
theorem span_extend (x : ↥S → K) :
    spanMap K A S x = applyRows A (extendByZero x) := by
  change ∑ i : S, x i • A i = ∑ i, extendByZero x i • A i
  rw [← sum_subset (s₁ := S) (s₂ := univ) (subset_univ S)
    (fun i _ hi => show extendByZero x i • A i = 0 from by simp [extendByZero,hi])]
  rw [← sum_attach S]
  simp

theorem span_exact (h : IndependentOn K A T) (h₁ : S ⊆ T) (h₂ : active Z ⊆ T) :
    spanTest A v S (syndromeMatrix A Z) ↔ support (imageVector Z v) ⊆ S := by
  unfold spanTest
  rw [column_syndrome]
  constructor
  · rintro ⟨x,hx⟩
    rw [span_extend] at hx
    have he := h.unique ((extend_support x).trans h₁) ((covered_subset Z v).trans h₂) hx
    exact he ▸ extend_support x
  intro he
  exact ⟨fun i => imageVector Z v i.val,by rw [span_extend,extend_restrict he]⟩

def record (S : Finset N) (B : L → Y) :=
  S.filter (fun j => spanTest A v S B ∧ ¬ spanTest A v (S.erase j) B)

theorem deletion_exact (h : IndependentOn K A (S ∪ active Z)) :
    record A v S (syndromeMatrix A Z) =
      if support (imageVector Z v) ⊆ S then support (imageVector Z v) else ∅ := by
  let W := support (imageVector Z v)
  have he := span_exact A Z v h subset_union_left subset_union_right
  ext i
  rw [record,mem_filter,he,span_exact A Z v h
    ((erase_subset i S).trans subset_union_left) subset_union_right]
  change (i ∈ S ∧ W ⊆ S ∧ ¬ W ⊆ S.erase i) ↔ i ∈ if W ⊆ S then W else ∅
  by_cases hw : W ⊆ S
  · rw [if_pos hw]
    constructor
    · rintro ⟨_,_,hn⟩
      by_contra hi
      exact hn (fun j hj => mem_erase.mpr ⟨fun e => hi (e ▸ hj),hw hj⟩)
    exact fun hi => ⟨hw hi,hw,fun ha => notMem_erase i S (ha hi)⟩
  simp [hw]

end Juntas.Decoding
