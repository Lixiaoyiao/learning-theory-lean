import A4CHNamedProbabilityLawFormula

/-! A genuine internal probability graph satisfies the same first-order
law. This gives both directions with canonical arithmetic names. -/

open A4Borel A4CodedNull A4BooleanReal Lattice Fol
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem probabilityBinaryUnionValue_eq {D : B} {U C W : bSet B}
    (h : D ≤ probabilityBinaryUnionValue U C W) : D ≤ W =ᴮ namedUnion₂ U C := by
  apply namedEvent_eq_of_mem
  intro z
  rw [namedUnion₂_mem]
  exact le_antisymm (le_inf inf_le_left (_root_.deduction.mpr (h.trans (iInf_le _ z) |>.trans biimp_mp)))
    (le_inf inf_le_left (_root_.deduction.mpr (h.trans (iInf_le _ z) |>.trans biimp_mpr)))

set_option maxHeartbeats 1200000 in
theorem NamedProbabilityCutGraph.finiteFormula_value {G : B} {X σ graph nulls : bSet B}
    (law : NamedProbabilityCutGraph G X σ graph nulls) :
    G ≤ namedProbabilityFiniteValue X σ graph (roundedCutCarrier B) (checkedCut 0) (checkedCut 1) nulls
      (namedProbabilityCutAdditionGraph B) := by
  refine le_inf (le_inf (le_inf (le_inf (le_inf (le_inf (le_inf law.sigma law.function)
    law.ambient) law.zero) law.one) ?_) ?_) ?_
  · exact le_iInf fun U => le_iInf fun p => _root_.deduction.mp (law.bounds U p)
  · apply le_iInf
    intro U
    apply le_iInf
    intro C
    apply le_iInf
    intro W
    apply le_iInf
    intro p
    apply le_iInf
    intro q
    apply le_iInf
    intro r
    rw [← _root_.deduction]
    let D := G ⊓ ((namedDisjointValue U C ⊓ probabilityBinaryUnionValue U C W) ⊓
      (((bSet.pair U p ∈ᴮ graph) ⊓ (bSet.pair C q ∈ᴮ graph)) ⊓ (bSet.pair W r ∈ᴮ graph)))
    have hG : D ≤ G := inf_le_left
    have hD : D ≤ namedDisjointValue U C := inf_le_right.trans (inf_le_left.trans inf_le_left)
    have hU : D ≤ bSet.pair U p ∈ᴮ graph := inf_le_right.trans (inf_le_right.trans (inf_le_left.trans inf_le_left))
    have hC : D ≤ bSet.pair C q ∈ᴮ graph := inf_le_right.trans (inf_le_right.trans (inf_le_left.trans inf_le_right))
    have hW : D ≤ bSet.pair W r ∈ᴮ graph := inf_le_right.trans (inf_le_right.trans inf_le_right)
    have hEq : D ≤ W =ᴮ namedUnion₂ U C :=
      probabilityBinaryUnionValue_eq (inf_le_right.trans (inf_le_left.trans inf_le_right))
    have hSub : D ≤ graph ⊆ᴮ bSet.prod σ (roundedCutCarrier B) := hG.trans (law.function.trans inf_le_right)
    exact namedProbabilityCutAdditionGraph_complete
      (bSet.mem_right_of_prod_mem (bSet.mem_of_mem_subset hSub hU))
      (bSet.mem_right_of_prod_mem (bSet.mem_of_mem_subset hSub hC))
      (law.disjointAdd D U C p q r hG hD hU hC (bSet.mem_congr (bSet.pair_congr hEq bSet.bv_refl) bSet.bv_refl hW))
  · apply le_iInf
    intro U
    apply le_iInf
    intro p
    rw [← _root_.deduction]
    have hZ := le_bihimp_iff.mp (law.null_iff U p)
    exact le_inf (_root_.deduction.mp hZ.1) (_root_.deduction.mp hZ.2)

private theorem countableCutSup_eq_indexedUnion {D : B} (P : ℕ → bSet B)
    (hP : ∀ n, D ≤ P n ∈ᴮ roundedCutCarrier B) :
    D ≤ countableCutSup P =ᴮ namedIndexedUnion P := by
  have hS : D ≤ namedIndexedUnion P ⊆ᴮ modelRationalNameCarrier B := by
    apply namedEvent_subset_of_mem
    intro z
    rw [namedIndexedUnion_mem,inf_iSup_eq']
    exact iSup_le fun n => bSet.mem_of_mem_subset (inf_le_left.trans (roundedCut_subset (hP n))) inf_le_right
  apply namedCut_eq_of_checked_mem (le_top.trans (cutName_subset _)) hS
  intro q
  change D ⊓ (rationalTag q ∈ᴮ countableCutSup P) = D ⊓ (rationalTag q ∈ᴮ namedIndexedUnion P)
  rw [countableCutSup_mem,namedIndexedUnion_mem]

set_option maxHeartbeats 1950000 in
theorem NamedProbabilityCutGraph.continuityFormula_value {G : B} {X σ graph nulls : bSet B}
    (law : NamedProbabilityCutGraph G X σ graph nulls) :
    G ≤ namedProbabilityContinuityValue σ graph := by
  obtain ⟨μ⟩ := law.exists_reading
  apply le_iInf
  intro f
  apply le_iInf
  intro U
  apply le_iInf
  intro r
  rw [← _root_.deduction]
  let D := G ⊓ ((bSet.is_func' bSet.omega σ f ⊓ seqUnionValue σ f U) ⊓
    (namedIncreasingSequenceValue f ⊓ (bSet.pair U r ∈ᴮ graph)))
  have hG : D ≤ G := inf_le_left
  have hF : D ≤ bSet.is_func' bSet.omega σ f := inf_le_right.trans (inf_le_left.trans inf_le_left)
  have hU : D ≤ seqUnionValue σ f U := inf_le_right.trans (inf_le_left.trans inf_le_right)
  have hInc : D ≤ namedIncreasingSequenceValue f := inf_le_right.trans (inf_le_right.trans inf_le_left)
  have hR : D ≤ bSet.pair U r ∈ᴮ graph := inf_le_right.trans (inf_le_right.trans inf_le_right)
  have hFn : D ≤ bSet.is_func graph := hG.trans (law.function.trans (inf_le_left.trans inf_le_left))
  have hDom : D ≤ U ∈ᴮ σ := bSet.mem_left_of_prod_mem
    (bSet.mem_of_mem_subset (hG.trans (law.function.trans inf_le_right)) hR)
  obtain ⟨A,hA⟩ := read_named_sequence hF
  let P (n : ℕ) := μ.mass (A n)
  have hAt (n : ℕ) : D ≤ bSet.pair (A n) (P n) ∈ᴮ graph :=
    (le_inf hG ((hA n).trans inf_le_left)).trans (μ.lookup _)
  have hMon (i j : ℕ) (hij : i ≤ j) : D ≤ A i ⊆ᴮ A j := by
    rcases lt_or_eq_of_le hij with hlt | rfl
    · exact (le_inf (hInc.trans (iInf_le _ (bSet.of_nat i)) |>.trans (iInf_le _ (bSet.of_nat j)) |>.trans
          (iInf_le _ (A i)) |>.trans (iInf_le _ (A j)))
        (le_inf (le_inf (le_inf bSet.of_nat_mem_omega bSet.of_nat_mem_omega) (bSet.of_nat_mem_of_lt' hlt))
          (le_inf ((hA i).trans inf_le_right) ((hA j).trans inf_le_right)))).trans bv_imp_elim
    · exact bSet.subset_self
  have hRm : D ≤ r =ᴮ μ.mass U := bSet.eq_of_is_func_of_eq hFn bSet.bv_refl hR
    ((le_inf hG hDom).trans (μ.lookup U))
  have hMass : D ≤ r =ᴮ namedIndexedUnion P := bSet.bv_trans
    (bSet.bv_trans hRm ((le_inf hG (namedSeqUnion_lookup A hA hF hU)).trans (μ.finite.congr _ _)))
    (bSet.bv_trans (μ.countable.from_below μ.finite.sigma A hG (fun i => (hA i).trans inf_le_left) hMon)
      (countableCutSup_eq_indexedUnion P (fun i => (le_inf hG ((hA i).trans inf_le_left)).trans (μ.finite.typed _))))
  apply le_iInf
  intro z
  have he : D ⊓ (z ∈ᴮ r) = D ⊓ (z ∈ᴮ namedIndexedUnion P) :=
    le_antisymm (le_inf inf_le_left (bSet.mem_congr bSet.bv_refl (inf_le_left.trans hMass) inf_le_right))
      (le_inf inf_le_left (bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans hMass)) inf_le_right))
  rw [namedIndexedUnion_mem,← namedSequenceMassMember_eq_known A P (hF.trans inf_le_left) hFn
    (fun i => (hA i).trans inf_le_left) (fun i => (hA i).trans inf_le_right) hAt] at he
  exact le_inf (_root_.deduction.mp (he.le.trans inf_le_right)) (_root_.deduction.mp (he.ge.trans inf_le_right))

/-- With the model's canonical cut arithmetic as parameters, the first-order
law agrees exactly with the named probability graph interface. -/
theorem namedProbabilityCutGraph_iff_canonicalLawFormula {G : B} {X σ graph nulls : bSet B} :
    NamedProbabilityCutGraph G X σ graph nulls ↔
      G ≤ boolean_realize_bounded_formula (S := V B)
        (namedProbabilityLawArguments X σ graph (roundedCutCarrier B) (checkedCut 0) (checkedCut 1) nulls
          (namedProbabilityCutAdditionGraph B)) namedProbabilityLawFormula .nil := by
  constructor
  · intro h
    rw [namedProbabilityLawFormula_realize]
    exact le_inf h.finiteFormula_value h.continuityFormula_value
  · exact namedProbabilityCutGraph_of_canonicalLawFormula

#print axioms namedProbabilityCutGraph_iff_canonicalLawFormula
end A4CH
