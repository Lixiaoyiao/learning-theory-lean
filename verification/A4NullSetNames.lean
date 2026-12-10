import A4NullCoverCodes

/-! The subset of the internal binary reals named by a null-cover code. -/

open LeanPapers.DirectSums.Risk
open Set Lattice
open scoped bSet Flypitch

noncomputable section

/-- The guard and cover predicates define a Boolean-valued subset of the internal
powerset of the naturals. -/
def randomDecodedNullSet {I : Type} (code : bSet (RandomRealProbabilityAlgebra I)) :
    bSet (RandomRealProbabilityAlgebra I) :=
  bSet.subset.mk (u := bSet.bv_powerset bSet.omega)
    (fun i => randomNullCodeValid code ⊓
      randomNullCodeCovers code ((bSet.bv_powerset bSet.omega : bSet (RandomRealProbabilityAlgebra I)).func i))

theorem randomDecodedNullSet_subset {I : Type} (code : bSet (RandomRealProbabilityAlgebra I)) :
    (⊤ : RandomRealProbabilityAlgebra I) ≤ randomDecodedNullSet code ⊆ᴮ bSet.bv_powerset bSet.omega :=
  bSet.subset.mk_subset

theorem randomDecodedNullSet_mem {I : Type} (code real : bSet (RandomRealProbabilityAlgebra I)) :
    (real ∈ᴮ randomDecodedNullSet code) =
      (real ∈ᴮ bSet.bv_powerset bSet.omega) ⊓
        (randomNullCodeValid code ⊓ randomNullCodeCovers code real) := by
  let R := (bSet.bv_powerset bSet.omega : bSet (RandomRealProbabilityAlgebra I))
  let P (x : bSet (RandomRealProbabilityAlgebra I)) := randomNullCodeValid code ⊓ randomNullCodeCovers code x
  have hP : bSet.B_ext P := bSet.B_ext_inf bSet.B_ext_const (randomNullCodeCovers_real_congr code)
  change (real ∈ᴮ bSet.subset.mk (u := R) (fun i => P (R.func i))) = (real ∈ᴮ R) ⊓ P real
  apply le_antisymm
  · apply le_inf (bSet.mem_of_mem_subset.mk le_rfl)
    refine ((bSet.mem_subset.mk_iff (x := R)).mp le_rfl).trans ?_
    apply iSup_le
    intro i
    apply le_trans _ (hP (R.func i) real)
    apply le_inf
    · rw [bSet.bv_eq_symm]
      exact inf_le_left
    · exact inf_le_right.trans inf_le_left
  · apply (bSet.mem_subset.mk_iff (x := R)).mpr
    rw [bSet.mem_unfold, iSup_inf_eq']
    apply iSup_le
    intro i
    apply le_iSup_of_le i
    refine le_inf (inf_le_left.trans inf_le_right) (le_inf ?_ (inf_le_left.trans inf_le_left))
    exact (le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans (hP real (R.func i))

/-- For a fresh coordinate, membership in the decoded named set has value bottom. -/
theorem randomDecodedNullSet_fresh {I : Type} (code : bSet (RandomRealProbabilityAlgebra I)) :
    ∃ S : Set I, S.Countable ∧ ∀ j ∉ S, (randomRealName j ∈ᴮ randomDecodedNullSet code) = ⊥ := by
  obtain ⟨S,hS,hFresh⟩ := randomNullCode_fresh code
  refine ⟨S,hS,fun j hj => ?_⟩
  rw [randomDecodedNullSet_mem,hFresh j hj,inf_bot_eq]

#print axioms randomDecodedNullSet_mem
#print axioms randomDecodedNullSet_fresh

end
