import LeanPapers.LowRankCuts.Ambiguity

/-! Compatible witness terms need not survive the simultaneous block switch. -/

namespace LeanPapers.LowRankCuts

private def twoBlocks (i : Fin 3) : Bool := decide (i ≠ 0)

private def negativeAcrossBlocks : Conjunction (Fin 3) := ⟨{0,2},fun i => decide (i = 0)⟩
private def witnessInSecondBlock : Conjunction (Fin 3) := ⟨{1},fun _ => true⟩

/-- Block 0 consists of `a` and block 1 consists of `b,c`. The terms
`a ∧ ¬c` and `b` are compatible and witnessed by distinct single switches.
Switching both blocks makes `c` true and invalidates the first witness. -/
theorem compatible_switch_witnesses_counterexample :
    let base : Cube (Fin 3) := fun _ => false
    (¬negativeAcrossBlocks.holds base) ∧ (¬witnessInSecondBlock.holds base) ∧
    negativeAcrossBlocks.holds (switchBlock twoBlocks base false) ∧
    witnessInSecondBlock.holds (switchBlock twoBlocks base true) ∧
    (∃ z, negativeAcrossBlocks.holds z ∧ witnessInSecondBlock.holds z) ∧
    ¬negativeAcrossBlocks.holds (switchBlock twoBlocks (switchBlock twoBlocks base false) true) := by
  dsimp only
  refine ⟨?_,?_,?_,?_,⟨fun i => decide (i ≠ 2),?_,?_⟩,?_⟩
  · intro h
    exact Bool.false_ne_true (h 0 (by decide))
  · intro h
    exact Bool.false_ne_true (h 1 (by decide))
  · intro i hi
    fin_cases i <;> rfl
  · intro i hi
    fin_cases i <;> first | rfl | exact False.elim ((show ¬ _ from by decide) hi)
  · intro i hi
    fin_cases i <;> first | rfl | exact False.elim ((show ¬ _ from by decide) hi)
  · intro i hi
    fin_cases i <;> first | rfl | exact False.elim ((show ¬ _ from by decide) hi)
  · intro h
    exact (by decide : true ≠ false) (h 2 (by decide))

end LeanPapers.LowRankCuts
