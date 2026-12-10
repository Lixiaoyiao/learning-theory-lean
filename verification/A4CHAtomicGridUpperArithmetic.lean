import A4CHUpperGridArithmetic
import A4CHAtomicExperiment

/-! The same arithmetic names used by the direct-sum cut comparison
satisfy the mixed upper learner's actual graph requirements. -/

open Lattice A4BooleanReal A4SectionRisk
open scoped Flypitch bSet

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem atomicGridNames_upperArithmetic {Γ : B} (d : ModelRiskCutNames B) :
    NamedUpperGridArithmetic Γ (atomicGridNames d) := by
  let E := atomicGridNames d
  have hAr := atomicGridNames_arithmetic d
  have hFunc : (⊤ : B) ≤ bSet.is_func E.succ := by
    let I := {p : ℕ × ℕ // p.2 = p.1 + 1}
    change (⊤ : B) ≤ bSet.is_func (bSet.mk I
      (fun i => bSet.pair (bSet.of_nat i.val.1) (bSet.of_nat i.val.2)) (fun _ => ⊤))
    apply namedGraph_functional
    intro i j
    by_cases h : i.val.1 = j.val.1
    · have he : i.val.2 = j.val.2 := i.property.trans (by rw [h,← j.property])
      rw [he]
      exact le_top.trans bSet.bv_refl
    · rw [bSet.of_nat_inj' h]
      exact bot_le
  have hZero : (⊤ : B) ≤ (atomicGridNames d).realZero =ᴮ checkedCut 0 := by
    change (⊤ : B) ≤ groundRealCut B (0:ℝ) =ᴮ checkedCut 0
    simpa only [Rat.cast_zero] using (groundRealCut_checked (B := B) 0)
  refine ⟨rfl,rfl,rfl,le_top.trans modelWeightedAddGraph_is_func,rfl,rfl,
    le_top.trans hZero,le_top.trans hFunc,?_,?_⟩
  · intro m j h
    rw [hAr.natOrder j m,if_pos h]
    exact le_top
  · exact fun j => le_top.trans (hAr.successor j)

#print axioms atomicGridNames_upperArithmetic
end A4CH
