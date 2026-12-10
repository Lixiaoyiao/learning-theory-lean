import A4FirstOrderRealConstants
import A4FirstOrderProbabilityAdditionGraph
import A4FirstOrderWholeMeshFloor
import A4FirstOrderWeightedGridGraph
import A4CHAtomicExperiment

/-! Identify the arithmetic graphs already installed by the atomic
risk comparison with the canonical first-order graph interpretations. -/

open Lattice A4BooleanReal A4NaturalFormula A4SectionRisk
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

open private checkedOrderGraph from A4CHAtomicExperiment

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem atomicGridNames_natOrder_eq (d : ModelRiskCutNames B) :
    (atomicGridNames d).natOrder = modelNatLEGraph B := rfl

theorem atomicGridNames_succ_eq (d : ModelRiskCutNames B) :
    (⊤ : B) ≤ (atomicGridNames d).succ =ᴮ modelNatSuccGraph B := by
  have hm (z : bSet B) :
      (z ∈ᴮ (atomicGridNames d).succ) = (z ∈ᴮ modelNatSuccGraph B) := by
    rw [bSet.mem_unfold,bSet.mem_unfold]
    change (⨆ p : {p : ℕ × ℕ // p.2 = p.1+1}, (⊤ : B) ⊓
      (z =ᴮ bSet.pair (bSet.of_nat p.val.1) (bSet.of_nat p.val.2))) =
      ⨆ j : ℕ, (⊤ : B) ⊓ (z =ᴮ bSet.pair (bSet.of_nat j) (bSet.of_nat (j+1)))
    apply le_antisymm
    · apply iSup_le
      rintro ⟨⟨a,b⟩,hb⟩
      change b = a+1 at hb
      subst b
      exact le_iSup (fun j : ℕ => (⊤ : B) ⊓ (z =ᴮ bSet.pair (bSet.of_nat j) (bSet.of_nat (j+1)))) a
    · apply iSup_le
      intro a
      exact le_iSup (fun p : {p : ℕ × ℕ // p.2 = p.1+1} => (⊤ : B) ⊓
        (z =ᴮ bSet.pair (bSet.of_nat p.val.1) (bSet.of_nat p.val.2))) ⟨(a,a+1),rfl⟩
  exact bSet.subset_ext
    (by apply namedEvent_subset_of_mem; intro z; rw [hm,top_inf_eq])
    (by apply namedEvent_subset_of_mem; intro z; rw [hm,top_inf_eq])

private theorem checkOrderedPair (a b : PSet) :
    (bSet.check (PSet.pSet_pair a b) : bSet B) = bSet.pair (bSet.check a) (bSet.check b) := by
  show bSet.check (PSet.insert (PSet.insert a ∅) (PSet.insert (PSet.insert a (PSet.insert b ∅)) ∅)) =
    bSet.insert1 (bSet.insert1 (bSet.check a) ∅)
      (bSet.insert1 (bSet.insert1 (bSet.check a) (bSet.insert1 (bSet.check b) ∅)) ∅)
  rw [bSet.check_insert,bSet.check_insert,bSet.check_insert,bSet.check_insert]
  simp [bSet.check_empty_eq_empty]

theorem atomicGridNames_ratLess_eq (d : ModelRiskCutNames B) :
    (atomicGridNames d).ratLess = bSet.check rationalStrictOrderTable := by
  let map (p : {p : ℚ × ℚ // p.1 < p.2}) : bSet B :=
    bSet.pair (modelRationalNameTag p.val.1) (modelRationalNameTag p.val.2)
  change bSet.check'' map = bSet.check rationalStrictOrderTable
  unfold rationalStrictOrderTable
  rw [bSet.check]
  congr 1
  funext p
  exact (checkOrderedPair (rationalPSetTag p.val.1) (rationalPSetTag p.val.2)).symm

theorem atomicGridNames_realZero_eq (d : ModelRiskCutNames B) :
    (⊤ : B) ≤ (atomicGridNames d).realZero =ᴮ checkedCut 0 := by
  change (⊤ : B) ≤ groundRealCut B 0 =ᴮ checkedCut 0
  simpa only [Rat.cast_zero] using (groundRealCut_checked (B := B) 0)

#print axioms atomicGridNames_succ_eq
#print axioms atomicGridNames_ratLess_eq
#print axioms atomicGridNames_realZero_eq
end A4CH
