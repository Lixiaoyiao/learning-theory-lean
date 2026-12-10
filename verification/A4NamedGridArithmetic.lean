import A4DedekindReadings
import A4GridNaturalGraphs
import A4GridWeightedAddition

/-! The probability-grid arithmetic is available for arbitrary named inputs. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open MeasureTheory Set Lattice A4RationalCovers A4GridNaturalGraphs
open scoped bSet Flypitch

noncomputable section

namespace A4SectionRisk

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

/-- The grid floor graph takes every actual named Dedekind real, possibly
varying with the forcing, to an internal natural number at a checked mesh. -/
theorem namedGridFloor_exists {I : Type} (m : ℕ) (p : Name I) {Γ : B I}
    (hp : Γ ≤ p ∈ᴮ dedekindCutSpace I) :
    ∃ j : Name I, Γ ≤ (j ∈ᴮ bSet.omega) ⊓ (bSet.pair (bSet.pair (bSet.of_nat m) p) j ∈ᴮ floorGraph I) := by
  obtain ⟨f,hf,he⟩ := exists_dedekindSpaceReading hp
  let S (j : ℕ) := {ω | ⌊(m : ℝ) * f ω⌋₊ = j}
  have hS (j : ℕ) : MeasurableSet (S j) := (measurable_const.mul hf).nat_floor (measurableSet_singleton j)
  have hCover : (⋃ j, S j) = univ := eq_univ_of_forall fun ω => mem_iUnion.mpr ⟨_,rfl⟩
  have hSup : (⊤ : B I) ≤ ⨆ j, (ofSet (S j) (hS j) : B I) := by
    rw [← ofSet_iUnion S hS]
    exact ((ofSet_congr hCover _ MeasurableSet.univ).trans ofSet_univ).ge
  let Φ (j : Name I) := (j ∈ᴮ bSet.omega) ⊓ (bSet.pair (bSet.pair (bSet.of_nat m) p) j ∈ᴮ floorGraph I)
  have h : Γ ≤ ⨆ j, Φ j := by
    refine (le_inf le_rfl (le_top.trans hSup)).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro j
    have hj : (ofSet (S j) (hS j) : B I) =
        (bSet.pair (bSet.pair (bSet.of_nat m) (measurableRationalCutName f hf)) (bSet.of_nat j) ∈ᴮ floorGraph I) :=
      (floorGraph_mem m j f hf).symm
    exact le_iSup_of_le (bSet.of_nat j) (le_inf bSet.of_nat_mem_omega
      (bSet.mem_congr (bSet.pair_congr (bSet.pair_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans he)))
        bSet.bv_refl) bSet.bv_refl (inf_le_right.trans_eq hj)))
  exact bSet.exists_convert h (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_right)

/-- Weighted addition supplies the next exact real value for arbitrary
internal masses and partial sums, with no representation parameter. -/
theorem namedGridWeightedAddition_exists {I : Type} (m j : ℕ) (p u : Name I) {Γ : B I}
    (hp : Γ ≤ p ∈ᴮ dedekindCutSpace I) (hu : Γ ≤ u ∈ᴮ dedekindCutSpace I) :
    ∃ z : Name I, Γ ≤ (z ∈ᴮ dedekindCutSpace I) ⊓
      (bSet.pair (bSet.pair (bSet.of_nat m) (bSet.pair (bSet.of_nat j) (bSet.pair p u))) z ∈ᴮ gridWeightedAdditionGraph I) := by
  obtain ⟨f,hf,hF⟩ := exists_dedekindSpaceReading hp
  obtain ⟨g,hg,hG⟩ := exists_dedekindSpaceReading hu
  let z := measurableRationalCutName (fun ω => g ω + ((j : ℝ) / (m : ℝ)) * f ω)
    (hg.add (measurable_const.mul hf))
  refine ⟨z,le_inf ?_ ?_⟩
  · rw [dedekindCutSpace_mem,measurableRationalCut_isDedekind]
    exact le_top
  · have hKey := bSet.pair_congr (bSet.bv_refl (x := (bSet.of_nat m : Name I)))
      (bSet.pair_congr (bSet.bv_refl (x := (bSet.of_nat j : Name I))) (bSet.pair_congr hF hG))
    exact bSet.mem_congr (bSet.pair_congr (bSet.bv_symm hKey) bSet.bv_refl) bSet.bv_refl
      (le_top.trans (gridWeightedAdditionGraph_mem m j f g hf hg))

#print axioms namedGridFloor_exists
#print axioms namedGridWeightedAddition_exists

end A4SectionRisk
