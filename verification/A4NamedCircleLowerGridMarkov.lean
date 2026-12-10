import A4NamedCircleLowerGridCells
import A4NamedCircleLowerGridTrace
import A4CircleLowerGridRisk

/-! A pointwise probability cap from the actual named grid risk formula. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.FinitePrior
open LeanPapers.DirectSums.Risk.MeasurableEventGerm
open A4Probability A4RationalCovers A4SectionRisk
open MeasureTheory Set Filter Lattice
open scoped bSet Flypitch

noncomputable section

namespace A4MarkedCircle

private abbrev Sample (I : Type) := I → ℕ → Bool
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

/-- A named admissible rule whose target never witnesses the strict grid
lower cut has completed binary-draw low-success mass at most eight times
its risk threshold. The finite sums in this deduction come from the actual
cell names and the actual checked grid formula. -/
theorem markedCircleAdmissible_namedGrid_lowSuccess_mass {I : Type}
    (A : Set (Sample I)) (hA : MeasurableSet A) (T : Name I) (n : ℕ) (rule t : Name I) (q : ℚ)
    (hRule : (ofSet A hA : B I) ≤ (markedCircleRiskNames T n).admissible rule)
    (ht : (ofSet A hA : B I) ≤ t ∈ᴮ (markedCircleRiskNames T n).targets)
    (hGrid : ∀ m : ℕ, 0 < m → (ofSet A hA : B I) ≤
      ((markedCircleRiskNames T n).below rule t (bSet.of_nat m) (rationalNameTag q))ᶜ) :
    let d := markedCircleRiskNames T n
    let Γ : B I := ofSet A hA
    ∃ s : (Sample I × (ℕ → Bool)) → ℝ, ∃ hs : Measurable s, ∃ c : Name I,
      (∀ z, 0 ≤ s z ∧ s z ≤ 1) ∧ (Γ ≤ randomNullCodeValid c) ∧
      (∀ (F : BinaryReading I) (p : Name I),
        let z := binaryReadingName F
        let xs := namedMarkedCircleIIDReading n F
        Γ ⊓ (randomNullCodeCovers c z)ᶜ ⊓
          sectionProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t xs d.testing d.testMeasure p ≤
          p =ᴮ measurableRationalCutName (fun ω => s (ω,F.val ω))
            (hs.comp (measurable_id.prodMk F.property))) ∧
      ∀ᵐ ω ∂randomRealProductMeasure I, ω ∈ A →
        fairBinaryRealMeasure.real {u | s (ω,u) < 7/8} / 8 ≤ (q : ℝ) := by
  let Γ : B I := ofSet A hA
  obtain ⟨s,hs,c,hUnit,hValid,hScore,hCells⟩ := markedCircleAdmissible_grid_cells T n rule t hRule ht
  refine ⟨s,hs,c,hUnit,hValid,hScore,?_⟩
  have hEach (m : ℕ) : ∀ᵐ ω ∂randomRealProductMeasure I, ω ∈ A → 0 < m →
      1-(q:ℝ) ≤ probabilityGridSum fairBinaryRealMeasure (fun u => s (ω,u)) m + 1/(m:ℝ) := by
    by_cases hm : 0 < m
    · let E (j : ℕ) : SectionData I := ⟨{x | ⌊(m:ℝ)*s x⌋₊ = j},
          ((measurable_const.mul hs).nat_floor) (measurableSet_singleton j)⟩
      let mass (j : ℕ) (ω : Sample I) := fairBinaryRealMeasure.real (Prod.mk ω ⁻¹' (E j).val)
      have hMass (j : ℕ) : Measurable (mass j) :=
        (measurable_measure_prodMk_left (E j).property).ennreal_toReal
      let g (ω : Sample I) := probabilityGridSum fairBinaryRealMeasure (fun u => s (ω,u)) m
      have hg : Measurable g := Finset.measurable_sum _ (fun j _ => measurable_const.mul (hMass j))
      let W : Set (Sample I) := {ω | g ω + 1/(m:ℝ) < 1-(q:ℝ)}
      have hW : MeasurableSet W := measurableSet_lt (hg.add measurable_const) measurable_const
      have hTrace : Γ ⊓ ofSet W hW ≤ (markedCircleRiskNames T n).below rule t (bSet.of_nat m) (rationalNameTag q) :=
        markedCircleGridBelow_of_cellMasses T n rule t m mass hMass q (fun j _ => hCells m j)
      have hBot : Γ ⊓ ofSet W hW ≤ ⊥ :=
        (le_inf hTrace (inf_le_left.trans (hGrid m hm))).trans inf_compl_eq_bot.le
      change (ofSet A hA : B I) ⊓ ofSet W hW ≤ ⊥ at hBot
      rw [← ofSet_inter] at hBot
      have hNull := (ofSet_eq_bot_iff (hA.inter hW)).mp (le_bot_iff.mp hBot)
      have hAE : ∀ᵐ ω ∂randomRealProductMeasure I, ω ∈ A → ω ∉ W := by
        apply ae_iff.mpr
        convert hNull using 2
        ext ω
        simp
      exact hAE.mono (fun _ h ha _ => le_of_not_gt (h ha))
    · exact Eventually.of_forall (fun _ _ h => (hm h).elim)
  filter_upwards [ae_all_iff.mpr hEach] with ω hω ha
  exact probabilityGrid_lowSuccess_mass_le fairBinaryRealMeasure (fun u => s (ω,u))
    (hs.comp (measurable_const.prodMk measurable_id)).aemeasurable
    (fun u => hUnit (ω,u)) (q : ℝ) (fun m hm => hω m ha hm)

#print axioms markedCircleAdmissible_namedGrid_lowSuccess_mass

end A4MarkedCircle
