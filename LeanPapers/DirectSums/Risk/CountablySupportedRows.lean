import LeanPapers.DirectSums.Risk.DominatedMeasureCompactness
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Compact row-and-label submeasures for the atomic-label argument of A.2. -/

open Set Filter MeasureTheory
open scoped ENNReal BigOperators Topology Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk.CountablySupported

variable {I X A Y : Type*} [MeasurableSpace X]

/-- The measures in each training-observation row have total mass at most
the input-path measure, even after restriction to a measurable event. -/
def RowBounds (μ : Measure X) (ν : A × Y → Measure X) : Prop :=
  ∀ (a : A) (F : Finset Y) (s : MeasurableEvent X), ∑ b ∈ F, ν (a,b) s.val ≤ μ s.val

theorem RowBounds.dominated {μ : Measure X} {ν : A × Y → Measure X}
    (h : RowBounds μ ν) (p : A × Y) : ν p ≤ μ := by
  apply Measure.le_iff.mpr
  intro s hs
  simpa using h p.1 {p.2} ⟨s,hs⟩

theorem rowBounds_withDensity {μ : Measure X} (w : A × Y → X → ℝ≥0∞)
    (hMeas : ∀ p, AEMeasurable (w p) μ) (hCap : ∀ a (F : Finset Y) x, ∑ b ∈ F, w (a,b) x ≤ 1) :
    RowBounds μ (fun p => μ.withDensity (w p)) := by
  intro a F s
  simp only [withDensity_apply _ s.property]
  rw [← lintegral_finset_sum' F (fun b _ => (hMeas (a,b)).mono_measure Measure.restrict_le_self)]
  calc
    _ ≤ ∫⁻ _ in s.val, (1 : ℝ≥0∞) ∂μ := lintegral_mono (hCap a F)
    _ = μ s.val := by simp

/-- Allowing all uninspected cells their full mass bounds the total target
score from above. For each finite collection this gives a closed inequality. -/
def ScoreConstraints (μ : Measure X) (cell : I → A × Y → MeasurableEvent X)
    (level : I → ℝ≥0∞) (ν : A × Y → Measure X) (i : I) : Prop :=
  ∀ F : Finset (A × Y),
    level i ≤ (∑ p ∈ F, ν p (cell i p).val) + μ (⋃ p ∈ F, (cell i p).val)ᶜ

/-- Finite feasibility of the closed score constraints yields a single
compatible submeasure family for every target. -/
theorem exists_rowMeasures_of_finite (μ : Measure X) [IsFiniteMeasure μ]
    (cell : I → A × Y → MeasurableEvent X) (level : I → ℝ≥0∞)
    (hf : ∀ G : Finset I, ∃ ν : A × Y → Measure X,
      RowBounds μ ν ∧ ∀ i ∈ G, ScoreConstraints μ cell level ν i) :
    ∃ ν : A × Y → Measure X, RowBounds μ ν ∧ ∀ i, ScoreConstraints μ cell level ν i := by
  let W := A × Y → MeasurableEvent X → ℝ≥0∞
  let D : Set W := {w | ∀ p, ∃ ν : Measure X, ν ≤ μ ∧ ∀ s, w p s = ν s.val}
  let B : Set W := {w | ∀ (a : A) (F : Finset Y) (s : MeasurableEvent X),
    ∑ b ∈ F, w (a,b) s ≤ μ s.val}
  let P (i : I) : Set W := {w | ∀ F : Finset (A × Y),
    level i ≤ (∑ p ∈ F, w p (cell i p)) + μ (⋃ p ∈ F, (cell i p).val)ᶜ}
  have hEval (p : A × Y) (s : MeasurableEvent X) : Continuous (fun w : W => w p s) :=
    (continuous_apply s).comp (continuous_apply p)
  have hD : IsCompact D := isCompact_pi_infinite (fun _ => isCompact_dominated_measure_evaluations μ)
  have hB : IsClosed B := by
    simp only [B,Set.setOf_forall]
    exact isClosed_iInter (fun a => isClosed_iInter (fun F => isClosed_iInter (fun s =>
      isClosed_le (continuous_finset_sum F (fun b _ => hEval (a,b) s)) continuous_const)))
  have hP (i : I) : IsClosed (P i) := by
    simp only [P,Set.setOf_forall]
    exact isClosed_iInter (fun F => isClosed_le continuous_const
      ((continuous_finset_sum F (fun p _ => hEval p (cell i p))).add continuous_const))
  obtain ⟨w,hw,hPay⟩ := (hD.inter_right hB).inter_iInter_nonempty P hP (fun G => by
    obtain ⟨ν,hν,hG⟩ := hf G
    exact ⟨fun p s => ν p s.val,⟨fun p => ⟨ν p,hν.dominated p,fun _ => rfl⟩,hν⟩,
      by simpa only [Set.mem_iInter] using hG⟩)
  have hD' (p : A × Y) : ∃ ν : Measure X, ν ≤ μ ∧ ∀ s, w p s = ν s.val := hw.1 p
  choose ν _ he using hD'
  refine ⟨ν,?_ ,fun i => ?_⟩
  · intro a F s
    have hrow : (∑ b ∈ F, w (a,b) s) ≤ μ s.val := hw.2 a F s
    simpa only [he] using hrow
  · have hi := Set.mem_iInter.mp hPay i
    simpa only [P,Set.mem_setOf_eq,he] using hi

end LeanPapers.DirectSums.Risk.CountablySupported
