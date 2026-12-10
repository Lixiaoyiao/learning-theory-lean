import LeanPapers.DirectSums.Risk.PointwiseMenuSelectors

/-! Measurability assumptions on finite queried traces and comparator values. -/

open MeasureTheory Set
open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

/-- A finite query table records which loss patterns the class realizes on
every finite list of labeled inputs. The requirement is on the actual input
and label data, and does not require any enumeration of the class. -/
def HasMeasurableFiniteMenuTrace {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (H : Set (X → Y)) : Prop :=
  ∀ m : ℕ, Measurable (fun z : Fin m → X×Y => menuIncidenceTable H z)

/-- The best comparator's weighted hit score on the specified labeled queries. -/
def finiteMenuValue {X Y : Type*} (H : Set (X → Y)) {m : ℕ}
    (z : Fin m → X×Y) (w : Fin m → ℝ) : ℝ :=
  sSup (finiteMenuScore z w '' H)

/-- Finite comparator values are measurable in the joint array of queries
and their real weights. -/
def HasMeasurableFiniteMenuValue {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (H : Set (X → Y)) : Prop :=
  ∀ m : ℕ, Measurable (fun zw : (Fin m → X×Y) × (Fin m → ℝ) => finiteMenuValue H zw.1 zw.2)

theorem HasCountableLossCore.hasMeasurableFiniteMenuTrace {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y] {H : Set (X → Y)}
    (hCore : HasCountableLossCore H) (hMeas : ∀ f ∈ H, Measurable f) :
    HasMeasurableFiniteMenuTrace H := by
  intro m
  exact measurable_menuIncidenceTable hMeas hCore (fun z : Fin m → X×Y => z) measurable_pi_apply

/-- The scores of all accepted Boolean patterns form a finite set. A common
lower bound replaces each rejected pattern, keeping the maximum unchanged
even for signed query weights. -/
theorem HasMeasurableFiniteMenuTrace.hasMeasurableFiniteMenuValue {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {H : Set (X → Y)}
    (hTrace : HasMeasurableFiniteMenuTrace H) (hH : H.Nonempty) : HasMeasurableFiniteMenuValue H := by
  intro m
  let Z := Fin m → X×Y
  let W := Fin m → ℝ
  let B := Fin m → Bool
  let val (w : W) (b : B) : ℝ := ∑ i, if b i then 0 else w i
  let floor (w : W) : ℝ := -(∑ i, |w i|)
  let marked (zw : Z × W) (b : B) : ℝ :=
    if menuIncidenceTable H zw.1 b then val zw.2 b else floor zw.2
  have hFloor (w : W) (b : B) : floor w ≤ val w b := by
    unfold floor val
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum (fun i _ => by
      split
      · exact neg_nonpos.mpr (abs_nonneg _)
      · exact neg_abs_le _)
  have hMarkM (b : B) : Measurable (fun zw : Z×W => marked zw b) := by
    have ht : Measurable (fun zw : Z×W => menuIncidenceTable H zw.1 b) :=
      (measurable_pi_apply b).comp ((hTrace m).comp measurable_fst)
    refine Measurable.ite ((MeasurableSet.singleton true).preimage ht) ?_ ?_
    · apply Finset.measurable_sum
      intro i _
      by_cases hi : b i = true
      · simpa only [hi,if_true] using (measurable_const : Measurable fun _ : Z×W => (0 : ℝ))
      · simpa only [if_neg hi] using ((measurable_pi_apply i).comp measurable_snd :
          Measurable (fun zw : Z×W => zw.2 i))
    · have hw (i : Fin m) : Measurable (fun zw : Z×W => zw.2 i) :=
        (measurable_pi_apply i).comp measurable_snd
      exact (Finset.measurable_sum Finset.univ (fun i _ => continuous_abs.measurable.comp (hw i))).neg
  have hEq : (fun zw : Z×W => finiteMenuValue H zw.1 zw.2) = fun zw => ⨆ b, marked zw b := by
    funext zw
    have hBdd : BddAbove (finiteMenuScore zw.1 zw.2 '' H) :=
      ((Set.finite_range (val zw.2)).subset (by
        rintro _ ⟨f,_,rfl⟩
        exact ⟨fun i => booleanLoss f (zw.1 i),rfl⟩)).bddAbove
    unfold finiteMenuValue
    refine le_antisymm (csSup_le (hH.image _) ?_) (ciSup_le ?_)
    · rintro _ ⟨f,hf,rfl⟩
      let b (i : Fin m) := booleanLoss f (zw.1 i)
      have ht : menuIncidenceTable H zw.1 b = true := decide_eq_true ⟨f,hf,fun _ => rfl⟩
      have he : marked zw b = finiteMenuScore zw.1 zw.2 f := if_pos ht
      rw [← he]
      exact le_ciSup (Set.finite_range (marked zw)).bddAbove b
    · intro b
      by_cases ht : menuIncidenceTable H zw.1 b = true
      · obtain ⟨f,hf,he⟩ := of_decide_eq_true ht
        have he' : marked zw b = finiteMenuScore zw.1 zw.2 f := by
          unfold marked finiteMenuScore val
          rw [if_pos ht]
          simp_rw [he]
        rw [he']
        exact le_csSup hBdd ⟨f,hf,rfl⟩
      · obtain ⟨f,hf⟩ := hH
        have he : marked zw b = floor zw.2 := if_neg ht
        rw [he]
        exact (hFloor zw.2 (fun i => booleanLoss f (zw.1 i))).trans (le_csSup hBdd ⟨f,hf,rfl⟩)
  rw [hEq]
  exact Measurable.iSup hMarkM

end LeanPapers.DirectSums.Risk
