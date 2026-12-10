import LeanPapers.DirectSums.Risk.PrefixMajorityRule
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Independence makes a fallback taken from a nonatomic training input
almost surely different from a fixed target's test label. -/

open Set MeasureTheory Filter
open scoped ENNReal Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk.PrefixAllocation

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]

/-- The point atoms of the input marginal. -/
def pointAtoms (D : Measure X) : Set X := {x | 0 < D {x}}

theorem pointAtoms_countable (D : Measure X) [IsFiniteMeasure D] :
    (pointAtoms D).Countable :=
  Measure.countable_meas_pos_of_disjoint_iUnion (fun x : X => measurableSet_singleton x)
    (fun _ _ h => disjoint_singleton.mpr h)

theorem pointAtoms_measurable (D : Measure X) [IsFiniteMeasure D] :
    MeasurableSet (pointAtoms D) := (pointAtoms_countable D).measurableSet

/-- Training tuples taking their coordinates from the marginal's atoms. -/
def atomicTrainingTuples (D : Measure X) (n : ℕ) : Set (Fin n → X) :=
  Set.univ.pi (fun _ => pointAtoms D)

theorem atomicTrainingTuples_countable (D : Measure X) [IsFiniteMeasure D] (n : ℕ) :
    (atomicTrainingTuples D n).Countable := by
  letI : Countable (pointAtoms D) := pointAtoms_countable D
  let f (u : Fin n → ↥(pointAtoms D)) (i : Fin n) := (u i).val
  have he : atomicTrainingTuples D n = Set.range f := by
    ext z
    constructor
    · intro hz
      exact ⟨fun i => ⟨z i,hz i (mem_univ _)⟩,rfl⟩
    · rintro ⟨z,rfl⟩ i _
      exact (z i).property
  rw [he]
  exact countable_range f

/-- A training state with some coordinate outside the atoms. The zeroth
coordinate of the iid path is reserved for testing. -/
def hasNonatomicTraining {n : ℕ} (D : Measure X) : Set (Fin (n+1) → X) :=
  {s | ∃ i : Fin n, s i.succ ∉ pointAtoms D}

theorem hasNonatomicTraining_measurable (D : Measure X) [IsFiniteMeasure D] (n : ℕ) :
    MeasurableSet (hasNonatomicTraining (n := n) D) := by
  have he : hasNonatomicTraining (n := n) D =
      ⋃ i : Fin n, (fun s : Fin (n+1) → X => s i.succ) ⁻¹' (pointAtoms D)ᶜ := by
    ext s
    simp [hasNonatomicTraining]
  rw [he]
  exact MeasurableSet.iUnion (fun i => (measurable_pi_apply i.succ) (pointAtoms_measurable D).compl)

/-- At a state with some nonatomic input, use the image of the earliest
such training coordinate. The fallback reads no test label. -/
def nonatomicTrainingFallback {n : ℕ} (D : Measure X) (e : X → Y) (default : Y)
    (s : Fin (n+1) → X) : Y :=
  let S : Set (Fin n) := {j | s j.succ ∉ pointAtoms D}
  if h : S.Nonempty then e (s (wellFounded_lt.min S h).succ) else default

omit [MeasurableSingletonClass X] in
private theorem measurePreserving_test_train_pair (D : Measure X) [IsProbabilityMeasure D]
    {n : ℕ} (i : Fin n) :
    MeasurePreserving (fun s : Fin (n+1) → X => (s 0,s i.succ))
      (Measure.pi (fun _ => D)) (D.prod D) := by
  have hp := (MeasurePreserving.id D).prod
    (measurePreserving_eval (μ := fun _ : Fin n => D) i)
  exact hp.comp (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => D) 0)

private theorem ae_diffuse_input_differs_from_test [MeasurableSpace Y] [MeasurableEq Y]
    (D : Measure X) [IsProbabilityMeasure D] {e h : X → Y}
    (he : Measurable e) (heInj : Function.Injective e) (hh : Measurable h) :
    ∀ᵐ z ∂D.prod D, z.2 ∉ pointAtoms D → e z.2 ≠ h z.1 := by
  let E : Set (X × X) := {z | z.2 ∉ pointAtoms D ∧ e z.2 = h z.1}
  have hE : MeasurableSet E :=
    ((pointAtoms_measurable D).compl.preimage measurable_snd).inter
      (measurableSet_eq_fun (he.comp measurable_snd) (hh.comp measurable_fst))
  have hNull : (D.prod D) E = 0 := by
    rw [Measure.prod_apply hE]
    have hSec (x : X) : D (Prod.mk x ⁻¹' E) = 0 := by
      by_cases hNE : (Prod.mk x ⁻¹' E).Nonempty
      · obtain ⟨y,hy,heq⟩ := hNE
        apply measure_mono_null (t := ({y} : Set X)) _ (le_antisymm (le_of_not_gt hy) bot_le)
        intro y' hy'
        exact mem_singleton_iff.mpr (heInj (hy'.2.trans heq.symm))
      · rw [Set.not_nonempty_iff_eq_empty.mp hNE,measure_empty]
    simp only [hSec,lintegral_zero]
  apply ae_iff.mpr
  convert hNull using 2
  ext z
  simp [E,Classical.not_imp]

/-- Under iid training and test inputs, the nonatomic-coordinate fallback
has zero probability of agreeing with the fixed target on the branch
where at least one nonatomic training coordinate is available. -/
theorem nonatomicTrainingFallback_wrong_ae [MeasurableSpace Y] [MeasurableEq Y]
    (D : Measure X) [IsProbabilityMeasure D] {e h : X → Y}
    (he : Measurable e) (heInj : Function.Injective e) (hh : Measurable h) (default : Y) (n : ℕ) :
    ∀ᵐ s ∂(Measure.pi (fun _ : Fin (n+1) => D)).restrict (hasNonatomicTraining D),
      nonatomicTrainingFallback D e default s ≠ h (s 0) := by
  rw [ae_restrict_iff' (hasNonatomicTraining_measurable D n)]
  have hEach (j : Fin n) : ∀ᵐ s ∂Measure.pi (fun _ : Fin (n+1) => D),
      s j.succ ∉ pointAtoms D → e (s j.succ) ≠ h (s 0) :=
    (measurePreserving_test_train_pair D j).quasiMeasurePreserving.ae
      (ae_diffuse_input_differs_from_test D he heInj hh)
  filter_upwards [ae_all_iff.mpr hEach] with s hs hNonatomic
  let S : Set (Fin n) := {j | s j.succ ∉ pointAtoms D}
  have hNE : S.Nonempty := hNonatomic
  change (if hS : S.Nonempty then e (s (wellFounded_lt.min S hS).succ) else default) ≠ _
  rw [dif_pos hNE]
  exact hs _ (wellFounded_lt.min_mem S hNE)

/-- A wholly nonatomic input marginal can always use its first training
input as the fallback, whenever the sample size is positive. -/
theorem firstTrainingInput_wrong_ae_of_noAtoms [MeasurableSpace Y] [MeasurableEq Y]
    (D : Measure X) [IsProbabilityMeasure D] [NoAtoms D] {e h : X → Y}
    (he : Measurable e) (heInj : Function.Injective e) (hh : Measurable h)
    {n : ℕ} (i : Fin n) :
    ∀ᵐ s ∂Measure.pi (fun _ : Fin (n+1) => D), e (s i.succ) ≠ h (s 0) := by
  have hp := (measurePreserving_test_train_pair D i).quasiMeasurePreserving.ae
    (ae_diffuse_input_differs_from_test D he heInj hh)
  filter_upwards [hp] with s hs
  exact hs (by simp [pointAtoms])

omit [MeasurableSingletonClass X] in
/-- In the uncountable-label case every standard Borel input space has
a Borel measurable injection into the label space. -/
theorem exists_measurable_injection_into_uncountable
    [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (hY : ¬Countable Y) : ∃ e : X → Y, Measurable e ∧ Function.Injective e := by
  by_cases hX : Countable X
  · letI : Countable X := hX
    letI : Encodable X := Encodable.ofCountable X
    letI : Infinite Y := not_finite_iff_infinite.mp (fun h => by
      letI : Finite Y := h
      exact hY inferInstance)
    let e (x : X) := (Infinite.natEmbedding Y) (Encodable.encode x)
    exact ⟨e,measurable_of_countable e,(Infinite.natEmbedding Y).injective.comp Encodable.encode_injective⟩
  · let e : X ≃ᵐ Y := PolishSpace.measurableEquivOfNotCountable hX hY
    exact ⟨e,e.measurable,e.injective⟩

omit [MeasurableSingletonClass X] in
/-- A training tuple from the atomic branch has positive point mass. -/
theorem atomicTrainingTuple_probability_pos (D : Measure X)
    [IsProbabilityMeasure D] {n : ℕ} {x : Fin n → X} (hx : x ∈ atomicTrainingTuples D n) :
    0 < (Measure.pi (fun _ : Fin n => D)) {x} := by
  have he : ({x} : Set (Fin n → X)) = Set.univ.pi (fun i => {x i}) := by
    ext y
    simp [funext_iff]
  rw [he,Measure.pi_pi]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr
    (fun j _ => (hx j (mem_univ _)).ne'))

end LeanPapers.DirectSums.Risk.PrefixAllocation


