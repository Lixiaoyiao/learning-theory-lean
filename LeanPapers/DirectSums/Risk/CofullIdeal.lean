import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.NullMeasurable

/-! Complete zero-one probability measures obtained from proper sigma ideals. -/

namespace LeanPapers.DirectSums.Risk

open Set MeasureTheory
open scoped ENNReal

/-- A proper sigma ideal of subsets. -/
structure CofullIdeal (α : Type*) where
  null : Set α → Prop
  empty_mem : null ∅
  mono : ∀ ⦃s t : Set α⦄, s ⊆ t → null t → null s
  iUnion_mem : ∀ f : ℕ → Set α, (∀ n, null (f n)) → null (⋃ n, f n)
  univ_not_mem : ¬null univ

namespace CofullIdeal

variable {α : Type*} (I : CofullIdeal α)

theorem union_mem {s t : Set α} (hs : I.null s) (ht : I.null t) : I.null (s ∪ t) := by
  let f : ℕ → Set α := fun n => if n = 0 then s else t
  have hmem (n) : I.null (f n) := by unfold f; split <;> assumption
  apply I.mono _ (I.iUnion_mem f hmem)
  intro x hx
  rcases hx with hx | hx
  · exact mem_iUnion.mpr ⟨0,by simpa [f] using hx⟩
  · exact mem_iUnion.mpr ⟨1,by simpa [f] using hx⟩

theorem compl_not_mem {s : Set α} (hs : I.null s) : ¬I.null sᶜ := by
  intro ht
  exact I.univ_not_mem (by simpa using I.union_mem hs ht)

/-- The measurable sets are the ideal and the complements of its members. -/
@[reducible] def space : MeasurableSpace α where
  MeasurableSet' s := I.null s ∨ I.null sᶜ
  measurableSet_empty := Or.inl I.empty_mem
  measurableSet_compl _ h := by simpa using h.symm
  measurableSet_iUnion f h := by
    by_cases hf : ∀ n, I.null (f n)
    · exact Or.inl (I.iUnion_mem f hf)
    · push Not at hf
      obtain ⟨i,hi⟩ := hf
      exact Or.inr (I.mono (compl_subset_compl.mpr (subset_iUnion f i)) ((h i).resolve_left hi))

theorem measurable_space_iff (s : Set α) :
    @MeasurableSet α I.space s ↔ I.null s ∨ I.null sᶜ := Iff.rfl

private noncomputable def mass (s : Set α) : ℝ≥0∞ := by
  classical
  exact if I.null s then 0 else 1

private theorem mass_empty : I.mass ∅ = 0 := by
  classical
  simp [mass,I.empty_mem]

private theorem mass_iUnion {f : ℕ → Set α}
    (hm : ∀ i, @MeasurableSet α I.space (f i))
    (hd : Pairwise (fun i j => Disjoint (f i) (f j))) :
    I.mass (⋃ i, f i) = ∑' i, I.mass (f i) := by
  classical
  by_cases h : ∃ j, ¬I.null (f j)
  · obtain ⟨j,hj⟩ := h
    have hU : ¬I.null (⋃ i, f i) := fun hU => hj (I.mono (subset_iUnion f j) hU)
    have hc : I.null (f j)ᶜ := ((I.measurable_space_iff _).mp (hm j)).resolve_left hj
    rw [show I.mass (⋃ i, f i) = 1 from if_neg hU]
    have he (i : ℕ) : I.mass (f i) = if i = j then 1 else 0 := by
      by_cases hi : i = j
      · subst i
        simp [mass,hj]
      · have hx : I.null (f i) := I.mono (fun _ hx hy => disjoint_left.mp (hd hi) hx hy) hc
        simp [mass,hx,hi]
    simp only [he,tsum_ite_eq]
  · push Not at h
    have hU : I.null (⋃ i, f i) := I.iUnion_mem f h
    simp [mass,hU,h]

/-- The complete zero-one probability measure determined by the ideal. -/
noncomputable def measure : @Measure α I.space :=
  @Measure.ofMeasurable α I.space (fun s _ => I.mass s) I.mass_empty
    (fun f hm hd => I.mass_iUnion (f := f) hm hd)

private theorem measure_apply_measurable {s : Set α} (hs : @MeasurableSet α I.space s) :
    I.measure s = I.mass s := by
  letI := I.space
  exact Measure.ofMeasurable_apply s hs

theorem measure_eq_zero_iff (s : Set α) : I.measure s = 0 ↔ I.null s := by
  classical
  letI := I.space
  constructor
  · intro hs
    obtain ⟨t,hst,ht,hm⟩ := exists_measurable_superset_of_null hs
    have he := (I.measure_apply_measurable ht).symm.trans hm
    have ht0 : I.null t := by
      by_contra ht0
      simp [mass,ht0] at he
    exact I.mono hst ht0
  · intro hs
    rw [I.measure_apply_measurable ((I.measurable_space_iff s).mpr (Or.inl hs))]
    exact if_pos hs

theorem measure_eq_one_of_compl_null {s : Set α} (hs : I.null sᶜ) : I.measure s = 1 := by
  classical
  rw [I.measure_apply_measurable ((I.measurable_space_iff s).mpr (Or.inr hs))]
  exact if_neg (fun h => I.compl_not_mem h hs)

instance measure_isProbability : @IsProbabilityMeasure α I.space I.measure where
  measure_univ := I.measure_eq_one_of_compl_null (by simpa using I.empty_mem)

instance measure_isComplete : @Measure.IsComplete α I.space I.measure where
  out' s h := (I.measurable_space_iff s).mpr (Or.inl ((I.measure_eq_zero_iff s).mp h))

theorem measure_eq_zero_or_one (s : Set α) : I.measure s = 0 ∨ I.measure s = 1 := by
  letI := I.space
  let t := toMeasurable I.measure s
  have ht : MeasurableSet t := measurableSet_toMeasurable _ _
  rw [← measure_toMeasurable s]
  rcases (I.measurable_space_iff t).mp ht with hn | hc
  · exact Or.inl ((I.measure_eq_zero_iff t).mpr hn)
  · exact Or.inr (I.measure_eq_one_of_compl_null hc)

end CofullIdeal

end LeanPapers.DirectSums.Risk
