import LeanPapers.DirectSums.Risk.RealLebesgueNullGap

/-! The null-cardinal calculation from countably supported random-real coordinates. -/

namespace LeanPapers.DirectSums.Risk

open Set MeasureTheory
open scoped Cardinal Classical

universe u

/-- A family of points has countable null preimages if every measurable null set
contains points at only countably many of its indices. -/
def HasCountableNullPreimages {I X : Type*} [MeasurableSpace X] (μ : Measure X) (r : I → X) : Prop :=
  ∀ N : Set X, MeasurableSet N → μ N = 0 → (r ⁻¹' N).Countable

theorem HasCountableNullPreimages.of_countable_support {I X : Type*} [MeasurableSpace X]
    {μ : Measure X} {r : I → X}
    (h : ∀ N : Set X, MeasurableSet N → μ N = 0 →
      ∃ S : Set I, S.Countable ∧ ∀ i ∉ S, r i ∉ N) :
    HasCountableNullPreimages μ r := by
  intro N hN hzero
  obtain ⟨S,hS,houtside⟩ := h N hN hzero
  exact hS.mono fun i hi => not_not.mp fun hn => houtside i hn hi

theorem HasCountableNullPreimages.outer_null {I X : Type*} [MeasurableSpace X]
    {μ : Measure X} {r : I → X} (h : HasCountableNullPreimages μ r) {N : Set X} (hN : μ N = 0) :
    (r ⁻¹' N).Countable := by
  have hM := h (toMeasurable μ N) (measurableSet_toMeasurable μ N) ((measure_toMeasurable N).trans hN)
  exact hM.mono (preimage_mono (subset_toMeasurable μ N))

/-- Restricting such a family to any uncountable set of indices yields a set of
positive outer measure. Injectivity of the family is unnecessary. -/
theorem HasCountableNullPreimages.image_outer_pos {I X : Type*} [MeasurableSpace X]
    {μ : Measure X} {r : I → X} (h : HasCountableNullPreimages μ r) {S : Set I} (hS : ¬ S.Countable) :
    μ (r '' S) ≠ 0 :=
  fun hzero => hS ((h.outer_null hzero).mono (fun _ hi => mem_image_of_mem r hi))

theorem nullIdealUniformity_eq_aleph1_of_countableNullPreimages {I X : Type u} [MeasurableSpace X]
    (μ : Measure X) [NoAtoms μ] (r : I → X) (h : HasCountableNullPreimages μ r)
    (hI : (ℵ₁ : Cardinal.{u}) ≤ #I) : nullIdealUniformity μ = ℵ₁ := by
  let J := (ℵ₁ : Cardinal.{u}).out
  have hJ : #J = ℵ₁ := Cardinal.mk_out _
  obtain ⟨e⟩ := (Cardinal.le_def J I).mp (hJ.le.trans hI)
  let S : Set I := range (e : J → I)
  have hS : #S = ℵ₁ :=
    (by simpa only [Cardinal.lift_id] using Cardinal.mk_range_eq_of_injective e.injective :
      #S = #J).trans hJ
  have hSunc : ¬ S.Countable := by
    rw [Cardinal.countable_iff_lt_aleph_one,hS]
    exact lt_irrefl _
  let T := r '' S
  have hT : μ T ≠ 0 := h.image_outer_pos hSunc
  let K : Set Cardinal.{u} := {c | ∃ U : Set X, #U = c ∧ μ U ≠ 0}
  have hK : K.Nonempty := ⟨#T,T,rfl,hT⟩
  change sInf K = ℵ₁
  apply le_antisymm
  · exact (csInf_le (OrderBot.bddBelow K) (show #T ∈ K from ⟨T,rfl,hT⟩)).trans
      ((Cardinal.mk_image_le (f := r) (s := S)).trans_eq hS)
  · refine le_csInf hK ?_
    rintro c ⟨U,rfl,hpos⟩
    exact le_of_not_gt fun hc =>
      hpos (((Cardinal.countable_iff_lt_aleph_one U).mpr hc).measure_zero μ)

/-- Fewer than the full number of coordinates do not suffice to cover the space by
null sets. The cardinal calculation uses ordinary cardinal arithmetic. -/
theorem mk_le_nullIdealCovering_of_countableNullPreimages {I X : Type u} [MeasurableSpace X]
    (μ : Measure X) [NoAtoms μ] (r : I → X) (h : HasCountableNullPreimages μ r)
    (hI : (ℵ₀ : Cardinal.{u}) < #I) : #I ≤ nullIdealCovering μ := by
  let K : Set Cardinal.{u} := {c | ∃ C : Set (Set X), #C = c ∧
    (∀ N ∈ C, μ N = 0) ∧ ⋃₀ C = univ}
  have hK : K.Nonempty := by
    let C : Set (Set X) := range (fun x : X => ({x} : Set X))
    refine ⟨#C,C,rfl,?_,?_⟩
    · rintro _ ⟨x,rfl⟩
      exact measure_singleton x
    · apply eq_univ_of_forall
      intro x
      exact mem_sUnion.mpr ⟨{x},mem_range_self x,mem_singleton x⟩
  change #I ≤ sInf K
  refine le_csInf hK ?_
  rintro c ⟨C,rfl,hC,hCover⟩
  by_contra! hlt
  let S (N : C) : Set I := r ⁻¹' N.val
  have hAll : (⋃ N, S N) = univ := by
    apply eq_univ_of_forall
    intro i
    have hi : r i ∈ ⋃₀ C := hCover.symm ▸ mem_univ _
    obtain ⟨N,hNC,hiN⟩ := mem_sUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨N,hNC⟩,hiN⟩
  have hSmall (N : C) : #(S N) ≤ ℵ₀ :=
    Cardinal.le_aleph0_iff_set_countable.mpr (h.outer_null (hC N N.property))
  have hle : #(⋃ N, S N) ≤ max #C ℵ₀ := calc
    _ ≤ Cardinal.sum (fun N : C => #(S N)) := Cardinal.mk_iUnion_le_sum_mk
    _ ≤ Cardinal.sum (fun _ : C => ℵ₀) := Cardinal.sum_le_sum _ _ hSmall
    _ = #C * ℵ₀ := by simpa only [Cardinal.lift_id] using (Cardinal.sum_const C (ℵ₀ : Cardinal.{u}))
    _ ≤ max #C ℵ₀ * ℵ₀ := mul_le_mul_left (le_max_left _ _) _
    _ = _ := Cardinal.mul_aleph0_eq (le_max_right _ _)
  rw [hAll,Cardinal.mk_univ] at hle
  exact (not_le_of_gt (max_lt hlt hI)) hle

/-- The countable-support conclusion of the random-real model yields the
standard Borel direct-sum separation in the native learning model. -/
theorem borelFixedMarginalSeparation_of_countable_null_preimages {I : Type}
    (a : StandardCircle.Weights) (r : I → ℝ)
    (hI : (ℵ₁ : Cardinal.{0}) < #I) (hr : HasCountableNullPreimages (volume : Measure ℝ) r) :
    BorelFixedMarginalSeparation := by
  apply StandardCircle.borelFixedMarginalSeparation_of_realLebesgueGap a
  rw [nullIdealUniformity_eq_aleph1_of_countableNullPreimages volume r hr hI.le]
  exact hI.trans_le (mk_le_nullIdealCovering_of_countableNullPreimages volume r hr
    (Cardinal.aleph0_lt_aleph_one.trans hI))

end LeanPapers.DirectSums.Risk
