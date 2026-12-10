import LeanPapers.DirectSums.Risk.BorelAsymptoticSeparation

/-! The Lebesgue null cardinal characteristics are unchanged when
passing between the real line and the unit interval. -/

open Set MeasureTheory
open scoped Cardinal ENNReal Classical
noncomputable section

namespace LeanPapers.DirectSums.Risk.StandardCircle

private abbrev UnitInterval := Ioc (0:ℝ) (0+1)

private def translatedUnit (k : ℤ) (x : UnitInterval) : ℝ := (x:ℝ)+k

private theorem translatedUnit_injective (k : ℤ) : Function.Injective (translatedUnit k) := by
  intro x y h
  exact Subtype.ext (add_right_cancel h)

private theorem translatedUnit_image_volume (k : ℤ) (s : Set UnitInterval) :
    (volume : Measure ℝ) (translatedUnit k '' s) = lebesgueUnit s := by
  let e := MeasurableEquiv.addRight (k:ℝ)
  have he : MeasurePreserving e volume volume := measurePreserving_add_right volume (k:ℝ)
  calc
    _ = volume (e '' (Subtype.val '' s)) := by rw [←image_comp]; rfl
    _ = volume (Subtype.val '' s) := by
      have hm : (Measure.map e volume) (e '' (Subtype.val '' s)) = volume (Subtype.val '' s) := by
        rw [e.measurableEmbedding.map_apply,e.injective.preimage_image]
      rwa [he.map_eq] at hm
    _ = _ := (comap_subtype_coe_apply measurableSet_Ioc volume s).symm

private theorem lebesgueUnit_univ : lebesgueUnit univ = 1 := by
  rw [comap_subtype_coe_apply measurableSet_Ioc,Set.image_univ,Subtype.range_coe,Real.volume_Ioc]
  norm_num

private theorem translatedUnit_surj (y : ℝ) : ∃ k : ℤ, ∃ x : UnitInterval, translatedUnit k x = y := by
  have hu : (⋃ k : ℤ, Ioc (k:ℝ) ((k:ℝ)+1)) = univ := iUnion_Ioc_intCast ℝ
  have hm : y ∈ (⋃ k : ℤ, Ioc (k:ℝ) ((k:ℝ)+1)) := hu.symm ▸ mem_univ y
  obtain ⟨k,hk⟩ := mem_iUnion.mp hm
  let x : UnitInterval := ⟨y-k,by exact ⟨by linarith only [hk.1], by linarith only [hk.2]⟩⟩
  exact ⟨k,x,by unfold translatedUnit x; simp⟩

private theorem realVolume_zero_iff (s : Set ℝ) :
    volume s = 0 ↔ ∀ k : ℤ, lebesgueUnit (translatedUnit k ⁻¹' s) = 0 := by
  constructor
  · intro hs k
    rw [←translatedUnit_image_volume]
    exact measure_mono_null (image_preimage_subset _ _) hs
  · intro hs
    have hCov : s ⊆ ⋃ k : ℤ, translatedUnit k '' (translatedUnit k ⁻¹' s) := by
      intro y hy
      obtain ⟨k,x,hx⟩ := translatedUnit_surj y
      exact mem_iUnion.mpr ⟨k,x,by simpa only [mem_preimage,hx] using hy,hx⟩
    apply measure_mono_null hCov
    exact measure_iUnion_null (fun k => (translatedUnit_image_volume k _).trans (hs k))

theorem realVolume_nullIdealUniformity : nullIdealUniformity (volume : Measure ℝ) =
    nullIdealUniformity lebesgueUnit := by
  let HR := {c : Cardinal | ∃ S : Set ℝ, Cardinal.mk S = c ∧ volume S ≠ 0}
  let HI := {c : Cardinal | ∃ S : Set UnitInterval, Cardinal.mk S = c ∧ lebesgueUnit S ≠ 0}
  change sInf HR = sInf HI
  apply le_antisymm
  · have hI : HI.Nonempty := ⟨Cardinal.mk (univ : Set UnitInterval), univ, rfl,
      by rw [lebesgueUnit_univ]; exact one_ne_zero⟩
    apply le_csInf hI
    rintro c ⟨s,hc,hn⟩
    apply csInf_le (OrderBot.bddBelow _)
    refine ⟨translatedUnit 0 '' s,(Cardinal.mk_image_eq (translatedUnit_injective 0)).trans hc,?_⟩
    rwa [translatedUnit_image_volume]
  · have hV : volume (univ : Set ℝ) ≠ 0 := by
      intro h
      have hz := (realVolume_zero_iff univ).mp h 0
      simp only [preimage_univ,lebesgueUnit_univ,one_ne_zero] at hz
    have hR : HR.Nonempty := ⟨Cardinal.mk (univ : Set ℝ),univ,rfl,hV⟩
    apply le_csInf hR
    rintro c ⟨s,hc,hn⟩
    obtain ⟨k,hk⟩ : ∃ k : ℤ, lebesgueUnit (translatedUnit k ⁻¹' s) ≠ 0 := by
      by_contra! h
      exact hn ((realVolume_zero_iff s).mpr h)
    let T := translatedUnit k ⁻¹' s
    have hc' : Cardinal.mk T ≤ c := by
      calc
        _ = Cardinal.mk (translatedUnit k '' T) := (Cardinal.mk_image_eq (translatedUnit_injective k)).symm
        _ ≤ Cardinal.mk s := Cardinal.mk_le_mk_of_subset (image_preimage_subset _ _)
        _ = c := hc
    have hb : Cardinal.mk T ∈ HI := ⟨T,rfl,hk⟩
    exact (csInf_le (OrderBot.bddBelow _) hb).trans hc'

private theorem coveringWitness {X : Type} [MeasurableSpace X] (μ : Measure X)
    (h : ∀ x : X, μ {x} = 0) :
    ∃ C : Set (Set X), Cardinal.mk C = nullIdealCovering μ ∧
      (∀ s ∈ C, μ s = 0) ∧ ⋃₀ C = univ := by
  have hn : {c : Cardinal | ∃ C : Set (Set X), Cardinal.mk C = c ∧
      (∀ s ∈ C, μ s = 0) ∧ ⋃₀ C = univ}.Nonempty := by
    let C : Set (Set X) := range (fun x : X => ({x} : Set X))
    refine ⟨Cardinal.mk C,C,rfl,?_,?_⟩
    · rintro _ ⟨x,rfl⟩
      exact h x
    · apply eq_univ_of_forall
      intro x
      exact mem_sUnion.mpr ⟨{x},mem_range_self _,mem_singleton _⟩
  exact csInf_mem hn

private theorem unit_singleton_zero (x : UnitInterval) : lebesgueUnit {x} = 0 := by
  rw [←translatedUnit_image_volume 0,Set.image_singleton,measure_singleton]

private theorem covering_le_witness {X : Type} [MeasurableSpace X] (μ : Measure X)
    (C : Set (Set X)) (hNull : ∀ s ∈ C, μ s = 0) (hCover : ⋃₀ C = univ) :
    nullIdealCovering μ ≤ Cardinal.mk C := by
  unfold nullIdealCovering
  apply csInf_le (OrderBot.bddBelow _)
  exact ⟨C,rfl,hNull,hCover⟩

theorem realVolume_nullIdealCovering : nullIdealCovering (volume : Measure ℝ) =
    nullIdealCovering lebesgueUnit := by
  apply le_antisymm
  · obtain ⟨C,hC,hNull,hCover⟩ := coveringWitness lebesgueUnit unit_singleton_zero
    have hc : ℵ₀ ≤ Cardinal.mk C := by
      by_contra! hlt
      have hct : C.Countable := Cardinal.le_aleph0_iff_set_countable.mp hlt.le
      have hz : lebesgueUnit (⋃₀ C) = 0 := (measure_sUnion_null_iff hct).mpr hNull
      rw [hCover,lebesgueUnit_univ] at hz
      exact one_ne_zero hz
    let D : Set (Set ℝ) := range fun p : ℤ × C => translatedUnit p.1 '' p.2.val
    have hd : Cardinal.mk D ≤ Cardinal.mk C := by
      calc
        _ ≤ Cardinal.mk (ℤ × C) := Cardinal.mk_range_le
        _ = _ := by
          rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_int,Cardinal.aleph0_mul_eq hc]
    have hdNull : ∀ s ∈ D, volume s = 0 := by
      rintro _ ⟨⟨k,s⟩,rfl⟩
      exact (translatedUnit_image_volume k s.val).trans (hNull s.val s.property)
    have hdCover : ⋃₀ D = univ := by
      apply eq_univ_of_forall
      intro y
      obtain ⟨k,x,hx⟩ := translatedUnit_surj y
      have hm : x ∈ ⋃₀ C := hCover.symm ▸ mem_univ x
      obtain ⟨s,hs,hxs⟩ := mem_sUnion.mp hm
      exact mem_sUnion.mpr ⟨translatedUnit k '' s,⟨(k,⟨s,hs⟩),rfl⟩,⟨x,hxs,hx⟩⟩
    exact (covering_le_witness volume D hdNull hdCover).trans (hd.trans_eq hC)
  · obtain ⟨C,hC,hNull,hCover⟩ := coveringWitness (volume : Measure ℝ) measure_singleton
    let f (s : Set ℝ) : Set UnitInterval := translatedUnit 0 ⁻¹' s
    let D := f '' C
    have hdNull : ∀ s ∈ D, lebesgueUnit s = 0 := by
      rintro _ ⟨s,hs,rfl⟩
      exact (realVolume_zero_iff s).mp (hNull s hs) 0
    have hdCover : ⋃₀ D = univ := by
      apply eq_univ_of_forall
      intro x
      have hm : translatedUnit 0 x ∈ ⋃₀ C := hCover.symm ▸ mem_univ _
      obtain ⟨s,hs,hx⟩ := mem_sUnion.mp hm
      exact mem_sUnion.mpr ⟨f s,mem_image_of_mem f hs,hx⟩
    exact (covering_le_witness lebesgueUnit D hdNull hdCover).trans
      (Cardinal.mk_image_le.trans_eq hC)

theorem borelFixedMarginalSeparation_of_realLebesgueGap (a : Weights)
    (hGap : nullIdealUniformity (volume : Measure ℝ) < nullIdealCovering (volume : Measure ℝ)) :
    BorelFixedMarginalSeparation := by
  apply borelFixedMarginalSeparation_of_lebesgueUnitGap a
  rwa [← realVolume_nullIdealUniformity, ← realVolume_nullIdealCovering]

end LeanPapers.DirectSums.Risk.StandardCircle
