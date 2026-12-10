import LeanPapers.DirectSums.OmegaOneBorelReflection

/-! Borel inseparability of the two named-copy tag classes in Theorem A.5. -/

open Set Filter Topology MeasureTheory
open scoped Ordinal Classical

noncomputable section
namespace LeanPapers.DirectSums.OmegaOne.NamedTags

open Enumeration

private theorem forces_nil_iff_residual {a : Ordinal.{0}} {B : Set (Space a)} :
    Forces B [] ↔ B ∈ residual (Space a) := by
  have he : ((Set.univ : Set (Space a)) \ B)ᶜ = B := by
    ext e
    change (¬ (e ∈ (Set.univ : Set (Space a)) ∧ e ∉ B)) ↔ e ∈ B
    simp
  rw [Forces,cylinder_nil,IsMeagre,he]

private theorem club_infinite_tail {C : Set Ordinal.{0}} (hC : IsClub C) :
    IsClub (C ∩ Set.Ici (ω : Ordinal.{0})) := by
  refine ⟨fun a ha => hC.1 ha.1,?_,?_⟩
  · intro a ha
    obtain ⟨b,hb,hgt⟩ := hC.2.1 _ (max_lt ha omega0_lt_Ω)
    exact ⟨b,⟨hb,(le_max_right _ _).trans hgt.le⟩,(le_max_left _ _).trans_lt hgt⟩
  · intro a ha
    exact ⟨hC.2.2 a (fun i => (ha i).1),
      Set.mem_Ici.mpr ((Set.mem_Ici.mp (ha 0).2).trans (Ordinal.le_iSup a 0))⟩

/-- A Borel set cannot decide the stationary bit on all copies of each
countably infinite initial ordinal segment. The proof reflects the
comeager truth of its preimages, with no additional definability premise. -/
theorem no_borel_separator_of_stationary {S : Set Ordinal.{0}}
    (hS : Stationary S) (hSc : Stationary (Set.Iio Ω \ S)) (names : Node ↪ (ℕ → Bool)) :
    ¬ ∃ B : Set Tag, MeasurableSet B ∧
      ∀ a t, ValidAt S names t a → (t ∈ B ↔ a ∈ S) := by
  rintro ⟨B,hB,hDecide⟩
  obtain ⟨C,hC,hReflect⟩ := borel_tag_reflects_on_club S names hB
  obtain ⟨a,ha,hCa⟩ := hS (C ∩ Set.Ici (ω : Ordinal.{0})) (club_infinite_tail hC)
  obtain ⟨b,hb,hCb⟩ := hSc (C ∩ Set.Ici (ω : Ordinal.{0})) (club_infinite_tail hC)
  have ha' : a < Ω := hC.1 hCa.1
  have hBaireTrue : tagOf S names a ⁻¹' B ∈ residual (Space a) :=
    Filter.mem_of_superset (surjective_mem_residual hCa.2 ha') (fun e he => by
      let equiv : ℕ ≃ Below a := Equiv.ofBijective e.val ⟨e.property,he⟩
      exact (hDecide a (tagOf S names a e) ⟨hCa.2,ha',equiv,rfl⟩).mpr ha)
  have hAForce : Forces (tagOf S names a ⁻¹' B) [] := forces_nil_iff_residual.mpr hBaireTrue
  have hTop := (hReflect a hCa.1 hCa.2 [] (good_nil a)).mpr hAForce
  have hBForce := (hReflect b hCb.1 hCb.2 [] (good_nil b)).mp hTop
  have hBaireTrue' : tagOf S names b ⁻¹' B ∈ residual (Space b) := forces_nil_iff_residual.mp hBForce
  have hBaireFalse : (tagOf S names b ⁻¹' B)ᶜ ∈ residual (Space b) :=
    Filter.mem_of_superset (surjective_mem_residual hCb.2 hb.1) (fun e he hIn => by
      let equiv : ℕ ≃ Below b := Equiv.ofBijective e.val ⟨e.property,he⟩
      exact hb.2 ((hDecide b (tagOf S names b e) ⟨hCb.2,hb.1,equiv,rfl⟩).mp hIn))
  have hBoth := Filter.inter_mem hBaireTrue' hBaireFalse
  have hEmpty : (∅ : Set (Space b)) ∈ residual (Space b) := by simpa using hBoth
  obtain ⟨e,he⟩ := cylinder_nonempty hCb.2 (good_nil b)
  have hDense := dense_of_mem_residual hEmpty
  exact (show e ∉ closure (∅ : Set (Space b)) by simp) (hDense e)

/-- There are fixed named-copy tag classes for which no jointly Borel
Boolean decision can recover the prescribed labels on every valid tag. -/
theorem exists_borel_inseparable_named_tags :
    ∃ (S : Set Ordinal.{0}) (names : Node ↪ (ℕ → Bool)),
      ¬ ∃ D : Tag → Bool, Measurable D ∧
        ∀ a t, ValidAt S names t a → (D t = true ↔ a ∈ S) := by
  obtain ⟨S,_,hS,hSc⟩ := exists_stationary_costationary
  obtain ⟨names⟩ := names_exist
  refine ⟨S,names,fun h => ?_⟩
  obtain ⟨D,hD,he⟩ := h
  apply no_borel_separator_of_stationary hS hSc names
  exact ⟨D ⁻¹' {true},hD (MeasurableSet.singleton true),he⟩

end LeanPapers.DirectSums.OmegaOne.NamedTags
