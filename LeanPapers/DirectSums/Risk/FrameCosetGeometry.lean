import LeanPapers.DirectSums.CosetPseudoCube
import LeanPapers.DirectSums.Risk.CayleyFrame

/-! Extract coset geometries from the finite deletion groups and their
extra retractions. All retractions used here are consequences of the
frame homomorphisms and their action on the generators. -/

open scoped Classical

namespace LeanPapers.DirectSums.Risk.CayleyMark

noncomputable section

variable {d : ℕ} (F : Frame (Fin d) d)

abbrev fullLevel (d : ℕ) : Level (Fin d) d := ⟨Finset.univ,by simp⟩

private abbrev TopGroup := F.Carrier (fullLevel d)

private def includeSide (i : Fin d) : F.Carrier ((fullLevel d).erase i) →* TopGroup F :=
  F.restrict ((fullLevel d).erase i) (fullLevel d)

private def deleteSide (i : Fin d) : TopGroup F →* F.Carrier ((fullLevel d).erase i) :=
  F.restrict (fullLevel d) ((fullLevel d).erase i)

private def side (i : Fin d) : Subgroup (TopGroup F) := (includeSide F i).range

private def eraseEnd (i : Fin d) : TopGroup F →* TopGroup F :=
  (includeSide F i).comp (deleteSide F i)

private def generator (i : Fin d) : TopGroup F := F.gen (fullLevel d) i

private theorem erase_subset (i : Fin d) : ((fullLevel d).erase i).val ⊆ (fullLevel d).val :=
  Finset.erase_subset _ _

private theorem includeSide_injective (i : Fin d) : Function.Injective (includeSide F i) :=
  F.restrict_injective _ _ (erase_subset i)

private theorem eraseEnd_into (i : Fin d) (g : TopGroup F) : eraseEnd F i g ∈ side F i :=
  ⟨deleteSide F i g,rfl⟩

private theorem eraseEnd_fix (i : Fin d) (g : TopGroup F) (hg : g ∈ side F i) :
    eraseEnd F i g = g := by
  obtain ⟨x,rfl⟩ := hg
  have h := DFunLike.congr_fun (F.restrict_retract _ _ (erase_subset i)) x
  exact congrArg (includeSide F i) h

private theorem eraseEnd_gen (i j : Fin d) :
    eraseEnd F i (generator F j) = if j = i then 1 else generator F j := by
  change F.restrict ((fullLevel d).erase i) (fullLevel d)
    (F.restrict (fullLevel d) ((fullLevel d).erase i) (F.gen (fullLevel d) j)) = _
  rw [F.restrict_gen]
  by_cases hij : j = i
  · rw [if_neg (by simp [Level.erase,hij]),if_pos hij]
    exact map_one _
  · rw [if_pos (by simp [Level.erase,hij]),F.restrict_gen]
    simp [Level.erase,hij,generator]

private theorem eraseEnd_comm (i j : Fin d) (g : TopGroup F) :
    eraseEnd F i (eraseEnd F j g) = eraseEnd F j (eraseEnd F i g) := by
  refine DFunLike.congr_fun (F.hom_ext (f := (eraseEnd F i).comp (eraseEnd F j))
    (g := (eraseEnd F j).comp (eraseEnd F i)) ?_) g
  intro k
  change eraseEnd F i (eraseEnd F j (generator F k)) = eraseEnd F j (eraseEnd F i (generator F k))
  rw [eraseEnd_gen F j k,eraseEnd_gen F i k]
  by_cases hi : k = i
  · rw [if_pos hi,map_one]
    by_cases hj : k = j
    · rw [if_pos hj,map_one]
    · rw [if_neg hj,eraseEnd_gen,if_pos hi]
  · rw [if_neg hi]
    by_cases hj : k = j
    · rw [if_pos hj,map_one,eraseEnd_gen,if_pos hj]
    · rw [if_neg hj,eraseEnd_gen F i k,eraseEnd_gen F j k,if_neg hi,if_neg hj]

private theorem side_generators (i : Fin d) :
    side F i = Subgroup.closure (generator F '' {k | k ≠ i}) := by
  let K := Subgroup.closure (generator F '' {k | k ≠ i})
  apply le_antisymm
  · rintro g ⟨x,rfl⟩
    obtain ⟨w,rfl⟩ := F.generates ((fullLevel d).erase i) x
    change F.restrict ((fullLevel d).erase i) (fullLevel d)
      (wordValue (F.gen ((fullLevel d).erase i)) w) ∈ K
    rw [hom_wordValue]
    induction w with
    | nil => exact K.one_mem
    | cons a w ih =>
      change F.restrict ((fullLevel d).erase i) (fullLevel d) (F.gen ((fullLevel d).erase i) a) *
        wordValue (F.restrict ((fullLevel d).erase i) (fullLevel d) ∘ F.gen ((fullLevel d).erase i)) w ∈ K
      refine K.mul_mem ?_ ih
      rw [F.restrict_gen]
      by_cases hai : a = i
      · simp only [Level.erase,Finset.mem_erase,Finset.mem_univ,and_true,hai,ne_eq,not_true_eq_false,
          if_false]
        exact K.one_mem
      · rw [if_pos (by simp [Level.erase,hai])]
        exact Subgroup.subset_closure ⟨a,hai,rfl⟩
  · refine (Subgroup.closure_le (K := side F i)).2 ?_
    rintro _ ⟨k,hk,rfl⟩
    have h := eraseEnd_into F i (generator F k)
    rw [eraseEnd_gen,if_neg hk] at h
    exact h

private def doubleErase (i j : Fin d) : Level (Fin d) d := ((fullLevel d).erase i).erase j

private theorem doubleErase_eq_inter (i j : Fin d) :
    doubleErase i j = ((fullLevel d).erase i).inter ((fullLevel d).erase j) := by
  apply Subtype.ext
  ext a
  simp [doubleErase,Level.erase,Level.inter,and_comm]

private theorem embed_double_left (i j : Fin d) :
    (includeSide F i).comp (F.restrict (doubleErase i j) ((fullLevel d).erase i)) =
      F.restrict (doubleErase i j) (fullLevel d) :=
  F.restrict_comp _ _ _ (fun _ ha => Finset.erase_subset _ _ (Finset.mem_inter.mp ha).1)

private theorem embed_double_right (i j : Fin d) :
    (includeSide F j).comp (F.restrict (doubleErase i j) ((fullLevel d).erase j)) =
      F.restrict (doubleErase i j) (fullLevel d) :=
  F.restrict_comp _ _ _ (fun a ha => by
    have h := Finset.mem_inter.mp ha
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h.1).1,Finset.mem_univ _⟩)

private theorem includeSide_mem_other_iff (i j : Fin d) (g : F.Carrier ((fullLevel d).erase j)) :
    includeSide F j g ∈ side F i ↔ g ∈ (F.restrict (doubleErase i j) ((fullLevel d).erase j)).range := by
  constructor
  · intro h
    have hInter := F.inclusion_range_inter ((fullLevel d).erase i) ((fullLevel d).erase j) (fullLevel d)
      (erase_subset i) (erase_subset j) h (show includeSide F j g ∈ side F j from ⟨g,rfl⟩)
    rw [← doubleErase_eq_inter] at hInter
    obtain ⟨t,ht⟩ := hInter
    refine ⟨t,includeSide_injective F j ?_⟩
    exact (DFunLike.congr_fun (embed_double_right F i j) t).trans ht
  · rintro ⟨x,rfl⟩
    refine ⟨F.restrict (doubleErase i j) ((fullLevel d).erase i) x,?_⟩
    exact (DFunLike.congr_fun (embed_double_left F i j) x).trans
      (DFunLike.congr_fun (embed_double_right F i j) x).symm

private def eraseKernelMap (j : Fin d) : (eraseEnd F j).ker →* (deleteSide F j).ker :=
  ((eraseEnd F j).ker.subtype).codRestrict _ (fun a => MonoidHom.mem_ker.mpr (by
    apply includeSide_injective F j
    change eraseEnd F j (a : TopGroup F) = includeSide F j 1
    rw [map_one]
    exact MonoidHom.mem_ker.mp a.property))

private theorem eraseEnd_gen_mem_ker (j : Fin d) : generator F j ∈ (eraseEnd F j).ker :=
  MonoidHom.mem_ker.mpr (by rw [eraseEnd_gen,if_pos rfl])

private def finalExtra (E : Extra F) (i j : Fin d) : (eraseEnd F j).ker →* TopGroup F :=
  if h : j ∈ ((fullLevel d).erase i).val then
    (includeSide F i).comp ((E.map (fullLevel d) ((fullLevel d).erase i) j (erase_subset i) h).comp
      (eraseKernelMap F j))
  else 1

private theorem kernelMarker_eq (j : Fin d) (g : F.Carrier ((fullLevel d).erase j)) :
    eraseKernelMap F j
      (kernelConjugate (eraseEnd F j) (includeSide F j g)
        ⟨generator F j,eraseEnd_gen_mem_ker F j⟩) = F.kernelMarker (fullLevel d) j g := by
  apply Subtype.ext
  rfl

private theorem finalExtra_on (E : Extra F) (i j : Fin d) (hij : i ≠ j)
    (b : TopGroup F) (hbj : b ∈ side F j) (hbi : b ∈ side F i) :
    finalExtra F E i j
      (kernelConjugate (eraseEnd F j) b ⟨generator F j,eraseEnd_gen_mem_ker F j⟩) =
      (kernelConjugate (eraseEnd F j) b ⟨generator F j,eraseEnd_gen_mem_ker F j⟩ : TopGroup F) := by
  have hj : j ∈ ((fullLevel d).erase i).val := by simp [Level.erase,hij.symm]
  obtain ⟨g,rfl⟩ := hbj
  obtain ⟨t,rfl⟩ := (includeSide_mem_other_iff F i j g).mp hbi
  rw [finalExtra,dif_pos hj,MonoidHom.comp_apply,MonoidHom.comp_apply]
  let g := F.restrict (doubleErase i j) ((fullLevel d).erase j) t
  let f := E.map (fullLevel d) ((fullLevel d).erase i) j (erase_subset i) hj
  refine (congrArg (fun a => includeSide F i (f a)) (kernelMarker_eq F j g)).trans ?_
  change includeSide F i (f (F.kernelMarker (fullLevel d) j g)) = _
  rw [show f (F.kernelMarker (fullLevel d) j g) = _ from E.onRange _ _ _ _ _ t]
  change includeSide F i (F.restrict (doubleErase i j) ((fullLevel d).erase i) t *
    F.gen ((fullLevel d).erase i) j * (F.restrict (doubleErase i j) ((fullLevel d).erase i) t)⁻¹) = _
  rw [map_mul,map_mul,map_inv]
  have h := (DFunLike.congr_fun (embed_double_left F i j) t).trans
      (DFunLike.congr_fun (embed_double_right F i j) t).symm
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply] at h
  rw [h,show includeSide F i (F.gen ((fullLevel d).erase i) j) = generator F j by
    change F.restrict ((fullLevel d).erase i) (fullLevel d) (F.gen ((fullLevel d).erase i) j) = _
    rw [F.restrict_gen,if_pos ⟨hj,Finset.mem_univ _⟩]
    rfl]
  rfl

private theorem finalExtra_off (E : Extra F) (i j : Fin d) (hij : i ≠ j)
    (b : TopGroup F) (hbj : b ∈ side F j) (hbi : b ∉ side F i) :
    finalExtra F E i j
      (kernelConjugate (eraseEnd F j) b ⟨generator F j,eraseEnd_gen_mem_ker F j⟩) = 1 := by
  have hj : j ∈ ((fullLevel d).erase i).val := by simp [Level.erase,hij.symm]
  obtain ⟨g,rfl⟩ := hbj
  have hOff : g ∉ (F.restrict (doubleErase i j) ((fullLevel d).erase j)).range :=
    fun hg => hbi ((includeSide_mem_other_iff F i j g).mpr hg)
  rw [finalExtra,dif_pos hj,MonoidHom.comp_apply,MonoidHom.comp_apply]
  let f := E.map (fullLevel d) ((fullLevel d).erase i) j (erase_subset i) hj
  refine (congrArg (fun a => includeSide F i (f a)) (kernelMarker_eq F j g)).trans ?_
  change includeSide F i (f (F.kernelMarker (fullLevel d) j g)) = 1
  rw [show f (F.kernelMarker (fullLevel d) j g) = 1 from E.offRange _ _ _ _ _ _ hOff,map_one]

/-- Extract the finite coset geometry from the completed frame at its
top index. Nontriviality of the represented generators guarantees replacement. -/
def finiteCosetGeometry_of_frame (E : Extra F) (hNe : ∀ i, F.gen (fullLevel d) i ≠ 1) :
    FiniteCosetGeometry d where
  Carrier := TopGroup F
  sides := side F
  rectangleFree := cosetRectangleFree_of_deletionGeneratorRetractions
    (side F) (eraseEnd F) (eraseEnd_into F) (eraseEnd_fix F) (eraseEnd_comm F) (generator F)
    (fun j => by rw [eraseEnd_gen,if_pos rfl])
    (fun i j hij => by rw [eraseEnd_gen,if_neg hij.symm])
    (side_generators F) (finalExtra F E) (finalExtra_on F E) (finalExtra_off F E)
  replacement i := by
    refine ⟨generator F i,fun hi => hNe i ?_,fun j hji => ?_⟩
    · exact (eraseEnd_fix F i _ hi).symm.trans (by rw [eraseEnd_gen,if_pos rfl])
    · have h := eraseEnd_into F j (generator F i)
      rw [eraseEnd_gen,if_neg hji.symm] at h
      exact h

/-- Reduction from the coherent finite deletion constructions to the
universal family of finite Natarajan-one pseudocubes. -/
theorem finiteNatOneCubes_of_frames
    (h : ∀ d : ℕ, 0 < d → ∃ F : Frame (Fin d) d, Nonempty (Extra F) ∧
      ∀ i, F.gen (fullLevel d) i ≠ 1) :
    ∀ d : ℕ, 0 < d → ∃ (t : ℕ) (C : Finset (Fin d → Fin t)), DS.Cube 1 C ∧
      natarajanAtMost (↑C : Set (Fin d → Fin t)) 1 := by
  apply finiteNatOneCubes_of_finiteCosetGeometries
  intro d hd
  obtain ⟨F,⟨E⟩,hNe⟩ := h d hd
  exact ⟨finiteCosetGeometry_of_frame F E hNe⟩

end
end LeanPapers.DirectSums.Risk.CayleyMark
