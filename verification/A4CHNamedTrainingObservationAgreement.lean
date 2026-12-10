import A4CHNamedTrainingObservation
import A4CHNamedScoreSup
import A4CHNamedProductMass

/-! Agreement of two literal training observations is the intersection
of the pullbacks of their label agreement at each training coordinate. -/

open Lattice A4Borel
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def namedTrainingObservationAgreement (n : ℕ) (T X Y f g : bSet B) : bSet B :=
  graphAgreementEvent (namedIidTrainingTuple X n) (namedTrainingObservationGraph n T X Y) f g

def namedTrainingCoordinateAgreement (n : ℕ) (T X Y f g : bSet B) : bSet B :=
  namedFiniteBooleanCell (namedIidTrainingTuple X n)
    (fun i : Fin n => namedTrainingCoordinatePreimage (namedIidTrainingTuple X n)
      (graphAgreementEvent X (namedTargetApplicationGraph T X Y) f g) i.val)
    (fun _ => true)

private theorem local_membership_eq {D : B} {s t U : bSet B} (h : D ≤ s =ᴮ t) :
    D ⊓ (s ∈ᴮ U) = D ⊓ (t ∈ᴮ U) :=
  le_antisymm (le_inf inf_le_left (bSet.mem_congr (inf_le_left.trans h) bSet.bv_refl inf_le_right))
    (le_inf inf_le_left (bSet.mem_congr (bSet.bv_symm (inf_le_left.trans h)) bSet.bv_refl inf_le_right))

private theorem local_graphAgreement_eq {D : B} {Z r f g z y w : bSet B}
    (hz : D ≤ z ∈ᴮ Z) (hF : D ≤ bSet.is_func r)
    (hy : D ≤ bSet.pair (bSet.pair f z) y ∈ᴮ r)
    (hw : D ≤ bSet.pair (bSet.pair g z) w ∈ᴮ r) :
    D ⊓ (z ∈ᴮ graphAgreementEvent Z r f g) = D ⊓ (y =ᴮ w) := by
  rw [graphAgreementEvent_mem,← inf_assoc,inf_eq_left.mpr hz,graphAgreementValue_lookup_eq r f g z y w hF hy hw]

set_option maxHeartbeats 1400000 in
/-- Two training transcripts agree exactly when the targets agree on
each coordinate of the training record, including the empty record. -/
theorem namedTrainingObservationAgreement_eq_coordinates {G : B} {T X Y f g : bSet B} (n : ℕ)
    (hT : G ≤ T ⊆ᴮ bSet.functions X Y) (hf : G ≤ f ∈ᴮ T) (hg : G ≤ g ∈ᴮ T) :
    G ≤ namedTrainingObservationAgreement n T X Y f g =ᴮ namedTrainingCoordinateAgreement n T X Y f g := by
  let S := namedIidTrainingTuple X n
  let A := graphAgreementEvent X (namedTargetApplicationGraph T X Y) f g
  let O := namedTrainingObservationAgreement n T X Y f g
  let E (i : Fin n) := namedTrainingCoordinatePreimage S A i.val
  let C := namedTrainingCoordinateAgreement n T X Y f g
  apply namedEvent_eq_of_mem
  intro s
  let D := G ⊓ (s ∈ᴮ S)
  have hDG : D ≤ G := inf_le_left
  have hs : D ≤ s ∈ᴮ S := inf_le_right
  obtain ⟨a,ha,hav⟩ := namedTrainingArrayGraph_exists hs
  have hF : D ≤ bSet.is_function X Y f :=
    bSet.mem_functions_iff.mp (hDG.trans (bSet.mem_of_mem_subset hT hf))
  have hG : D ≤ bSet.is_function X Y g :=
    bSet.mem_functions_iff.mp (hDG.trans (bSet.mem_of_mem_subset hT hg))
  choose b hb hfb using fun i => namedFunction_value_exists hF (ha i)
  choose c hc hgc using fun i => namedFunction_value_exists hG (ha i)
  have hObs : D ⊓ (s ∈ᴮ O) = D ⊓ (namedTrainingArrayGraph b =ᴮ namedTrainingArrayGraph c) :=
    local_graphAgreement_eq hs
      (hDG.trans ((namedTrainingObservationGraph_is_function n T X Y hT).trans (inf_le_left.trans inf_le_left)))
      (namedTrainingObservationGraph_evaluates n T X Y f s a b (hDG.trans hf) hs hav hb hfb)
      (namedTrainingObservationGraph_evaluates n T X Y g s a c (hDG.trans hg) hs hav hc hgc)
  have hAt (i : Fin n) : D ⊓ (s ∈ᴮ E i) = D ⊓ (b i =ᴮ c i) := by
    have hE : D ⊓ (s ∈ᴮ E i) = D ⊓ (a i ∈ᴮ A) := by
      rw [local_membership_eq hav]
      change D ⊓ (namedTrainingArrayGraph a ∈ᴮ namedTrainingCoordinatePreimage S A i.val) = _
      rw [namedTrainingCoordinatePreimage_mem_array,← inf_assoc,
        inf_eq_left.mpr (namedTrainingArrayGraph_typed a ha)]
    have hb' : D ≤ bSet.pair (bSet.pair f (a i)) (b i) ∈ᴮ namedTargetApplicationGraph T X Y := by
      rw [namedTargetApplicationGraph_lookup]
      exact le_inf (le_inf (bSet.prod_mem (hDG.trans hf) (ha i)) (hb i)) (hfb i)
    have hc' : D ≤ bSet.pair (bSet.pair g (a i)) (c i) ∈ᴮ namedTargetApplicationGraph T X Y := by
      rw [namedTargetApplicationGraph_lookup]
      exact le_inf (le_inf (bSet.prod_mem (hDG.trans hg) (ha i)) (hc i)) (hgc i)
    exact hE.trans (local_graphAgreement_eq (ha i)
      (hDG.trans ((namedTargetApplicationGraph_is_function T X Y hT).trans (inf_le_left.trans inf_le_left))) hb' hc')
  have hC : D ⊓ (s ∈ᴮ C) = D ⊓ (⨅ i, b i =ᴮ c i) := by
    change D ⊓ (s ∈ᴮ namedFiniteBooleanCell S E (fun _ => true)) = _
    rw [namedFiniteBooleanCell_mem,← inf_assoc,inf_eq_left.mpr hs]
    simp only [if_true]
    exact inf_iInf_of_local_eq hAt
  have hOsub : (s ∈ᴮ O) ≤ s ∈ᴮ S := by
    change (s ∈ᴮ graphAgreementEvent S (namedTrainingObservationGraph n T X Y) f g) ≤ _
    rw [graphAgreementEvent_mem]
    exact inf_le_left
  have hCsub : (s ∈ᴮ C) ≤ s ∈ᴮ S := by
    change (s ∈ᴮ namedFiniteBooleanCell S E (fun _ => true)) ≤ _
    rw [namedFiniteBooleanCell_mem]
    exact inf_le_left
  change G ⊓ (s ∈ᴮ O) = G ⊓ (s ∈ᴮ C)
  calc
    _ = D ⊓ (s ∈ᴮ O) := by rw [show G ⊓ (s ∈ᴮ S) ⊓ (s ∈ᴮ O) = _ from
      (inf_assoc _ _ _).trans (congrArg (G ⊓ ·) (inf_eq_right.mpr hOsub))]
    _ = D ⊓ (s ∈ᴮ C) := by rw [hObs,namedTrainingArrayGraph_eq_iff,hC]
    _ = _ := (inf_assoc _ _ _).trans (congrArg (G ⊓ ·) (inf_eq_right.mpr hCsub))

theorem namedTrainingGraphCoordinate_measurable {G : B} {n : ℕ} {X σ A : bSet B}
    (hσ : G ≤ sigmaFamilyValue X σ) (hA : G ≤ A ∈ᴮ σ) (j : Fin n) :
    G ≤ namedTrainingCoordinatePreimage (namedIidTrainingTuple X n) A j.val ∈ᴮ namedTrainingGraphBorel n X σ := by
  let W := namedTrainingCoordinatePreimage (namedIidTrainingTuple X n) A j.val
  let E (i : Fin n) := if i = j then A else X
  have hX := sigmaFamilyValue_ambient hσ
  have he (i : Fin n) : G ≤ E i ∈ᴮ σ := by
    by_cases h : i = j <;> simp [E,h,hA,hX]
  rw [namedTrainingGraphBorel_mem]
  exact le_inf (bSet.bv_powerset_spec.mp (le_top.trans (namedTrainingCoordinatePreimage_subset _ _ _)))
    (bSet.mem_congr (bSet.bv_symm (le_top.trans (namedTrainingArrayPullback_coordinate X A j))) bSet.bv_refl
      (namedIidCylinder_mem_namedIidCylinderSigma n _ σ E he))

/-- Per-input Borel agreement gives actual training Borel agreement. -/
theorem namedTrainingObservationAgreement_measurable {G : B} {T X Y σ f g : bSet B} (n : ℕ)
    (hT : G ≤ T ⊆ᴮ bSet.functions X Y) (hf : G ≤ f ∈ᴮ T) (hg : G ≤ g ∈ᴮ T)
    (hσ : G ≤ sigmaFamilyValue X σ)
    (hA : G ≤ graphAgreementEvent X (namedTargetApplicationGraph T X Y) f g ∈ᴮ σ) :
    G ≤ namedTrainingObservationAgreement n T X Y f g ∈ᴮ namedTrainingGraphBorel n X σ := by
  refine bSet.mem_congr (bSet.bv_symm (namedTrainingObservationAgreement_eq_coordinates n hT hf hg)) bSet.bv_refl ?_
  apply namedFiniteBooleanCell_sigma _ _ (le_top.trans (namedTrainingGraphBorel_sigma n X σ))
  exact namedTrainingGraphCoordinate_measurable hσ hA

#print axioms namedTrainingObservationAgreement_eq_coordinates
#print axioms namedTrainingObservationAgreement_measurable
end A4CH
