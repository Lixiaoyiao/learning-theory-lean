import A4CHNamedIidProbability
import A4CHNamedIidSplitCylinders
import A4CHNamedCutProductInterchange
import A4CHNamedCompletedReferenceLaw

/-! Coordinate marginals of the genuine right-nested iid probability,
including null preimages after completion. -/

open Lattice A4BooleanReal A4Borel
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- The actual event that coordinate j of a right-nested tuple falls in C. -/
def namedNestedTrainingCoordinatePreimage (n : ℕ) (X C : bSet B) (j : Fin n) : bSet B :=
  namedIidCylinderEvent n (namedIidCarrier n X) (fun i => if i=j then C else X)

private theorem namedIidCutProduct_one (n : ℕ) :
    (⊤ : B) ≤ namedIidCutProduct n (fun _ => checkedCut 1) =ᴮ checkedCut 1 := by
  induction n with
  | zero => exact bSet.bv_refl
  | succ n ih =>
    exact bSet.bv_trans (nonnegativeMulCut_congr_on bSet.bv_refl ih)
      (by simpa only [one_mul] using (nonnegativeMulCut_checked (B := B) 1 1 zero_le_one zero_le_one))

private theorem namedProduct_right_unit {D : B} {C : bSet B}
    (hT : D ≤ C ∈ᴮ roundedCutCarrier B) (h₀ : D ≤ checkedCut 0 ⊆ᴮ C) :
    D ≤ nonnegativeMulCut C (checkedCut 1) =ᴮ C :=
  bSet.bv_trans (nonnegativeMulCut_checked_right 1 zero_le_one hT h₀) (scaleCut_one hT)

theorem namedIidCutProduct_coordinate {D : B} (n : ℕ) (V : Fin n → bSet B) (j : Fin n)
    (hT : D ≤ V j ∈ᴮ roundedCutCarrier B) (h₀ : D ≤ checkedCut 0 ⊆ᴮ V j)
    (hOne : ∀ i : Fin n, i ≠ j → D ≤ V i =ᴮ checkedCut 1) :
    D ≤ namedIidCutProduct n V =ᴮ V j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    revert hT h₀ hOne
    refine Fin.cases ?_ (fun i => ?_) j
    · intro hT h₀ hOne
      have hTail : D ≤ namedIidCutProduct n (V ∘ Fin.succ) =ᴮ checkedCut 1 :=
        bSet.bv_trans (namedIidCutProduct_congr_on n _ _ (fun i => hOne i.succ (Fin.succ_ne_zero _)))
          (le_top.trans (namedIidCutProduct_one n))
      exact bSet.bv_trans (nonnegativeMulCut_congr_on bSet.bv_refl hTail) (namedProduct_right_unit hT h₀)
    · intro hT h₀ hOne
      have hTail : D ≤ namedIidCutProduct n (V ∘ Fin.succ) =ᴮ V i.succ :=
        ih (V ∘ Fin.succ) i hT h₀ (fun j hj => hOne j.succ (fun h => hj (Fin.succ_injective n h)))
      have hHead : D ≤ V 0 =ᴮ checkedCut 1 := hOne 0 (Ne.symm (Fin.succ_ne_zero _))
      exact bSet.bv_trans (nonnegativeMulCut_congr_on hHead hTail)
        (bSet.bv_trans (le_top.trans (nonnegativeMulCut_comm _ _)) (namedProduct_right_unit hT h₀))

/-- Exact named marginal equality on every Borel coordinate event. -/
theorem namedNestedTrainingCoordinate_mass {G D : B} {n : ℕ} {X σ graph nulls jg jn C : bSet B}
    (μ : NamedProbabilityCutReading G X σ graph nulls)
    (ν : NamedProbabilityCutReading G (namedIidCarrier n X) (namedIidCylinderSigma n (namedIidCarrier n X) σ) jg jn)
    (hCyl : NamedIidCylinderLaw G n (namedIidCarrier n X) σ μ.mass ν.mass)
    (hDG : D ≤ G) (hC : D ≤ C ∈ᴮ σ) (j : Fin n) :
    (D ≤ namedNestedTrainingCoordinatePreimage n X C j ∈ᴮ namedIidCylinderSigma n (namedIidCarrier n X) σ) ∧
      D ≤ ν.mass (namedNestedTrainingCoordinatePreimage n X C j) =ᴮ μ.mass C := by
  let E (i : Fin n) := if i=j then C else X
  have hX := hDG.trans (sigmaFamilyValue_ambient μ.finite.sigma)
  have hE (i : Fin n) : D ≤ E i ∈ᴮ σ := by by_cases h : i=j <;> simp [E,h,hC,hX]
  have he : E j = C := if_pos rfl
  have hV := (le_inf hDG (le_iInf hE)).trans (hCyl E)
  have hTyped : D ≤ μ.mass (E j) ∈ᴮ roundedCutCarrier B :=
    (le_inf hDG (hE j)).trans (μ.finite.typed _)
  have hZero : D ≤ checkedCut 0 ⊆ᴮ μ.mass (E j) :=
    (le_inf hDG (hE j)).trans (μ.finite.nonnegative _)
  have h1 (i : Fin n) (hi : i ≠ j) : D ≤ μ.mass (E i) =ᴮ checkedCut 1 := by
    simpa only [E,if_neg hi] using hDG.trans μ.one
  refine ⟨namedIidCylinder_mem_namedIidCylinderSigma n _ σ E hE,?_⟩
  have hM := bSet.bv_trans hV (namedIidCutProduct_coordinate n (fun i => μ.mass (E i)) j hTyped hZero h1)
  change D ≤ ν.mass (namedNestedTrainingCoordinatePreimage n X C j) =ᴮ μ.mass (E j) at hM
  simpa only [he] using hM

theorem namedNestedTrainingCoordinate_mono {D : B} {n : ℕ} {X P Q : bSet B} (j : Fin n) (h : D ≤ P ⊆ᴮ Q) :
    D ≤ namedNestedTrainingCoordinatePreimage n X P j ⊆ᴮ namedNestedTrainingCoordinatePreimage n X Q j := by
  let Z := namedIidCarrier n X
  let E (P : bSet B) (i : Fin n) := if i=j then P else X
  have he : D ≤ namedIidCylinder n (E P) ⊆ᴮ namedIidCylinder n (E Q) :=
    namedIidCylinder_subset_mono n _ _ (fun i => by by_cases hi : i=j <;> simp [E,hi,h])
  apply namedEvent_subset_of_mem
  intro z
  change D ⊓ (z ∈ᴮ namedIidCylinderEvent n Z (E P)) ≤ z ∈ᴮ namedIidCylinderEvent n Z (E Q)
  rw [namedIidCylinderEvent,namedRelativeInter_mem,namedRelativeInter_mem]
  exact le_inf (inf_le_right.trans inf_le_left) (le_inf (inf_le_right.trans (inf_le_right.trans inf_le_left))
    (bSet.mem_of_mem_subset (inf_le_left.trans he) (inf_le_right.trans (inf_le_right.trans inf_le_right))))

/-- A null input event pulls back to the full outer null ideal of the
actual right-nested iid sample law. This is the nested-tuple result. -/
theorem namedNestedTrainingCoordinate_outerNull {G D : B} {n : ℕ} {X σ graph nulls jg jn C : bSet B}
    (μ : NamedProbabilityCutReading G X σ graph nulls)
    (ν : NamedProbabilityCutReading G (namedIidCarrier n X) (namedIidCylinderSigma n (namedIidCarrier n X) σ) jg jn)
    (hCyl : NamedIidCylinderLaw G n (namedIidCarrier n X) σ μ.mass ν.mass)
    (hDG : D ≤ G) (hC : D ≤ C ∈ᴮ namedBorelOuterNull X σ μ.mass) (j : Fin n) :
    D ≤ namedNestedTrainingCoordinatePreimage n X C j ∈ᴮ
      namedBorelOuterNull (namedIidCarrier n X) (namedIidCylinderSigma n (namedIidCarrier n X) σ) ν.mass := by
  obtain ⟨Q,hQ,h₀,hSub⟩ := exists_namedBorelOuterNull_cover μ hDG hC
  have hW := namedNestedTrainingCoordinate_mass μ ν hCyl hDG hQ j
  exact namedBorelOuterNull_enter ν hDG hW.1 (bSet.bv_trans hW.2 h₀)
    (namedNestedTrainingCoordinate_mono j hSub)

#print axioms namedNestedTrainingCoordinate_mass
#print axioms namedNestedTrainingCoordinate_outerNull
end A4CH

