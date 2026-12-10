import A4CHNamedTrainingGraphProbability

/-! Exact input marginals and null-coordinate preimages for actual
graph-layout training records and their completed iid probability. -/

open Lattice A4Borel A4BooleanReal
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedTrainingCoordinatePreimage_subset (S C : bSet B) (j : ℕ) :
    (⊤ : B) ≤ namedTrainingCoordinatePreimage S C j ⊆ᴮ S := by
  apply namedEvent_subset_of_mem
  intro s
  rw [namedTrainingCoordinatePreimage_mem]
  exact inf_le_right.trans inf_le_left

theorem namedTrainingCoordinatePreimage_mono {D : B} (S : bSet B) (j : ℕ) {C P : bSet B}
    (h : D ≤ C ⊆ᴮ P) :
    D ≤ namedTrainingCoordinatePreimage S C j ⊆ᴮ namedTrainingCoordinatePreimage S P j := by
  apply namedEvent_subset_of_mem
  intro s
  rw [namedTrainingCoordinatePreimage_mem,namedTrainingCoordinatePreimage_mem]
  refine le_inf (inf_le_right.trans inf_le_left) ?_
  rw [inf_left_comm,inf_iSup_eq']
  apply inf_le_right.trans
  apply iSup_le
  intro x
  exact le_iSup_of_le x (le_inf (bSet.mem_of_mem_subset (inf_le_left.trans h) (inf_le_right.trans inf_le_left))
    (inf_le_right.trans inf_le_right))

theorem namedTrainingGraphCoordinate_mass {G D : B} {n : ℕ} {X σ graph nulls jg jn C : bSet B}
    (μ : NamedProbabilityCutReading G X σ graph nulls)
    (ν : NamedProbabilityCutReading G (namedIidCarrier n X) (namedIidCylinderSigma n (namedIidCarrier n X) σ) jg jn)
    (hCyl : NamedIidCylinderLaw G n (namedIidCarrier n X) σ μ.mass ν.mass)
    (hDG : D ≤ G) (hC : D ≤ C ∈ᴮ σ) (j : Fin n) :
    let W := namedTrainingCoordinatePreimage (namedIidTrainingTuple X n) C j.val
    (D ≤ W ∈ᴮ namedTrainingGraphBorel n X σ) ∧
      D ≤ (namedTrainingGraphReading ν).mass W =ᴮ μ.mass C := by
  let W := namedTrainingCoordinatePreimage (namedIidTrainingTuple X n) C j.val
  let V := namedNestedTrainingCoordinatePreimage n X C j
  let P := namedTrainingArrayPullback n X
  have hV := namedNestedTrainingCoordinate_mass μ ν hCyl hDG hC j
  have he : D ≤ P W =ᴮ V := le_top.trans (namedTrainingArrayPullback_coordinate X C j)
  refine ⟨?_,?_⟩
  · rw [namedTrainingGraphBorel_mem]
    exact le_inf (bSet.bv_powerset_spec.mp (le_top.trans (namedTrainingCoordinatePreimage_subset _ _ _)))
      (bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl hV.1)
  · exact bSet.bv_trans ((le_inf hDG he).trans (ν.finite.congr _ _)) hV.2

theorem namedTrainingGraphCoordinate_outerNull {G D : B} {n : ℕ} {X σ graph nulls jg jn C : bSet B}
    (μ : NamedProbabilityCutReading G X σ graph nulls)
    (ν : NamedProbabilityCutReading G (namedIidCarrier n X) (namedIidCylinderSigma n (namedIidCarrier n X) σ) jg jn)
    (hCyl : NamedIidCylinderLaw G n (namedIidCarrier n X) σ μ.mass ν.mass)
    (hDG : D ≤ G) (hC : D ≤ C ∈ᴮ namedBorelOuterNull X σ μ.mass) (j : Fin n) :
    D ≤ namedTrainingCoordinatePreimage (namedIidTrainingTuple X n) C j.val ∈ᴮ
      namedBorelOuterNull (namedIidTrainingTuple X n) (namedTrainingGraphBorel n X σ)
        (namedTrainingGraphReading ν).mass := by
  obtain ⟨Q,hQ,hZero,hSub⟩ := exists_namedBorelOuterNull_cover μ hDG hC
  have hW := namedTrainingGraphCoordinate_mass μ ν hCyl hDG hQ j
  exact namedBorelOuterNull_enter (namedTrainingGraphReading ν) hDG hW.1
    (bSet.bv_trans hW.2 hZero) (namedTrainingCoordinatePreimage_mono _ _ hSub)

/-- The literal completed training marginal premise in the named
single-task experiment follows from the genuine iid law. -/
theorem namedTrainingGraph_nullMarginal {G : B} {n : ℕ} {X σ graph nulls jg jn : bSet B}
    (μ : NamedProbabilityCutReading G X σ graph nulls)
    (ν : NamedProbabilityCutReading G (namedIidCarrier n X) (namedIidCylinderSigma n (namedIidCarrier n X) σ) jg jn)
    (hCyl : NamedIidCylinderLaw G n (namedIidCarrier n X) σ μ.mass ν.mass) (j : Fin n) :
    G ≤ ⨅ C : bSet B, (C ∈ᴮ namedBorelOuterNull X σ μ.mass) ⟹
      (namedTrainingCoordinatePreimage (namedIidTrainingTuple X n) C j.val ∈ᴮ
        namedBorelOuterNull (namedIidTrainingTuple X n) (namedTrainingGraphBorel n X σ)
          (namedTrainingGraphReading ν).mass) := by
  apply le_iInf
  intro C
  rw [← deduction]
  exact namedTrainingGraphCoordinate_outerNull μ ν hCyl inf_le_left inf_le_right j

theorem namedTrainingGraph_functional (G : B) (X : bSet B) (n : ℕ) :
    G ≤ ⨅ s : bSet B, (s ∈ᴮ namedIidTrainingTuple X n) ⟹ bSet.is_func s := by
  apply le_iInf
  intro s
  rw [← deduction]
  exact namedIidTrainingTuple_functional n inf_le_right

#print axioms namedTrainingGraphCoordinate_mass
#print axioms namedTrainingGraph_nullMarginal
#print axioms namedTrainingGraph_functional
end A4CH
