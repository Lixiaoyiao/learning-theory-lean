import A4CHNamedSectionScoreFamily
import A4CHNamedProductMonotoneIntegral
import A4CHNamedMonotoneClassOps

/-! A choice-free named integral of the canonical test-section mass.
Measurable scores for that mass compute exactly the same integral. -/

open Lattice A4BooleanReal A4Borel
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem indexedUnion_congr_of_names {I : Type} {D : B} {A C : I → bSet B}
    (h : ∀ i, D ≤ A i =ᴮ C i) : D ≤ namedIndexedUnion A =ᴮ namedIndexedUnion C := by
  apply bSet.subset_ext
  · apply namedEvent_subset_of_mem
    intro z
    rw [namedIndexedUnion_mem,namedIndexedUnion_mem,inf_iSup_eq']
    exact iSup_le fun i => le_iSup_of_le i (bSet.mem_congr bSet.bv_refl (inf_le_left.trans (h i)) inf_le_right)
  · apply namedEvent_subset_of_mem
    intro z
    rw [namedIndexedUnion_mem,namedIndexedUnion_mem,inf_iSup_eq']
    exact iSup_le fun i => le_iSup_of_le i
      (bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans (h i))) inf_le_right)

def namedCanonicalSectionSuperlevel {G : B} {S X τ graph nulls : bSet B}
    (ν : NamedProbabilityCutReading G X τ graph nulls) (E : bSet B) (q : ℚ) : bSet B :=
  namedIndexedUnion (fun p : {p : ℚ // q < p} =>
    namedRelativeComplement S (namedCanonicalTestSublevel (S := S) ν E p.val))

/-- Integral formed directly from the named mass-sublevel sets, with
no arbitrary choice of a measurable score witness. -/
def namedCanonicalSectionIntegral {G : B} {S X τ graph nulls : bSet B}
    (ν : NamedProbabilityCutReading G X τ graph nulls) (μ : bSet B → bSet B) (E : bSet B) : bSet B :=
  countableCutSup (fun m =>
    scaleCut (1/(m+1 : ℕ)) (finiteCutSum (m+1) (fun j =>
      μ (namedCanonicalSectionSuperlevel (S := S) ν E (cutMeshValue (m+1) (j.val+1))))))

theorem namedCanonicalSectionSuperlevel_congr {G D : B} {S X τ graph nulls E F : bSet B}
    (ν : NamedProbabilityCutReading G X τ graph nulls) (q : ℚ) (hDG : D ≤ G) (hEq : D ≤ E =ᴮ F) :
    D ≤ namedCanonicalSectionSuperlevel (S := S) ν E q =ᴮ namedCanonicalSectionSuperlevel (S := S) ν F q :=
  indexedUnion_congr_of_names (fun p : {p : ℚ // q < p} =>
    namedComplement_congr (namedCanonicalTestSublevel_congr ν p.val hDG hEq))

theorem namedCanonicalSectionIntegral_congr {G D : B} {S X σ τ graph nulls E F : bSet B}
    {μ : bSet B → bSet B} (law : NamedFiniteCutLaw G S σ μ)
    (ν : NamedProbabilityCutReading G X τ graph nulls) (hDG : D ≤ G) (hEq : D ≤ E =ᴮ F) :
    D ≤ namedCanonicalSectionIntegral (S := S) ν μ E =ᴮ namedCanonicalSectionIntegral (S := S) ν μ F := by
  apply countableCutSup_congr
  intro n
  apply scaleCut_congr
  apply finiteCutSum_congr
  intro i
  exact (le_inf hDG (namedCanonicalSectionSuperlevel_congr (S := S) ν
    (cutMeshValue (n+1) (i.val+1)) hDG hEq)).trans (law.congr _ _)

/-- The literal lower-sum integral of any valid section score matches
the canonical integral name on the whole subcondition. -/
theorem namedCanonicalSectionIntegral_eq_of_score {G D : B} {S X σ τ graph nulls E : bSet B}
    {μ : bSet B → bSet B} (law : NamedFiniteCutLaw G S σ μ)
    (ν : NamedProbabilityCutReading G X τ graph nulls) (hDG : D ≤ G)
    (f : NamedUnitTrainingScore D S σ)
    (hRead : ∀ s, D ⊓ (s ∈ᴮ S) ≤ f.value s =ᴮ ν.mass (namedRelationSection X E s)) :
    D ≤ namedCanonicalSectionIntegral (S := S) ν μ E =ᴮ f.namedIntegral μ := by
  have hAt (q : ℚ) : D ≤ namedCanonicalSectionSuperlevel (S := S) ν E q =ᴮ f.strictSuperlevel q :=
    indexedUnion_congr_of_names (fun p : {p : ℚ // q < p} => namedComplement_congr
      (namedCanonicalTestSublevel_eq_of_score ν hDG (hDG.trans law.sigma) f hRead p.val))
  apply countableCutSup_congr
  intro m
  apply scaleCut_congr
  apply finiteCutSum_congr
  intro j
  exact (le_inf hDG (hAt (cutMeshValue (m+1) (j.val+1)))).trans (law.congr _ _)

#print axioms namedCanonicalSectionIntegral_congr
#print axioms namedCanonicalSectionIntegral_eq_of_score
end A4CH

