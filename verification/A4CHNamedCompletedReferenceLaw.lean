import A4CHNamedCompletionAdditivity
import A4CHNamedProbabilityGraphRepresentation

/-! The completed probability is an actual model function graph and
its null family is exactly the entire outer null ideal. -/

open Lattice A4Borel A4CodedNull A4BooleanReal
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem namedAgreesOff_empty_of_subset {D : B} {P N : bSet B} (hP : D ≤ P ⊆ᴮ N) :
    D ≤ namedAgreesOff P (∅ : bSet B) N := by
  apply le_iInf
  intro x
  rw [← deduction]
  apply le_inf
  · rw [← deduction]
    let K := (D ⊓ (x ∈ᴮ N)ᶜ) ⊓ (x ∈ᴮ P)
    have hn : K ≤ x ∈ᴮ N :=
      bSet.mem_of_mem_subset (inf_le_left.trans (inf_le_left.trans hP)) inf_le_right
    exact ((le_inf hn (inf_le_left.trans inf_le_right)).trans inf_compl_eq_bot.le).trans bot_le
  · rw [← deduction]
    exact (bSet.bot_of_mem_empty inf_le_right).trans bot_le

theorem namedBorelOuterNull_in_completion {G D : B} {X σ graph nulls P : bSet B}
    (μ : NamedProbabilityCutReading G X σ graph nulls) (hDG : D ≤ G)
    (hP : D ≤ P ∈ᴮ namedBorelOuterNull X σ μ.mass) :
    D ≤ P ∈ᴮ namedCompletedFamily X σ (namedBorelOuterNull X σ μ.mass) := by
  obtain ⟨N,hN,h0,hSub⟩ := exists_namedBorelOuterNull_cover μ hDG hP
  exact namedCompletedBorel_enter μ hDG
    (bSet.subset_trans' hSub (sigmaEvent_subset (hDG.trans μ.finite.sigma) hN))
    (hDG.trans μ.finite.empty_mem) hN h0 (namedAgreesOff_empty_of_subset hSub)

namespace NamedCompletionMass
variable {G D : B} {X σ graph nulls : bSet B}
variable {μ : NamedProbabilityCutReading G X σ graph nulls}

theorem zero_iff (C : NamedCompletionMass μ) (hDG : D ≤ G) {P : bSet B}
    (hP : D ≤ P ∈ᴮ namedCompletedFamily X σ (namedBorelOuterNull X σ μ.mass)) :
    (D ≤ P ∈ᴮ namedBorelOuterNull X σ μ.mass) ↔ (D ≤ C.mass P =ᴮ checkedCut 0) := by
  constructor
  · intro hN
    obtain ⟨N,hN,h0,hS⟩ := exists_namedBorelOuterNull_cover μ hDG hN
    exact bSet.bv_trans (C.rep_mass hDG hP (hDG.trans μ.finite.empty_mem) hN h0
      (namedAgreesOff_empty_of_subset hS)) (hDG.trans μ.finite.empty)
  · intro h0
    obtain ⟨Q,N,hQ,hN,h₀N,hEq⟩ := exists_namedCompletedBorel_rep μ hDG hP
    have h₀Q := bSet.bv_trans (bSet.bv_symm (C.rep_mass hDG hP hQ hN h₀N hEq)) h0
    have hSub : D ≤ P ⊆ᴮ namedUnion₂ Q N := by
      apply namedEvent_subset_of_mem
      intro x
      rw [namedUnion₂_mem,← compl_compl ((x ∈ᴮ Q) ⊔ (x ∈ᴮ N)),
        le_compl_iff_disjoint_right,disjoint_iff_inf_le]
      let L := (D ⊓ (x ∈ᴮ P)) ⊓ ((x ∈ᴮ Q) ⊔ (x ∈ᴮ N))ᶜ
      have hN : L ≤ (x ∈ᴮ N)ᶜ := inf_le_right.trans (compl_le_compl le_sup_right)
      have hQ : L ≤ (x ∈ᴮ Q)ᶜ := inf_le_right.trans (compl_le_compl le_sup_left)
      have hAt := namedAgreesOff_at (inf_le_left.trans (inf_le_left.trans hEq) : L ≤ namedAgreesOff P Q N) hN
      have hQ' : L ≤ x ∈ᴮ Q := (le_inf (hAt.trans biimp_mp) (inf_le_left.trans inf_le_right)).trans bv_imp_elim
      exact (le_inf hQ' hQ).trans inf_compl_eq_bot.le
    exact namedBorelOuterNull_enter μ hDG (namedUnion₂_sigma (hDG.trans μ.finite.sigma) hQ hN)
      (namedBorelZero_union₂ μ hDG hQ hN h₀Q h₀N) hSub

end NamedCompletionMass

/-- A completed named law with a genuine normalized countably additive
probability graph, a complete null ideal, and exact agreement on Borel
event masses. -/
structure NamedCompletedReferenceLaw {G : B} {X σ graph nulls : bSet B}
    (μ : NamedProbabilityCutReading G X σ graph nulls) where
  graph : bSet B
  reading : NamedProbabilityCutReading G X
    (namedCompletedFamily X σ (namedBorelOuterNull X σ μ.mass)) graph (namedBorelOuterNull X σ μ.mass)
  is_probability : NamedProbabilityCutGraph G X
    (namedCompletedFamily X σ (namedBorelOuterNull X σ μ.mass)) graph (namedBorelOuterNull X σ μ.mass)
  null_ideal : G ≤ sigmaIdealClosureValue (namedBorelOuterNull X σ μ.mass)
  preserves_borel_mass : ∀ U, G ⊓ (U ∈ᴮ σ) ≤ reading.mass U =ᴮ μ.mass U

theorem exists_namedCompletedReferenceLaw {G : B} {X σ graph nulls : bSet B}
    (μ : NamedProbabilityCutReading G X σ graph nulls) :
    Nonempty (NamedCompletedReferenceLaw μ) := by
  obtain ⟨C⟩ := exists_namedCompletionMass μ
  let N := namedBorelOuterNull X σ μ.mass
  let R := namedCompletedFamily X σ N
  let g := namedProbabilityGraphOfMass G R C.mass
  have hOne : G ≤ C.mass X =ᴮ checkedCut 1 :=
    bSet.bv_trans (C.extends_borel le_rfl (sigmaFamilyValue_ambient μ.finite.sigma)) μ.one
  have hAt (U : bSet B) : G ⊓ (U ∈ᴮ R) ≤ bihimp (U ∈ᴮ N) (C.mass U =ᴮ checkedCut 0) := by
    let D := G ⊓ (U ∈ᴮ R)
    apply le_bihimp_iff.mpr
    exact ⟨(C.zero_iff (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right)).mp inf_le_right,
      (C.zero_iff (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right)).mpr inf_le_right⟩
  have hr := namedProbabilityGraphOfMass_is_probability C.finite C.countable hOne
  have hg : NamedProbabilityCutGraph G X R g N := by
    refine ⟨hr.sigma,hr.function,hr.ambient,hr.zero,hr.one,hr.bounds,hr.disjointAdd,hr.countableAdd,?_⟩
    intro U p
    rw [namedProbabilityGraphOfMass_mem C.ext]
    let D := G ⊓ ((G ⊓ (U ∈ᴮ R)) ⊓ (p =ᴮ C.mass U))
    have hUR : D ≤ U ∈ᴮ R := inf_le_right.trans (inf_le_left.trans inf_le_right)
    have hDG : D ≤ G := inf_le_left
    have he : D ≤ p =ᴮ C.mass U := inf_le_right.trans inf_le_right
    apply le_bihimp_iff.mpr
    constructor
    · have h0 := (C.zero_iff (inf_le_left.trans hDG) (inf_le_left.trans hUR)).mp
        (inf_le_right : D ⊓ (U ∈ᴮ N) ≤ U ∈ᴮ N)
      exact bSet.bv_trans (inf_le_left.trans he) h0
    · have h0 := bSet.bv_trans (bSet.bv_symm (inf_le_left.trans he))
        (inf_le_right : D ⊓ (p =ᴮ checkedCut 0) ≤ p =ᴮ checkedCut 0)
      exact (C.zero_iff (inf_le_left.trans hDG) (inf_le_left.trans hUR)).mpr h0
  let reading : NamedProbabilityCutReading G X R g N :=
    ⟨C.mass,C.finite,C.countable,namedProbabilityGraphOfMass_lookup C.finite,hOne,hAt⟩
  exact ⟨⟨g,reading,hg,namedBorelOuterNull_sigmaIdeal μ,fun U => C.extends_borel inf_le_left inf_le_right⟩⟩

def NamedProbabilityCutReading.completion {G : B} {X σ graph nulls : bSet B}
    (μ : NamedProbabilityCutReading G X σ graph nulls) : NamedCompletedReferenceLaw μ :=
  Classical.choice (exists_namedCompletedReferenceLaw μ)

theorem namedBorelOuterNull_preserves_borel_null {G : B} {X σ graph nulls : bSet B}
    (μ : NamedProbabilityCutReading G X σ graph nulls) (U : bSet B) :
    G ⊓ (U ∈ᴮ σ) ≤ bihimp (U ∈ᴮ nulls) (U ∈ᴮ namedBorelOuterNull X σ μ.mass) := by
  let D := G ⊓ (U ∈ᴮ σ)
  have hh := le_bihimp_iff.mp (μ.null_iff U)
  apply le_bihimp_iff.mpr
  exact ⟨(namedBorelOuterNull_borel_eq_zero_iff μ (inf_le_left.trans inf_le_left)
    (inf_le_left.trans inf_le_right)).mpr hh.1,
    (le_inf inf_le_left ((namedBorelOuterNull_borel_eq_zero_iff μ (inf_le_left.trans inf_le_left)
      (inf_le_left.trans inf_le_right)).mp inf_le_right)).trans hh.2⟩

#print axioms NamedCompletionMass.zero_iff
#print axioms exists_namedCompletedReferenceLaw
#print axioms namedBorelOuterNull_preserves_borel_null
end A4CH

