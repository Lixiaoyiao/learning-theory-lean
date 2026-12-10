import A4CHNamedCompletionMass
import A4CHNamedProbabilityGraphBuild

/-! Additivity of the actual completed mass. A common Borel zero cover
gives disjoint Borel representatives for any named disjoint sequence. -/

open Lattice A4Borel A4BooleanReal
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem namedAgreesOff_trim_right {D : B} {P Q N : bSet B}
    (h : D ≤ namedAgreesOff P Q N) :
    D ≤ namedAgreesOff P (namedRelativeComplement Q N) N := by
  apply le_iInf
  intro x
  rw [← deduction,namedRelativeComplement_mem]
  have hh := namedAgreesOff_at (inf_le_left.trans h) (inf_le_right : D ⊓ (x ∈ᴮ N)ᶜ ≤ (x ∈ᴮ N)ᶜ)
  apply le_inf
  · rw [← deduction]
    exact le_inf ((le_inf (inf_le_left.trans (hh.trans biimp_mp)) inf_le_right).trans bv_imp_elim)
      (inf_le_left.trans inf_le_right)
  · rw [← deduction]
    exact (le_inf (inf_le_left.trans (hh.trans biimp_mpr)) (inf_le_right.trans inf_le_left)).trans bv_imp_elim

private theorem namedTrimmedRepresentatives_disjoint {D : B} {P Q U V N : bSet B}
    (hP : D ≤ namedAgreesOff P U N) (hQ : D ≤ namedAgreesOff Q V N)
    (hDis : D ≤ namedDisjointValue P Q) :
    D ≤ namedDisjointValue (namedRelativeComplement U N) (namedRelativeComplement V N) := by
  apply le_iInf
  intro x
  rw [← deduction,namedRelativeComplement_mem,namedRelativeComplement_mem]
  let E := D ⊓ (((x ∈ᴮ U) ⊓ (x ∈ᴮ N)ᶜ) ⊓ ((x ∈ᴮ V) ⊓ (x ∈ᴮ N)ᶜ))
  have hE : E ≤ D := inf_le_left
  have hn : E ≤ (x ∈ᴮ N)ᶜ := inf_le_right.trans (inf_le_left.trans inf_le_right)
  have hp : E ≤ x ∈ᴮ P := (le_inf ((namedAgreesOff_at (hE.trans hP) hn).trans biimp_mpr)
    (inf_le_right.trans (inf_le_left.trans inf_le_left))).trans bv_imp_elim
  have hq : E ≤ x ∈ᴮ Q := (le_inf ((namedAgreesOff_at (hE.trans hQ) hn).trans biimp_mpr)
    (inf_le_right.trans (inf_le_right.trans inf_le_left))).trans bv_imp_elim
  exact (le_inf (hE.trans (hDis.trans (iInf_le _ x))) (le_inf hp hq)).trans bv_imp_elim

private theorem namedAgreesOff_union₂ {D : B} {P Q U V N : bSet B}
    (hP : D ≤ namedAgreesOff P U N) (hQ : D ≤ namedAgreesOff Q V N) :
    D ≤ namedAgreesOff (namedUnion₂ P Q) (namedUnion₂ U V) N :=
  namedAgreesOff_indexedUnion (A := fun b : Bool => if b then Q else P)
    (C := fun b : Bool => if b then V else U) (fun b => by cases b <;> simp [hP,hQ])

theorem exists_namedCompletedBorel_disjoint_reps {G D : B} {X σ graph nulls : bSet B}
    (μ : NamedProbabilityCutReading G X σ graph nulls) (hDG : D ≤ G) (P : ℕ → bSet B)
    (hP : ∀ n, D ≤ P n ∈ᴮ namedCompletedFamily X σ (namedBorelOuterNull X σ μ.mass))
    (hDis : ∀ i j, i ≠ j → D ≤ namedDisjointValue (P i) (P j)) :
    ∃ (Q : ℕ → bSet B) (N : bSet B), (D ≤ N ∈ᴮ σ) ∧ (D ≤ μ.mass N =ᴮ checkedCut 0) ∧
      (∀ n, D ≤ Q n ∈ᴮ σ) ∧ (∀ n, D ≤ namedAgreesOff (P n) (Q n) N) ∧
      ∀ i j, i ≠ j → D ≤ namedDisjointValue (Q i) (Q j) := by
  have hAt (n : ℕ) : ∃ Q N : bSet B, (D ≤ Q ∈ᴮ σ) ∧ (D ≤ N ∈ᴮ σ) ∧
        (D ≤ μ.mass N =ᴮ checkedCut 0) ∧ (D ≤ namedAgreesOff (P n) Q N) :=
    exists_namedCompletedBorel_rep μ hDG (hP n)
  choose U N hU hN h₀ hEq using hAt
  let Z := namedIndexedUnion N
  let Q (n : ℕ) := namedRelativeComplement (U n) Z
  have hSigma := hDG.trans μ.finite.sigma
  have hZ : D ≤ Z ∈ᴮ σ := namedIndexedUnion_sigma N hSigma hN
  have hUoff (n : ℕ) : D ≤ namedAgreesOff (P n) (U n) Z := by
    apply namedAgreesOff_enlarge (hEq n)
    apply namedEvent_subset_of_mem
    intro x
    rw [namedIndexedUnion_mem]
    exact inf_le_right.trans (le_iSup (fun j => x ∈ᴮ N j) n)
  exact ⟨Q,Z,hZ,namedBorelZero_countable_union μ hDG N hN h₀,
    fun n => namedEventDifference_sigma hSigma (hU n) hZ,
    fun n => namedAgreesOff_trim_right (hUoff n),
    fun i j hij => namedTrimmedRepresentatives_disjoint (hUoff i) (hUoff j) (hDis i j hij)⟩

namespace NamedCompletionMass

variable {G D : B} {X σ graph nulls : bSet B}
variable {μ : NamedProbabilityCutReading G X σ graph nulls}

theorem disjoint_add (C : NamedCompletionMass μ) (hDG : D ≤ G) {P Q : bSet B}
    (hP : D ≤ P ∈ᴮ namedCompletedFamily X σ (namedBorelOuterNull X σ μ.mass))
    (hQ : D ≤ Q ∈ᴮ namedCompletedFamily X σ (namedBorelOuterNull X σ μ.mass))
    (hDis : D ≤ namedDisjointValue P Q) :
    D ≤ addCut (C.mass P) (C.mass Q) =ᴮ C.mass (namedUnion₂ P Q) := by
  obtain ⟨U,E,hU,hE,h₀E,hPoff⟩ := exists_namedCompletedBorel_rep μ hDG hP
  obtain ⟨V,F,hV,hF,h₀F,hQoff⟩ := exists_namedCompletedBorel_rep μ hDG hQ
  let N := namedUnion₂ E F
  let U' := namedRelativeComplement U N
  let V' := namedRelativeComplement V N
  have hS := hDG.trans μ.finite.sigma
  have hN : D ≤ N ∈ᴮ σ := namedUnion₂_sigma hS hE hF
  have h₀ : D ≤ μ.mass N =ᴮ checkedCut 0 := namedBorelZero_union₂ μ hDG hE hF h₀E h₀F
  have hUE : D ≤ E ⊆ᴮ N := namedEvent_subset_of_mem fun z => by rw [namedUnion₂_mem]; exact inf_le_right.trans le_sup_left
  have hUF : D ≤ F ⊆ᴮ N := namedEvent_subset_of_mem fun z => by rw [namedUnion₂_mem]; exact inf_le_right.trans le_sup_right
  have hPo := namedAgreesOff_enlarge hPoff hUE
  have hQo := namedAgreesOff_enlarge hQoff hUF
  have hU' : D ≤ U' ∈ᴮ σ := namedEventDifference_sigma hS hU hN
  have hV' : D ≤ V' ∈ᴮ σ := namedEventDifference_sigma hS hV hN
  have hP' := namedAgreesOff_trim_right hPo
  have hQ' := namedAgreesOff_trim_right hQo
  have hUd := namedTrimmedRepresentatives_disjoint hPo hQo hDis
  have hSum : D ≤ addCut (μ.mass U') (μ.mass V') =ᴮ μ.mass (namedUnion₂ U' V') :=
    (le_inf (le_inf hDG (le_inf hU' hV')) hUd).trans (μ.finite.disjointAdd _ _)
  have hMeasPQ := namedUnion₂_sigma (hDG.trans (namedCompletedBorel_sigma μ)) hP hQ
  have hMeasUV := namedUnion₂_sigma hS hU' hV'
  have hWhole := C.rep_mass hDG hMeasPQ hMeasUV hN h₀ (namedAgreesOff_union₂ hP' hQ')
  exact bSet.bv_trans (addCut_congr (C.rep_mass hDG hP hU' hN h₀ hP') (C.rep_mass hDG hQ hV' hN h₀ hQ'))
    (bSet.bv_trans hSum (bSet.bv_symm hWhole))

theorem add_countable (C : NamedCompletionMass μ) (hDG : D ≤ G) (P : ℕ → bSet B)
    (hP : ∀ n, D ≤ P n ∈ᴮ namedCompletedFamily X σ (namedBorelOuterNull X σ μ.mass))
    (hDis : ∀ i j, i ≠ j → D ≤ namedDisjointValue (P i) (P j)) :
    D ≤ C.mass (namedIndexedUnion P) =ᴮ countableCutSup (fun n => C.mass (namedChargePrefix P n)) := by
  obtain ⟨Q,N,hN,h₀,hQ,hEq,hD⟩ := exists_namedCompletedBorel_disjoint_reps μ hDG P hP hDis
  have hS := hDG.trans (namedCompletedBorel_sigma μ)
  have hS' := hDG.trans μ.finite.sigma
  have hWhole := C.rep_mass hDG (namedIndexedUnion_sigma P hS hP) (namedIndexedUnion_sigma Q hS' hQ)
    hN h₀ (namedAgreesOff_indexedUnion hEq)
  have hPart (n : ℕ) : D ≤ C.mass (namedChargePrefix P n) =ᴮ μ.mass (namedChargePrefix Q n) :=
    C.rep_mass hDG (namedChargePrefix_sigma P n hS hP) (namedChargePrefix_sigma Q n hS' hQ)
      hN h₀ (namedAgreesOff_indexedUnion (fun i : Fin n => hEq i.val))
  exact bSet.bv_trans hWhole (bSet.bv_trans (μ.countable.addCountable D Q hDG hQ hD)
    (bSet.bv_symm (countableCutSup_congr_on hPart)))

theorem finite (C : NamedCompletionMass μ) :
    NamedFiniteCutLaw G X (namedCompletedFamily X σ (namedBorelOuterNull X σ μ.mass)) C.mass := by
  refine ⟨namedCompletedBorel_sigma μ,fun U => (C.bounds inf_le_left inf_le_right).1,
    fun U => (C.bounds inf_le_left inf_le_right).2.1,fun U => (C.bounds inf_le_left inf_le_right).2.2,C.ext,?_,?_⟩
  · exact bSet.bv_trans (C.extends_borel le_rfl μ.finite.empty_mem) μ.finite.empty
  · intro U V
    exact C.disjoint_add (inf_le_left.trans inf_le_left)
      (inf_le_left.trans (inf_le_right.trans inf_le_left))
      (inf_le_left.trans (inf_le_right.trans inf_le_right)) inf_le_right

theorem countable (C : NamedCompletionMass μ) :
    NamedCountablyAdditiveCutCharge G (namedCompletedFamily X σ (namedBorelOuterNull X σ μ.mass)) C.mass :=
  C.finite.toNamedCountablyAdditiveCutCharge (fun _ E hDG hE hDis => C.add_countable hDG E hE hDis)

end NamedCompletionMass

#print axioms exists_namedCompletedBorel_disjoint_reps
#print axioms NamedCompletionMass.countable
end A4CH

