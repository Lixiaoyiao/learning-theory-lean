import A4CHNamedFiniteRectangleIntegral
import A4CHNamedRectangleAlgebra
import A4CHNamedProductMonotoneIntegral
import A4CHNamedProductComplementScore

/-! Test-section probability functions are measurable on the entire
actual model product Borel sigma algebra. -/

open Lattice A4BooleanReal A4Borel
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedRelativeComplement_satisfies (X E : bSet B) :
    (⊤ : B) ≤ relativeComplementValue X E (namedRelativeComplement X E) := by
  refine le_inf bSet.subset.mk_subset (le_iInf fun z => ?_)
  rw [← deduction,namedRelativeComplement_mem,top_inf_eq]
  apply le_inf
  · rw [← deduction]
    exact inf_le_right.trans inf_le_right
  · rw [← deduction]

theorem namedIncreasingValue_of_le {G : B} {E : ℕ → bSet B}
    (h : G ≤ namedIncreasingValue E) (i j : ℕ) (hij : i ≤ j) :
    G ≤ E i ⊆ᴮ E j := by
  induction hij with
  | refl => exact bSet.subset_self
  | @step k _ hk => exact bSet.subset_trans' hk (h.trans (iInf_le _ k))

private theorem namedProductSectionScoreFamily_increasing {G : B}
    {S X σ τ graph nulls : bSet B} (ν : NamedProbabilityCutReading G X τ graph nulls)
    (hσ : G ≤ sigmaFamilyValue S σ) :
    G ≤ namedIncreasingClosureValue (namedProductSectionScoreFamily (S := S) ν σ) := by
  let P := namedProductSectionScoreFamily (S := S) ν σ
  let Z := generatedBorelName (bSet.prod S X) (namedRectangleGenerators S X σ τ)
  apply le_iInf
  intro E
  rw [← deduction]
  let D := G ⊓ ((⨅ n : ℕ, E n ∈ᴮ P) ⊓ namedIncreasingValue E)
  have hDG : D ≤ G := inf_le_left
  have hE (n : ℕ) : D ≤ E n ∈ᴮ P := inf_le_right.trans (inf_le_left.trans (iInf_le _ n))
  have hInc : D ≤ namedIncreasingValue E := inf_le_right.trans inf_le_right
  have hB (n : ℕ) : D ≤ E n ∈ᴮ Z :=
    ((hE n).trans_eq (namedProductSectionScoreFamily_mem ν σ (E n))).trans inf_le_left
  have hU : D ≤ namedIndexedUnion E ∈ᴮ Z :=
    namedIndexedUnion_sigma E (le_top.trans (generatedBorelName_sigmaFamily _ _)) hB
  let f (n : ℕ) := namedProductSectionScore ν hDG (hDG.trans hσ) (hE n)
  let g := NamedUnitTrainingScore.countableSup f (hDG.trans hσ)
  apply namedProductSectionScoreFamily_enter ν hDG (hDG.trans hσ) hU g
  intro s
  let L := D ⊓ (s ∈ᴮ S)
  let F (n : ℕ) := namedRelationSection X (E n) s
  have hLG : L ≤ G := inf_le_left.trans hDG
  have hSec (n : ℕ) : L ≤ F n ∈ᴮ τ :=
    namedProductBorel_testSection_measurable (hLG.trans hσ) (hLG.trans ν.finite.sigma)
      (inf_le_left.trans (hB n)) inf_le_right
  have hMon (i j : ℕ) (hij : i ≤ j) : L ≤ F i ⊆ᴮ F j :=
    namedRelationSection_mono X s (inf_le_left.trans (namedIncreasingValue_of_le hInc i j hij))
  have hMass := ν.countable.from_below ν.finite.sigma F hLG hSec hMon
  have hEq : L ≤ ν.mass (namedRelationSection X (namedIndexedUnion E) s) =ᴮ ν.mass (namedIndexedUnion F) :=
    (le_inf hLG (le_top.trans (namedRelationSection_countable_union X s E))).trans (ν.finite.congr _ _)
  change L ≤ countableCutSup (fun n => ν.mass (F n)) =ᴮ ν.mass (namedRelationSection X (namedIndexedUnion E) s)
  exact bSet.bv_trans (bSet.bv_symm hMass) (bSet.bv_symm hEq)

private theorem namedProductSectionScoreFamily_complement {G : B}
    {S X σ τ graph nulls : bSet B} (ν : NamedProbabilityCutReading G X τ graph nulls)
    (hσ : G ≤ sigmaFamilyValue S σ) (hFun : G ≤ bSet.is_func graph) :
    G ≤ namedMonotoneComplementValue (bSet.prod S X) (namedProductSectionScoreFamily (S := S) ν σ) := by
  let P := namedProductSectionScoreFamily (S := S) ν σ
  let Z := generatedBorelName (bSet.prod S X) (namedRectangleGenerators S X σ τ)
  apply le_iInf
  intro E
  rw [← deduction]
  let D := G ⊓ (E ∈ᴮ P)
  let U := namedRelativeComplement (bSet.prod S X) E
  have hDG : D ≤ G := inf_le_left
  have hE : D ≤ E ∈ᴮ P := inf_le_right
  have hB : D ≤ E ∈ᴮ Z :=
    (hE.trans_eq (namedProductSectionScoreFamily_mem ν σ E)).trans inf_le_left
  have hU : D ≤ U ∈ᴮ Z := namedRelativeComplement_sigma (le_top.trans (generatedBorelName_sigmaFamily _ _)) hB
  let f := namedProductSectionScore ν hDG (hDG.trans hσ) hE
  have hSec (s : bSet B) : D ⊓ (s ∈ᴮ S) ≤ namedRelationSection X E s ∈ᴮ τ :=
    namedProductBorel_testSection_measurable (inf_le_left.trans (hDG.trans hσ))
      (inf_le_left.trans (hDG.trans ν.finite.sigma)) (inf_le_left.trans hB) inf_le_right
  obtain ⟨g,hg,_⟩ := namedRelationSection_complement_score f (hDG.trans hσ) (ν.on hDG)
    (hDG.trans hFun) (le_top.trans (namedRelativeComplement_satisfies (bSet.prod S X) E))
    hSec (namedProductSectionScore_lookup ν hDG (hDG.trans hσ) hE)
  refine namedProductSectionScoreFamily_enter ν hDG (hDG.trans hσ) hU g (fun s => ?_)
  rw [hg s]
  exact bSet.bv_refl

theorem namedProductBorel_subset_sectionScoreFamily {G : B} {S X σ τ graph nulls : bSet B}
    (ν : NamedProbabilityCutReading G X τ graph nulls)
    (hσ : G ≤ sigmaFamilyValue S σ) (hFun : G ≤ bSet.is_func graph) :
    G ≤ generatedBorelName (bSet.prod S X) (namedRectangleGenerators S X σ τ) ⊆ᴮ
      namedProductSectionScoreFamily (S := S) ν σ := by
  have hSub : G ≤ namedProductSectionScoreFamily (S := S) ν σ ⊆ᴮ bSet.bv_powerset (bSet.prod S X) :=
    (le_inf bSet.subset.mk_subset bSet.subset.mk_subset).trans bSet.subset_trans
  exact namedProductBorel_subset_of_monotone_rectangles hσ ν.finite.sigma hSub
    (namedProductSectionScoreFamily_complement ν hσ hFun) (namedProductSectionScoreFamily_increasing ν hσ)
    (fun D n A C hDG hA hC =>
      by
        have hB := namedRectUnion_productBorel_mem A C (hDG.trans hσ) (hDG.trans ν.finite.sigma) hA hC
        have hF := namedFiniteRectUnion_score_family (ν.on hDG) (hDG.trans hσ) A C hA hC bSet.bv_refl
        let f := namedProductSectionScore (ν.on hDG) le_rfl (hDG.trans hσ) hF
        exact namedProductSectionScoreFamily_enter ν hDG (hDG.trans hσ) hB f (fun _ => bSet.bv_refl))

/-- A product Borel event has a genuine measurable test-section score,
whose mass equals the value of the actual named probability graph. -/
theorem exists_namedProductBorel_sectionScore {G : B} {S X σ τ graph nulls E : bSet B}
    (ν : NamedProbabilityCutReading G X τ graph nulls)
    (hσ : G ≤ sigmaFamilyValue S σ) (hFun : G ≤ bSet.is_func graph)
    (hE : G ≤ E ∈ᴮ generatedBorelName (bSet.prod S X) (namedRectangleGenerators S X σ τ)) :
    ∃ f : NamedUnitTrainingScore G S σ,
      (∀ s, f.value s = ν.mass (namedRelationSection X E s)) ∧
      (∀ s, G ⊓ (s ∈ᴮ S) ≤ bSet.pair (namedRelationSection X E s) (f.value s) ∈ᴮ graph) := by
  have hF := bSet.mem_of_mem_subset (namedProductBorel_subset_sectionScoreFamily ν hσ hFun) hE
  let f := namedProductSectionScore ν le_rfl hσ hF
  exact ⟨f,fun _ => rfl,namedProductSectionScore_lookup ν le_rfl hσ hF⟩

#print axioms namedProductBorel_subset_sectionScoreFamily
#print axioms exists_namedProductBorel_sectionScore
end A4CH

