import A4CHNamedProductSections
import A4CHNamedScoreMesh
import A4CHNamedReferenceGraph

/-! The canonical sublevel family of named product Borel events with
measurable test-section probabilities. Reading and entering the family
use the genuine probability graph on every permitted Boolean band. -/

open Lattice A4BooleanReal A4Borel
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- Restrict the reading of the same actual probability graph to a
smaller Boolean condition. -/
def NamedProbabilityCutReading.on {G D : B} {X τ graph nulls : bSet B}
    (ν : NamedProbabilityCutReading G X τ graph nulls) (hDG : D ≤ G) :
    NamedProbabilityCutReading D X τ graph nulls where
  mass := ν.mass
  finite := ν.finite.on hDG
  countable := (ν.finite.on hDG).toNamedCountablyAdditiveCutCharge
    (fun L E hLD hE hDisj => ν.countable.addCountable L E (hLD.trans hDG) hE hDisj)
  lookup := fun U => (inf_le_inf_right _ hDG).trans (ν.lookup U)
  one := hDG.trans ν.one
  null_iff := fun U => (inf_le_inf_right _ hDG).trans (ν.null_iff U)

private theorem section_index_congr {D : B} {X E s t : bSet B} (h : D ≤ s =ᴮ t) :
    D ≤ namedRelationSection X E s =ᴮ namedRelationSection X E t := by
  apply namedEvent_eq_of_mem
  intro x
  rw [namedRelationSection_mem,namedRelationSection_mem]
  apply le_antisymm
  · exact le_inf inf_le_left (le_inf (inf_le_right.trans inf_le_left)
      (bSet.mem_congr (bSet.pair_congr (inf_le_left.trans h) bSet.bv_refl) bSet.bv_refl
        (inf_le_right.trans inf_le_right)))
  · exact le_inf inf_le_left (le_inf (inf_le_right.trans inf_le_left)
      (bSet.mem_congr (bSet.pair_congr (bSet.bv_symm (inf_le_left.trans h)) bSet.bv_refl) bSet.bv_refl
        (inf_le_right.trans inf_le_right)))

theorem namedCutSublevel_eq_on {D : B} {C F : bSet B} (q : ℚ) (h : D ≤ C =ᴮ F) :
    D ⊓ (checkedCut q ⊆ᴮ C)ᶜ = D ⊓ (checkedCut q ⊆ᴮ F)ᶜ := by
  let P (U : bSet B) : B := (checkedCut q ⊆ᴮ U)ᶜ
  have he : bSet.B_ext P := bSet.B_ext_neg (h := bSet.B_ext_subset_right)
  exact le_antisymm (le_inf inf_le_left ((le_inf (inf_le_left.trans h) inf_le_right).trans (he C F)))
    (le_inf inf_le_left ((le_inf (bSet.bv_symm (inf_le_left.trans h)) inf_le_right).trans (he F C)))

/-- Strict rational sublevel of the genuine section mass. The Boolean
condition guards the chosen probability reader. -/
def namedCanonicalTestSublevel {G : B} {S X τ graph nulls : bSet B}
    (ν : NamedProbabilityCutReading G X τ graph nulls) (E : bSet B) (q : ℚ) : bSet B :=
  bSet.subset.mk (u := S) (fun k => G ⊓ (checkedCut q ⊆ᴮ ν.mass (namedRelationSection X E (S.func k)))ᶜ)

theorem namedCanonicalTestSublevel_mem {G : B} {S X τ graph nulls : bSet B}
    (ν : NamedProbabilityCutReading G X τ graph nulls) (E : bSet B) (q : ℚ) (s : bSet B) :
    (s ∈ᴮ namedCanonicalTestSublevel (S := S) ν E q) =
      (s ∈ᴮ S) ⊓ (G ⊓ (checkedCut q ⊆ᴮ ν.mass (namedRelationSection X E s))ᶜ) := by
  unfold namedCanonicalTestSublevel
  refine comprehension_mem_value S (fun v => G ⊓ (checkedCut q ⊆ᴮ ν.mass (namedRelationSection X E v))ᶜ) ?_ s
  intro u v
  let P (s : bSet B) := (checkedCut q ⊆ᴮ ν.mass (namedRelationSection X E s))ᶜ
  change (u =ᴮ v) ⊓ (G ⊓ P u) ≤ G ⊓ P v
  have hG : (u =ᴮ v) ⊓ (G ⊓ P u) ≤ G := inf_le_right.trans inf_le_left
  have he : (u =ᴮ v) ⊓ (G ⊓ P u) ≤ ν.mass (namedRelationSection X E u) =ᴮ ν.mass (namedRelationSection X E v) :=
    (le_inf hG (section_index_congr inf_le_left)).trans (ν.finite.congr _ _)
  exact le_inf hG ((le_inf he (inf_le_right.trans inf_le_right)).trans
    (bSet.B_ext_neg (h := bSet.B_ext_subset_right) _ _))

theorem namedCanonicalTestSublevel_congr {G D : B} {S X τ graph nulls E F : bSet B}
    (ν : NamedProbabilityCutReading G X τ graph nulls) (q : ℚ) (hDG : D ≤ G) (hEq : D ≤ E =ᴮ F) :
    D ≤ namedCanonicalTestSublevel (S := S) ν E q =ᴮ namedCanonicalTestSublevel (S := S) ν F q := by
  apply namedEvent_eq_of_mem
  intro s
  simp only [namedCanonicalTestSublevel_mem]
  let T := D ⊓ (s ∈ᴮ S)
  have hTG : T ≤ G := inf_le_left.trans hDG
  have he := (le_inf hTG (namedRelationSection_rel_congr X s (inf_le_left.trans hEq))).trans (ν.finite.congr _ _)
  change D ⊓ ((s ∈ᴮ S) ⊓ (G ⊓ _)) = D ⊓ ((s ∈ᴮ S) ⊓ (G ⊓ _))
  have hAnchor (P : B) : D ⊓ ((s ∈ᴮ S) ⊓ (G ⊓ P)) = T ⊓ P := by
    rw [← inf_assoc,← inf_assoc,show D ⊓ (s ∈ᴮ S) = T from rfl,inf_eq_left.mpr hTG]
  rw [hAnchor,hAnchor]
  exact namedCutSublevel_eq_on q he

private def productScoreMeasurable {G : B} {S X τ graph nulls : bSet B}
    (ν : NamedProbabilityCutReading G X τ graph nulls) (σ E : bSet B) : B :=
  G ⊓ ⨅ q : ℚ, namedCanonicalTestSublevel (S := S) ν E q ∈ᴮ σ

/-- Actual named family of product Borel events whose canonical
test-section masses are measurable functions of the training point. -/
def namedProductSectionScoreFamily {G : B} {S X τ graph nulls : bSet B}
    (ν : NamedProbabilityCutReading G X τ graph nulls) (σ : bSet B) : bSet B :=
  let Z := generatedBorelName (bSet.prod S X) (namedRectangleGenerators S X σ τ)
  bSet.subset.mk (u := Z) (fun k => productScoreMeasurable (S := S) ν σ (Z.func k))

theorem namedProductSectionScoreFamily_mem {G : B} {S X τ graph nulls : bSet B}
    (ν : NamedProbabilityCutReading G X τ graph nulls) (σ E : bSet B) :
    (E ∈ᴮ namedProductSectionScoreFamily (S := S) ν σ) =
      (E ∈ᴮ generatedBorelName (bSet.prod S X) (namedRectangleGenerators S X σ τ)) ⊓
        (G ⊓ ⨅ q : ℚ, namedCanonicalTestSublevel (S := S) ν E q ∈ᴮ σ) := by
  have he : bSet.B_ext (productScoreMeasurable (S := S) ν σ) := by
    intro U V
    unfold productScoreMeasurable
    apply le_inf (inf_le_right.trans inf_le_left)
    apply le_iInf
    intro q
    let D := (U =ᴮ V) ⊓ (G ⊓ ⨅ q : ℚ, namedCanonicalTestSublevel (S := S) ν U q ∈ᴮ σ)
    exact bSet.mem_congr (namedCanonicalTestSublevel_congr ν q
      (inf_le_right.trans inf_le_left : D ≤ G) inf_le_left) bSet.bv_refl
      (inf_le_right.trans (inf_le_right.trans (iInf_le _ q)))
  exact comprehension_mem_value _ _ he E

/-- Read the score record from the actual family member, on any
subcondition. Its value is definitionally the reference graph reading. -/
def namedProductSectionScore {G D : B} {S X σ τ graph nulls E : bSet B}
    (ν : NamedProbabilityCutReading G X τ graph nulls) (hDG : D ≤ G)
    (hσ : D ≤ sigmaFamilyValue S σ)
    (hE : D ≤ E ∈ᴮ namedProductSectionScoreFamily (S := S) ν σ) :
    NamedUnitTrainingScore D S σ := by
  rw [namedProductSectionScoreFamily_mem] at hE
  have hAt (s : bSet B) : D ⊓ (s ∈ᴮ S) ≤ G ⊓ (namedRelationSection X E s ∈ᴮ τ) :=
    le_inf (inf_le_left.trans hDG) (namedProductBorel_testSection_measurable
      (inf_le_left.trans hσ) (inf_le_left.trans (hDG.trans ν.finite.sigma))
      (inf_le_left.trans (hE.trans inf_le_left)) inf_le_right)
  refine ⟨fun s => ν.mass (namedRelationSection X E s),namedCanonicalTestSublevel (S := S) ν E,?_,?_,?_,?_,?_⟩
  · exact fun s => (hAt s).trans (ν.finite.typed _)
  · exact fun s => (hAt s).trans (ν.finite.nonnegative _)
  · exact fun s => (hAt s).trans (ν.finite.bounded _)
  · exact fun q => hE.trans (inf_le_right.trans (inf_le_right.trans (iInf_le _ q)))
  · intro q s
    rw [namedCanonicalTestSublevel_mem]
    let T := D ⊓ (s ∈ᴮ S)
    change T ⊓ ((s ∈ᴮ S) ⊓ (G ⊓ _)) = T ⊓ _
    rw [← inf_assoc,inf_eq_left.mpr (show T ≤ s ∈ᴮ S from inf_le_right),← inf_assoc,
      inf_eq_left.mpr (show T ≤ G from inf_le_left.trans hDG)]

theorem namedProductSectionScore_lookup {G D : B} {S X σ τ graph nulls E : bSet B}
    (ν : NamedProbabilityCutReading G X τ graph nulls) (hDG : D ≤ G)
    (hσ : D ≤ sigmaFamilyValue S σ)
    (hE : D ≤ E ∈ᴮ namedProductSectionScoreFamily (S := S) ν σ) (s : bSet B) :
    D ⊓ (s ∈ᴮ S) ≤ bSet.pair (namedRelationSection X E s)
      ((namedProductSectionScore ν hDG hσ hE).value s) ∈ᴮ graph := by
  change D ⊓ (s ∈ᴮ S) ≤ bSet.pair (namedRelationSection X E s) (ν.mass _) ∈ᴮ graph
  rw [namedProductSectionScoreFamily_mem] at hE
  exact (le_inf (inf_le_left.trans hDG) (namedProductBorel_testSection_measurable
    (inf_le_left.trans hσ) (inf_le_left.trans (hDG.trans ν.finite.sigma))
    (inf_le_left.trans (hE.trans inf_le_left)) inf_le_right)).trans (ν.lookup _)

/-- Any measurable score agreeing locally with the actual test mass
has the same named strict sublevels on the condition. -/
theorem namedCanonicalTestSublevel_eq_of_score {G D : B} {S X σ τ graph nulls E : bSet B}
    (ν : NamedProbabilityCutReading G X τ graph nulls) (hDG : D ≤ G)
    (hσ : D ≤ sigmaFamilyValue S σ)
    (f : NamedUnitTrainingScore D S σ)
    (hRead : ∀ s, D ⊓ (s ∈ᴮ S) ≤ f.value s =ᴮ ν.mass (namedRelationSection X E s)) (q : ℚ) :
    D ≤ namedCanonicalTestSublevel (S := S) ν E q =ᴮ f.sublevel q := by
  apply namedEvent_eq_of_mem
  intro s
  rw [namedCanonicalTestSublevel_mem]
  let T := D ⊓ (s ∈ᴮ S)
  have hAnchor (P : B) : D ⊓ ((s ∈ᴮ S) ⊓ (G ⊓ P)) = T ⊓ P := by
    rw [← inf_assoc,← inf_assoc,show D ⊓ (s ∈ᴮ S) = T from rfl,inf_eq_left.mpr (inf_le_left.trans hDG)]
  have hs : D ⊓ (s ∈ᴮ f.sublevel q) ≤ s ∈ᴮ S :=
    bSet.mem_of_mem_subset (inf_le_left.trans (sigmaEvent_subset hσ (f.measurable q))) inf_le_right
  have hEq : T ⊓ (s ∈ᴮ f.sublevel q) = D ⊓ (s ∈ᴮ f.sublevel q) := by
    rw [inf_right_comm D (s ∈ᴮ S),inf_eq_left.mpr hs]
  rw [hAnchor,← hEq,f.sublevelValue q s]
  exact (namedCutSublevel_eq_on q (hRead s)).symm

/-- Any measurable score record agreeing locally with the actual test
mass witnesses membership in the canonical family. -/
theorem namedProductSectionScoreFamily_enter {G D : B} {S X σ τ graph nulls E : bSet B}
    (ν : NamedProbabilityCutReading G X τ graph nulls) (hDG : D ≤ G)
    (hσ : D ≤ sigmaFamilyValue S σ)
    (hE : D ≤ E ∈ᴮ generatedBorelName (bSet.prod S X) (namedRectangleGenerators S X σ τ))
    (f : NamedUnitTrainingScore D S σ)
    (hRead : ∀ s, D ⊓ (s ∈ᴮ S) ≤ f.value s =ᴮ ν.mass (namedRelationSection X E s)) :
    D ≤ E ∈ᴮ namedProductSectionScoreFamily (S := S) ν σ := by
  rw [namedProductSectionScoreFamily_mem]
  exact le_inf hE (le_inf hDG (le_iInf fun q => bSet.mem_congr
    (bSet.bv_symm (namedCanonicalTestSublevel_eq_of_score ν hDG hσ f hRead q)) bSet.bv_refl (f.measurable q)))

#print axioms namedProductSectionScoreFamily_mem
#print axioms namedProductSectionScore_lookup
#print axioms namedProductSectionScoreFamily_enter
end A4CH

