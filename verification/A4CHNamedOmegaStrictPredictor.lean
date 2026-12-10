import A4CHNamedOmegaRecords
import A4CHNamedScoreGraphCells
import A4CHNamedPrefixHighSuccess

/-! The actual CH prefix predictor built from the canonical support,
eligibility and label relations. Its conull high-score implication is a
literal success test of the original section-risk formula. -/

open Lattice A4SectionRisk
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def namedOmegaStrictPredictor {G : B} {S X σ : bSet B}
    {charge : (omegaOne : bSet B).type → bSet B → bSet B} {law : bSet B → bSet B} {θ : ℚ}
    (H : NamedOmegaStrictScores G (bSet.prod S X) σ charge law θ)
    (A Y obs lab : bSet B) (targets : (omegaOne : bSet B).type → bSet B)
    (fallback : bSet B → bSet B) : bSet B :=
  let Z := bSet.prod S X
  namedPrefixRule (bSet.prod Z A) omegaOne Y (namedOmegaEligibility Z A obs targets)
    (H.liftedRelation A) (namedOmegaLabels Z A Y lab targets) fallback

theorem namedOmegaStrictPredictor_is_function {G D : B} {S X σ : bSet B}
    {charge : (omegaOne : bSet B).type → bSet B → bSet B} {law : bSet B → bSet B} {θ : ℚ}
    (H : NamedOmegaStrictScores G (bSet.prod S X) σ charge law θ)
    (A Y obs lab : bSet B) (targets : (omegaOne : bSet B).type → bSet B)
    (fallback : bSet B → bSet B)
    (hF : D ≤ ⨅ q : bSet B, (q ∈ᴮ bSet.prod (bSet.prod S X) A) ⟹ (fallback q ∈ᴮ Y))
    (hf : ∀ q r, (q =ᴮ r) ≤ fallback q =ᴮ fallback r)
    (hLab : D ≤ bSet.is_func lab) :
    D ≤ bSet.is_function (bSet.prod (bSet.prod S X) A) Y
      (namedOmegaStrictPredictor H A Y obs lab targets fallback) :=
  namedPrefixRule_is_function _ _ _ _ _ _ fallback (bSet.check_Ord PSet.aleph_one_Ord) hF hf
    (namedOmegaLabels_is_func _ _ _ _ _ hLab)

/-- A true record within its strict score support is a correct
prediction outside the actual named common-space prefix exception. -/
theorem namedOmegaStrictPredictor_success_when_high {G D : B} {S X σ A Y obs lab s x a y : bSet B}
    {charge : (omegaOne : bSet B).type → bSet B → bSet B} {law : bSet B → bSet B} {θ : ℚ}
    (H : NamedOmegaStrictScores G (bSet.prod S X) σ charge law θ)
    (targets : (omegaOne : bSet B).type → bSet B) (i : (omegaOne : bSet B).type)
    (fallback : bSet B → bSet B) (hf : ∀ q r, (q =ᴮ r) ≤ fallback q =ᴮ fallback r)
    (hs : D ≤ s ∈ᴮ S) (hx : D ≤ x ∈ᴮ X) (ha : D ≤ a ∈ᴮ A) (hy : D ≤ y ∈ᴮ Y)
    (hObs : D ≤ bSet.is_func obs) (hLab : D ≤ bSet.is_func lab)
    (ha' : D ≤ bSet.pair (bSet.pair (targets i) (bSet.pair s x)) a ∈ᴮ obs)
    (hy' : D ≤ bSet.pair (bSet.pair (targets i) (bSet.pair s x)) y ∈ᴮ lab)
    (hHigh : D ≤ bSet.pair s x ∈ᴮ (H.layers i).support)
    (hGood : D ≤ (bSet.pair s x ∈ᴮ namedBadUnion (bSet.prod S X) ((omegaOne : bSet B).func i)
      (namedOmegaScoreTable (namedOmegaScoreBadRows H obs lab targets i)))ᶜ) :
    D ≤ successAtValue (namedOmegaStrictPredictor H A Y obs lab targets fallback)
      obs lab A Y (targets i) s x := by
  let Z := bSet.prod S X
  let z := bSet.pair s x
  let q := bSet.pair z a
  let I := (omegaOne : bSet B).func i
  let E := namedOmegaEligibility Z A obs targets
  let L := namedOmegaLabels Z A Y lab targets
  have hZ : D ≤ z ∈ᴮ Z := bSet.prod_mem hs hx
  have hi : D ≤ I ∈ᴮ (omegaOne : bSet B) := by
    rw [omegaOne_checkedIndex_cover]
    exact le_iSup_of_le i bSet.bv_refl
  have hE : D ≤ bSet.pair I q ∈ᴮ E :=
    ((le_inf le_rfl ha').trans_eq (namedOmegaEligibility_lookup_on targets i bSet.bv_refl hZ ha).symm).trans inf_le_right
  have hL : D ≤ bSet.pair (bSet.pair I q) y ∈ᴮ L :=
    ((le_inf le_rfl hy').trans_eq (namedOmegaLabels_lookup_on targets i bSet.bv_refl hZ ha hy).symm).trans inf_le_right
  have hH : D ≤ bSet.pair I q ∈ᴮ H.liftedRelation A := by
    rw [H.liftedRelation_lookup]
    exact le_inf hHigh ha
  have hGood' := not_namedPrefixIncompatibilityUnion_of_modelScoreCells (Y := Y) H targets i hZ ha hObs hLab
    (namedOmegaLabels_is_func Z A Y lab targets hLab) ha' hy' hL hGood
    (fun j k => by
      let R := (D ⊓ (j ∈ᴮ I)) ⊓ (j =ᴮ (omegaOne : bSet B).func k)
      have hRD : R ≤ D := inf_le_left.trans inf_le_left
      exact ⟨namedOmegaEligibility_lookup_on targets k inf_le_right (hRD.trans hZ) (hRD.trans ha),
        namedOmegaLabels_lookup_on targets k inf_le_right (hRD.trans hZ) (hRD.trans ha) (hRD.trans hy)⟩)
  exact namedPrefixRule_success_when_high fallback hf (bSet.check_Ord PSet.aleph_one_Ord) hi
    hs hx ha hy ha' hy' hE hL hH hGood'

#print axioms namedOmegaStrictPredictor_is_function
#print axioms namedOmegaStrictPredictor_success_when_high
end A4CH

