import A4CHNamedScoreCoherence
import A4CHInternalEnumeration

/-! Assemble actual ordinal-indexed high-score tables. Canonical checked
indices are disjoint, and every mixed name for an index is locally equal
to one canonical name, so the table's sections have well-defined exact
lookups without imposing pointwise equality of unrelated named sets. -/

open Lattice A4Borel
open scoped bSet Flypitch Classical Cardinal

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- Table of named sets with actual singleton/product rows. -/
def namedSetTable {I : Type} (key : I → bSet B) (row : I → bSet B) : bSet B :=
  namedIndexedUnion (fun i => bSet.prod ({key i} : bSet B) (row i))

theorem namedSetTable_pair {I : Type} (key : I → bSet B) (row : I → bSet B) (a z : bSet B) :
    (bSet.pair a z ∈ᴮ namedSetTable key row) = ⨆ i : I, (a =ᴮ key i) ⊓ (z ∈ᴮ row i) := by
  rw [namedSetTable,namedIndexedUnion_mem]
  apply iSup_congr
  intro i
  apply le_antisymm
  · exact le_inf (bSet.eq_mem_singleton (bSet.mem_left_of_prod_mem le_rfl)) (bSet.mem_right_of_prod_mem le_rfl)
  · exact bSet.prod_mem (bSet.mem_singleton_of_eq (bSet.bv_symm inf_le_left)) inf_le_right

theorem namedSetTable_pair_at_key {I : Type} (key : I → bSet B) (row : I → bSet B)
    (hSep : ∀ i j, i ≠ j → (key i =ᴮ key j) = ⊥) (i : I) (z : bSet B) :
    (bSet.pair (key i) z ∈ᴮ namedSetTable key row) = (z ∈ᴮ row i) := by
  rw [namedSetTable_pair]
  apply le_antisymm (iSup_le fun j => ?_) (le_iSup_of_le i (le_inf bSet.bv_refl le_rfl))
  by_cases h : i = j
  · subst j
    exact inf_le_right
  · rw [hSep i j h,bot_inf_eq]
    exact bot_le

/-- The canonical names below checked ω₁ remain separated in the model. -/
theorem omegaOne_checkedIndex_sep (i j : (omegaOne : bSet B).type) (hne : i ≠ j) :
    ((omegaOne : bSet B).func i =ᴮ (omegaOne : bSet B).func j) = ⊥ := by
  simp only [omegaOne,bSet.check_func]
  apply bSet.check_bv_eq_bot_of_not_equiv
  apply PSet.ordinalMk_inj (Cardinal.aleph 1).ord
  exact fun h => hne ((cast_inj (bSet.check_type' (𝔹 := B) (x := PSet.aleph_one))).mp h)

/-- Every name in ω₁ is locally a canonical checked ordinal index. -/
theorem omegaOne_checkedIndex_cover (a : bSet B) :
    (a ∈ᴮ (omegaOne : bSet B)) = ⨆ i : (omegaOne : bSet B).type, a =ᴮ (omegaOne : bSet B).func i := by
  rw [bSet.mem_unfold]
  exact iSup_congr (fun i => by rw [bSet.check_bval_top,top_inf_eq])

/-- Use actual checked ω₁ rows to package a named family of measurable
sets into a single relation suitable for the prefix rule. -/
def namedOmegaScoreTable (row : (omegaOne : bSet B).type → bSet B) : bSet B :=
  namedSetTable (omegaOne : bSet B).func row

theorem namedOmegaScoreTable_lookup (row : (omegaOne : bSet B).type → bSet B)
    (i : (omegaOne : bSet B).type) (z : bSet B) :
    (bSet.pair ((omegaOne : bSet B).func i) z ∈ᴮ namedOmegaScoreTable row) = (z ∈ᴮ row i) :=
  namedSetTable_pair_at_key _ row omegaOne_checkedIndex_sep i z

theorem namedOmegaScoreTable_lookup_on {D : B} (row : (omegaOne : bSet B).type → bSet B)
    (a : bSet B) (i : (omegaOne : bSet B).type) (z : bSet B)
    (ha : D ≤ a =ᴮ (omegaOne : bSet B).func i) :
    D ⊓ (bSet.pair a z ∈ᴮ namedOmegaScoreTable row) = D ⊓ (z ∈ᴮ row i) := by
  rw [← namedOmegaScoreTable_lookup row i]
  apply le_antisymm
  · exact le_inf inf_le_left
      (bSet.mem_congr (bSet.pair_congr (inf_le_left.trans ha) bSet.bv_refl) bSet.bv_refl inf_le_right)
  · exact le_inf inf_le_left
      (bSet.mem_congr (bSet.pair_congr (bSet.bv_symm (inf_le_left.trans ha)) bSet.bv_refl)
        bSet.bv_refl inf_le_right)

private theorem namedOmegaScoreTable_section_eq {G : B} {X σ a : bSet B}
    (row : (omegaOne : bSet B).type → bSet B)
    (hS : G ≤ sigmaFamilyValue X σ) (hRow : ∀ i, G ≤ row i ∈ᴮ σ)
    (i : (omegaOne : bSet B).type) (ha : G ≤ a =ᴮ (omegaOne : bSet B).func i) :
    G ≤ namedRelationSection X (namedOmegaScoreTable row) a =ᴮ row i := by
  apply namedEvent_eq_of_mem
  intro z
  rw [namedRelationSection_mem,← inf_assoc,inf_right_comm G (z ∈ᴮ X)]
  have he := namedOmegaScoreTable_lookup_on row a i z ha
  rw [he]
  have hx : G ⊓ (z ∈ᴮ row i) ≤ z ∈ᴮ X :=
    bSet.mem_of_mem_subset (inf_le_left.trans (sigmaEvent_subset hS (hRow i))) inf_le_right
  exact inf_eq_left.mpr hx

/-- Even a mixed ordinal name has a measurable section of the assembled
high-score table, under the condition where it is a valid index. -/
theorem namedOmegaScoreTable_section_measurable {G : B} {X σ : bSet B}
    (row : (omegaOne : bSet B).type → bSet B)
    (hS : G ≤ sigmaFamilyValue X σ) (hRow : ∀ i, G ≤ row i ∈ᴮ σ) (a : bSet B) :
    G ⊓ (a ∈ᴮ (omegaOne : bSet B)) ≤ namedRelationSection X (namedOmegaScoreTable row) a ∈ᴮ σ := by
  rw [omegaOne_checkedIndex_cover,inf_iSup_eq']
  apply iSup_le
  intro i
  let D : B := G ⊓ (a =ᴮ (omegaOne : bSet B).func i)
  have he := namedOmegaScoreTable_section_eq row (inf_le_left.trans hS)
    (fun k => inf_le_left.trans (hRow k)) i (show D ≤ a =ᴮ (omegaOne : bSet B).func i from inf_le_right)
  exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl (inf_le_left.trans (hRow i))

/-- A simultaneous table of the strict high-score sections, with exact
rational mass bounds and coherence inherited from its selected rows. -/
structure NamedOmegaStrictScores (G : B) (X σ : bSet B)
    (charge : (omegaOne : bSet B).type → bSet B → bSet B) (law : bSet B → bSet B) (θ : ℚ) where
  layers : ∀ i, NamedStrictScoreLayers G X σ (charge i) law θ

namespace NamedOmegaStrictScores

def relation {G : B} {X σ : bSet B} {charge : (omegaOne : bSet B).type → bSet B → bSet B}
    {law : bSet B → bSet B} {θ : ℚ} (H : NamedOmegaStrictScores G X σ charge law θ) : bSet B :=
  namedOmegaScoreTable (fun i => (H.layers i).support)

theorem relation_lookup {G : B} {X σ : bSet B} {charge : (omegaOne : bSet B).type → bSet B → bSet B}
    {law : bSet B → bSet B} {θ : ℚ} (H : NamedOmegaStrictScores G X σ charge law θ)
    (i : (omegaOne : bSet B).type) (z : bSet B) :
    (bSet.pair ((omegaOne : bSet B).func i) z ∈ᴮ H.relation) = (z ∈ᴮ (H.layers i).support) :=
  namedOmegaScoreTable_lookup _ i z

theorem section_measurable {G : B} {X σ : bSet B}
    {charge : (omegaOne : bSet B).type → bSet B → bSet B} {law : bSet B → bSet B} {θ : ℚ}
    (H : NamedOmegaStrictScores G X σ charge law θ) (hS : G ≤ sigmaFamilyValue X σ) (a : bSet B) :
    G ⊓ (a ∈ᴮ (omegaOne : bSet B)) ≤ namedRelationSection X H.relation a ∈ᴮ σ :=
  namedOmegaScoreTable_section_measurable _ hS (fun i => (H.layers i).support_measurable hS) a

/-- Forget the observed transcript component when looking up a support
on the enlarged decision graph's key space. -/
def liftedRelation {G : B} {X σ : bSet B} {charge : (omegaOne : bSet B).type → bSet B → bSet B}
    {law : bSet B → bSet B} {θ : ℚ} (H : NamedOmegaStrictScores G X σ charge law θ) (A : bSet B) : bSet B :=
  namedOmegaScoreTable (fun i => bSet.prod (H.layers i).support A)

theorem liftedRelation_lookup {G : B} {X σ : bSet B}
    {charge : (omegaOne : bSet B).type → bSet B → bSet B} {law : bSet B → bSet B} {θ : ℚ}
    (H : NamedOmegaStrictScores G X σ charge law θ) (A : bSet B)
    (i : (omegaOne : bSet B).type) (z a : bSet B) :
    (bSet.pair ((omegaOne : bSet B).func i) (bSet.pair z a) ∈ᴮ H.liftedRelation A) =
      (z ∈ᴮ (H.layers i).support) ⊓ (a ∈ᴮ A) := by
  rw [liftedRelation,namedOmegaScoreTable_lookup]
  exact le_antisymm (le_inf (bSet.mem_left_of_prod_mem le_rfl) (bSet.mem_right_of_prod_mem le_rfl))
    (bSet.prod_mem inf_le_left inf_le_right)

end NamedOmegaStrictScores

theorem exists_namedOmegaStrictScores {G : B} {X σ : bSet B}
    (charge : (omegaOne : bSet B).type → bSet B → bSet B) (law : bSet B → bSet B) (θ : ℚ)
    (hS : G ≤ sigmaFamilyValue X σ) (hC : ∀ i, NamedCountablyAdditiveCutCharge G σ (charge i))
    (hL : NamedCountablyAdditiveCutCharge G σ law) (hθ : 0 < θ) (hθ₁ : θ < 1) :
    Nonempty (NamedOmegaStrictScores G X σ charge law θ) :=
  ⟨⟨fun i => Classical.choice (exists_named_strict_score_layers (charge i) law θ hS (hC i) hL hθ hθ₁)⟩⟩

#print axioms exists_namedOmegaStrictScores
#print axioms namedOmegaScoreTable_section_measurable
#print axioms NamedOmegaStrictScores.liftedRelation_lookup
end A4CH

