import A4CHNamedOmegaStrictPredictor
import A4CHNamedBayesTestFibre
import A4CHAtomicSuccessSection

/-! High-score coverage transfers to actual test sections for total
typed observation and label graphs, using the common prefix exception. -/

open Lattice A4SectionRisk
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedOmegaStrictPredictor_success_at_of_typed_graphs {G D : B}
    {S X σ T A Y obs lab s x : bSet B}
    {charge : (omegaOne : bSet B).type → bSet B → bSet B} {law : bSet B → bSet B} {θ : ℚ}
    (H : NamedOmegaStrictScores G (bSet.prod S X) σ charge law θ)
    (targets : (omegaOne : bSet B).type → bSet B) (i : (omegaOne : bSet B).type)
    (fallback : bSet B → bSet B) (hf : ∀ q r, (q =ᴮ r) ≤ fallback q =ᴮ fallback r)
    (hs : D ≤ s ∈ᴮ S) (hx : D ≤ x ∈ᴮ X) (ht : D ≤ targets i ∈ᴮ T)
    (hObs : D ≤ bSet.is_func' (bSet.prod T (bSet.prod S X)) A obs)
    (hLab : D ≤ bSet.is_func' (bSet.prod T (bSet.prod S X)) Y lab)
    (hHigh : D ≤ bSet.pair s x ∈ᴮ (H.layers i).support)
    (hGood : D ≤ (bSet.pair s x ∈ᴮ namedBadUnion (bSet.prod S X) ((omegaOne : bSet B).func i)
      (namedOmegaScoreTable (namedOmegaScoreBadRows H obs lab targets i)))ᶜ) :
    D ≤ successAtValue (namedOmegaStrictPredictor H A Y obs lab targets fallback)
      obs lab A Y (targets i) s x := by
  let key := bSet.pair (targets i) (bSet.pair s x)
  have hk := bSet.prod_mem ht (bSet.prod_mem hs hx)
  have hAt (U g : bSet B) (h : D ≤ bSet.is_func' (bSet.prod T (bSet.prod S X)) U g) :
      ∃ y : bSet B, D ≤ (y ∈ᴮ U) ⊓ (bSet.pair key y ∈ᴮ g) :=
    bSet.exists_convert
      ((le_inf ((h.trans inf_le_right).trans (iInf_le _ key)) hk).trans bv_imp_elim)
      (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_right)
  obtain ⟨a,ha⟩ := hAt A obs hObs
  obtain ⟨y,hy⟩ := hAt Y lab hLab
  exact namedOmegaStrictPredictor_success_when_high H targets i fallback hf hs hx
    (ha.trans inf_le_left) (hy.trans inf_le_left) (hObs.trans inf_le_left) (hLab.trans inf_le_left)
    (ha.trans inf_le_right) (hy.trans inf_le_right) hHigh hGood

/-- The fibre of the measurable high event outside its joint null
exception is a subset of the actual named successful-test section. -/
theorem namedOmegaStrictPredictor_high_good_fibre_subset_success {G D : B}
    {S X σ T A Y obs lab s : bSet B}
    {charge : (omegaOne : bSet B).type → bSet B → bSet B} {law : bSet B → bSet B} {θ : ℚ}
    (H : NamedOmegaStrictScores G (bSet.prod S X) σ charge law θ)
    (targets : (omegaOne : bSet B).type → bSet B) (i : (omegaOne : bSet B).type)
    (fallback : bSet B → bSet B) (hf : ∀ q r, (q =ᴮ r) ≤ fallback q =ᴮ fallback r)
    (hs : D ≤ s ∈ᴮ S) (ht : D ≤ targets i ∈ᴮ T)
    (hObs : D ≤ bSet.is_func' (bSet.prod T (bSet.prod S X)) A obs)
    (hLab : D ≤ bSet.is_func' (bSet.prod T (bSet.prod S X)) Y lab) :
    D ≤ namedTestFibre X (namedRelativeComplement (H.layers i).support
      (namedBadUnion (bSet.prod S X) ((omegaOne : bSet B).func i)
        (namedOmegaScoreTable (namedOmegaScoreBadRows H obs lab targets i)))) s ⊆ᴮ
      genericSuccessSection (namedOmegaStrictPredictor H A Y obs lab targets fallback) obs lab A Y (targets i) s X := by
  apply namedEvent_subset_of_mem
  intro x
  rw [namedTestFibre_mem,namedRelativeComplement_mem,genericSuccessSection_mem]
  exact le_inf (inf_le_right.trans inf_le_left) (namedOmegaStrictPredictor_success_at_of_typed_graphs
    H targets i fallback hf (inf_le_left.trans hs) (inf_le_right.trans inf_le_left) (inf_le_left.trans ht)
    (inf_le_left.trans hObs) (inf_le_left.trans hLab)
    (inf_le_right.trans (inf_le_right.trans inf_le_left))
    (inf_le_right.trans (inf_le_right.trans inf_le_right)))

#print axioms namedOmegaStrictPredictor_success_at_of_typed_graphs
#print axioms namedOmegaStrictPredictor_high_good_fibre_subset_success
end A4CH

