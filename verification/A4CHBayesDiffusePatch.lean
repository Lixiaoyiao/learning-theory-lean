import A4CHBayesDiffuseIff
import A4CHDiffuseFallbackMeasure

/-! The two conull comparisons of the named diffuse predictor combine
into the literal completed test-section patch. -/

open Lattice A4Borel A4CodedNull A4SectionRisk
open scoped Flypitch bSet

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedBayesPrefix_testNull_patch {G D : B} (d : ModelRiskCutNames B)
    {σ graph jointNull : bSet B} {a0 : ℚ} {t : OmegaScoreIndex B → bSet B}
    {ρ : NamedProbabilityCutReading G (bSet.prod d.training d.testing) σ graph jointNull}
    (P : NamedBayesScorePackage ρ d.obsGraph d.labelGraph t a0)
    (fallback : bSet B → bSet B) (i : OmegaScoreIndex B) (s F N : bSet B)
    (hs : D ≤ s ∈ᴮ d.training) (ht : D ≤ t i ∈ᴮ d.targets)
    (hObs : D ≤ bSet.is_func' (bSet.prod d.targets (bSet.prod d.training d.testing)) d.obsCarrier d.obsGraph)
    (hLab : D ≤ bSet.is_func' (bSet.prod d.targets (bSet.prod d.training d.testing)) d.labelCarrier d.labelGraph)
    (hFallback : D ≤ ⨅ q : bSet B, (q ∈ᴮ modelDecisionDomain d) ⟹ (fallback q ∈ᴮ d.labelCarrier))
    (hf : ∀ q r, (q =ᴮ r) ≤ fallback q =ᴮ fallback r)
    (hN : D ≤ sigmaIdealClosureValue N) (hF : D ≤ F ∈ᴮ N)
    (hBad : D ≤ namedRelationSection d.testing (namedBayesPrefixBad P i) s ∈ᴮ N)
    (hWrong : D ≤ ⨅ (x : bSet B) (a : bSet B) (y : bSet B),
      (((((x ∈ᴮ d.testing) ⊓ (a ∈ᴮ d.obsCarrier)) ⊓ atomicFibreObs d (t i) s x a) ⊓
        atomicFibreLabel d (t i) s x y) ⊓ (x ∈ᴮ F)ᶜ) ⟹
        (y =ᴮ fallback (bSet.pair (bSet.pair s x) a))ᶜ) :
    D ≤ ⨆ E : bSet B, (E ∈ᴮ N) ⊓ namedAgreesOff
      (namedModelSuccessSection d (namedBayesPrefixRule P fallback) (t i) s)
      (namedRelationSection d.testing (P.score.layers i).support s) E := by
  let U := namedRelationSection d.testing (namedBayesPrefixBad P i) s
  let E := namedUnion₂ U F
  let rule := namedBayesPrefixRule P fallback
  let S := namedModelSuccessSection d rule (t i) s
  let H := namedRelationSection d.testing (P.score.layers i).support s
  apply le_iSup_of_le E
  apply le_inf (namedUnion₂_null hN hBad hF)
  apply le_iInf
  intro x
  rw [← deduction]
  let A := D ⊓ (x ∈ᴮ E)ᶜ
  let K := A ⊓ (x ∈ᴮ d.testing)
  have hA : K ≤ D := inf_le_left.trans inf_le_left
  have hx : K ≤ x ∈ᴮ d.testing := inf_le_right
  have hOut : K ≤ (x ∈ᴮ U)ᶜ ⊓ (x ∈ᴮ F)ᶜ := by
    rw [← compl_sup,← namedUnion₂_mem]
    exact inf_le_left.trans inf_le_right
  have hGood : K ≤ (bSet.pair s x ∈ᴮ namedBayesPrefixBad P i)ᶜ := by
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    have hU : K ⊓ (bSet.pair s x ∈ᴮ namedBayesPrefixBad P i) ≤ x ∈ᴮ U := by
      rw [namedRelationSection_mem]
      exact le_inf (inf_le_left.trans hx) inf_le_right
    exact (le_inf hU (inf_le_left.trans (hOut.trans inf_le_left))).trans_eq inf_compl_eq_bot
  let key := bSet.pair (t i) (bSet.pair s x)
  have hk := bSet.prod_mem (hA.trans ht) (bSet.prod_mem (hA.trans hs) hx)
  have selectLookup (Y graph : bSet B)
      (h : K ≤ bSet.is_func' (bSet.prod d.targets (bSet.prod d.training d.testing)) Y graph) :
      ∃ y : bSet B, K ≤ (y ∈ᴮ Y) ⊓ (bSet.pair key y ∈ᴮ graph) :=
    bSet.exists_convert ((le_inf ((h.trans inf_le_right).trans (iInf_le _ key)) hk).trans bv_imp_elim)
      (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_right)
  obtain ⟨a,ha⟩ := selectLookup _ _ (hA.trans hObs)
  obtain ⟨y,hy⟩ := selectLookup _ _ (hA.trans hLab)
  have hW := (le_inf (hA.trans (((hWrong.trans (iInf_le _ x)).trans (iInf_le _ a)).trans (iInf_le _ y)))
    (le_inf (le_inf (le_inf (le_inf hx (ha.trans inf_le_left)) (ha.trans inf_le_right))
      (hy.trans inf_le_right)) (hOut.trans inf_le_right))).trans bv_imp_elim
  have hI := namedBayesPrefix_success_iff_high d P fallback i s x a y (hA.trans hs) hx
    (ha.trans inf_le_left) (hy.trans inf_le_left) (hA.trans (hObs.trans inf_le_left))
    (hA.trans (hLab.trans inf_le_left)) (ha.trans inf_le_right) (hy.trans inf_le_right)
    (hA.trans hFallback) hf hW hGood
  change A ≤ biimp (x ∈ᴮ S) (x ∈ᴮ H)
  rw [show (x ∈ᴮ S) = _ from namedModelSuccessSection_mem ..,show (x ∈ᴮ H) = _ from namedRelationSection_mem ..]
  apply le_inf
  · rw [← deduction]
    have hK : A ⊓ ((x ∈ᴮ d.testing) ⊓ successAtValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier (t i) s x) ≤ K :=
      le_inf inf_le_left (inf_le_right.trans inf_le_left)
    exact le_inf (hK.trans hx) ((le_inf (hK.trans (hI.trans biimp_mp))
      (inf_le_right.trans inf_le_right)).trans bv_imp_elim)
  · rw [← deduction]
    have hK : A ⊓ ((x ∈ᴮ d.testing) ⊓ (bSet.pair s x ∈ᴮ (P.score.layers i).support)) ≤ K :=
      le_inf inf_le_left (inf_le_right.trans inf_le_left)
    exact le_inf (hK.trans hx) ((le_inf (hK.trans (hI.trans biimp_mpr))
      (inf_le_right.trans inf_le_right)).trans bv_imp_elim)

#print axioms namedBayesPrefix_testNull_patch
end A4CH
