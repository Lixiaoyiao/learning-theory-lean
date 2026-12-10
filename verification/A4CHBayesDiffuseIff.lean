import A4CHBayesPrefixGoodHigh
import A4CHPrefixRiskSuccess
import A4CHAtomicFibreSuccessBridge

/-! Exact success equivalence for the actual coherent Bayes prefix.
The two exceptions are separately the genuine bad-prefix test fibre
and the actual fallback-label match. -/

open Lattice A4Borel A4CodedNull A4SectionRisk
open scoped Flypitch bSet

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

set_option maxHeartbeats 1800000 in
theorem namedBayesPrefix_success_iff_high {G D : B} (d : ModelRiskCutNames B)
    {σ graph nulls : bSet B} {a0 : ℚ} {t : OmegaScoreIndex B → bSet B}
    {ρ : NamedProbabilityCutReading G (bSet.prod d.training d.testing) σ graph nulls}
    (P : NamedBayesScorePackage ρ d.obsGraph d.labelGraph t a0)
    (fallback : bSet B → bSet B) (i : OmegaScoreIndex B) (s x a y : bSet B)
    (hs : D ≤ s ∈ᴮ d.training) (hx : D ≤ x ∈ᴮ d.testing) (ha : D ≤ a ∈ᴮ d.obsCarrier)
    (hy : D ≤ y ∈ᴮ d.labelCarrier)
    (hObs : D ≤ bSet.is_func d.obsGraph) (hLab : D ≤ bSet.is_func d.labelGraph)
    (ha' : D ≤ atomicFibreObs d (t i) s x a) (hy' : D ≤ atomicFibreLabel d (t i) s x y)
    (hF : D ≤ ⨅ q : bSet B, (q ∈ᴮ modelDecisionDomain d) ⟹ (fallback q ∈ᴮ d.labelCarrier))
    (hf : ∀ u v, (u =ᴮ v) ≤ fallback u =ᴮ fallback v)
    (hWrong : D ≤ (y =ᴮ fallback (bSet.pair (bSet.pair s x) a))ᶜ)
    (hGood : D ≤ (bSet.pair s x ∈ᴮ namedBayesPrefixBad P i)ᶜ) :
    D ≤ biimp (successAtValue (namedBayesPrefixRule P fallback)
      d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier (t i) s x)
      (bSet.pair s x ∈ᴮ (P.score.layers i).support) := by
  let Z := bSet.prod d.training d.testing
  let I := (omegaOne : bSet B).func i
  let z := bSet.pair s x
  let q := bSet.pair z a
  let E := namedOmegaEligibility Z d.obsCarrier d.obsGraph t
  let L := namedOmegaLabels Z d.obsCarrier d.labelCarrier d.labelGraph t
  have hZ : D ≤ z ∈ᴮ Z := bSet.prod_mem hs hx
  have hi : D ≤ I ∈ᴮ (omegaOne : bSet B) := by
    change D ≤ (omegaOne : bSet B).func i ∈ᴮ omegaOne
    rw [omegaOne_checkedIndex_cover]
    exact le_iSup_of_le i bSet.bv_refl
  have hE : D ≤ bSet.pair I q ∈ᴮ E :=
    ((le_inf le_rfl ha').trans_eq (namedOmegaEligibility_lookup_on t i bSet.bv_refl hZ ha).symm).trans inf_le_right
  have hL : D ≤ bSet.pair (bSet.pair I q) y ∈ᴮ L :=
    ((le_inf le_rfl hy').trans_eq (namedOmegaLabels_lookup_on t i bSet.bv_refl hZ ha hy).symm).trans inf_le_right
  have hGood' := not_namedPrefixIncompatibilityUnion_of_modelScoreCells (Y := d.labelCarrier) P.score t i
    hZ ha hObs hLab (namedOmegaLabels_is_func Z _ _ _ t hLab) ha' hy' hL hGood
    (fun j k => by
      let R := (D ⊓ (j ∈ᴮ I)) ⊓ (j =ᴮ (omegaOne : bSet B).func k)
      have hRD : R ≤ D := inf_le_left.trans inf_le_left
      exact ⟨namedOmegaEligibility_lookup_on t k inf_le_right (hRD.trans hZ) (hRD.trans ha),
        namedOmegaLabels_lookup_on t k inf_le_right (hRD.trans hZ) (hRD.trans ha) (hRD.trans hy)⟩)
  have hh := namedPrefixRule_successAt_iff fallback (bSet.check_Ord PSet.aleph_one_Ord) hi
    hs hx ha hy hF hf (namedOmegaLabels_is_func Z _ _ _ t hLab) hObs hLab ha' hy' hE hL hWrong hGood'
  change D ≤ biimp (successAtValue (namedBayesPrefixRule P fallback)
      d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier (t i) s x)
      (bSet.pair I q ∈ᴮ P.score.liftedRelation d.obsCarrier) at hh
  have he : (bSet.pair I q ∈ᴮ P.score.liftedRelation d.obsCarrier) =
      (bSet.pair s x ∈ᴮ (P.score.layers i).support) ⊓ (a ∈ᴮ d.obsCarrier) := by
    exact P.score.liftedRelation_lookup _ _ _ _
  rw [he] at hh
  apply le_inf
  · rw [← deduction]
    exact ((le_inf (inf_le_left.trans (hh.trans biimp_mp)) inf_le_right).trans bv_imp_elim).trans inf_le_left
  · rw [← deduction]
    exact (le_inf (inf_le_left.trans (hh.trans biimp_mpr))
      (le_inf inf_le_right (inf_le_left.trans ha))).trans bv_imp_elim

#print axioms namedBayesPrefix_success_iff_high

end A4CH
