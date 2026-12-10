import A4CHAtomicBayesRows
import A4CHAtomicFiberPackage
import A4CHAtomicNullTestFibre

/-! Same observed labels and two conflicting majorities on an atomic
row are already covered by the actual joint Bayes incompatibility
event. They consequently have test probability zero at that atom. -/

open Lattice A4Borel A4CodedNull A4SectionRisk
open scoped bSet Flypitch

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedAtomicBayesConflict_fibre_subset {Γ D : B} (d : ModelRiskCutNames B)
    {σ graph nulls : bSet B} {a0 : ℚ} {t : OmegaScoreIndex B → bSet B}
    {ρ : NamedProbabilityCutReading Γ (bSet.prod d.training d.testing) σ graph nulls}
    (P : NamedBayesScorePackage ρ d.obsGraph d.labelGraph t a0)
    (s a : bSet B) (i j : OmegaScoreIndex B)
    (hs : D ≤ s ∈ᴮ d.training) (hLab : D ≤ bSet.is_func d.labelGraph) :
    let H (i : OmegaScoreIndex B) := (P.score.layers i).support
    let R := namedAtomicBayesHighGraph d t H s a
    let L := namedAtomicFibreLabelGraph d t s
    D ≤ namedRelationSection d.testing (namedAtomicCompatibilityError d.testing omegaOne R L ((omegaOne : bSet B).func i)) ((omegaOne : bSet B).func j) ⊆ᴮ
      namedRelationSection d.testing (namedOmegaScoreBadRows P.score d.obsGraph d.labelGraph t i j) s := by
  let H (i : OmegaScoreIndex B) := (P.score.layers i).support
  let R := namedAtomicBayesHighGraph d t H s a
  let L := namedAtomicFibreLabelGraph d t s
  let Bad := namedOmegaScoreBadRows P.score d.obsGraph d.labelGraph t i j
  apply namedEvent_subset_of_mem
  intro x
  simp only [namedRelationSection_mem,namedAtomicCompatibilityError_pair]
  simp only [inf_iSup_eq']
  apply iSup_le
  intro y
  apply iSup_le
  intro z
  let A (k : OmegaScoreIndex B) := bSet.pair ((omegaOne : bSet B).func k) x ∈ᴮ R
  let C (k : OmegaScoreIndex B) (v : bSet B) := bSet.pair (bSet.pair ((omegaOne : bSet B).func k) x) v ∈ᴮ L
  let Δ := D ⊓ ((x ∈ᴮ d.testing) ⊓
    ((((omegaOne : bSet B).func j ∈ᴮ omegaOne) ⊓ (x ∈ᴮ d.testing)) ⊓ ((A i ⊓ A j) ⊓ ((C i y ⊓ C j z) ⊓ (y =ᴮ z)ᶜ))))
  change Δ ≤ _
  have hΓ : Δ ≤ D := inf_le_left
  have hx : Δ ≤ x ∈ᴮ d.testing := inf_le_right.trans inf_le_left
  have hHigh (k : OmegaScoreIndex B) (hk : Δ ≤ A k) :
      Δ ≤ (bSet.pair s x ∈ᴮ H k) ⊓ atomicFibreObs d (t k) s x a :=
    (hk.trans_eq (namedAtomicBayesHighGraph_lookup d t H s a x k)).trans inf_le_right
  have hD : Δ ≤ ((A i ⊓ A j) ⊓ ((C i y ⊓ C j z) ⊓ (y =ᴮ z)ᶜ)) :=
    inf_le_right.trans (inf_le_right.trans inf_le_right)
  have hHi := hHigh i (hD.trans (inf_le_left.trans inf_le_left))
  have hHj := hHigh j (hD.trans (inf_le_left.trans inf_le_right))
  have hRy : Δ ≤ atomicFibreLabel d (t i) s x y :=
    ((hD.trans (inf_le_right.trans (inf_le_left.trans inf_le_left))).trans_eq
      (namedAtomicFibreLabelGraph_lookup d t s x y i)).trans inf_le_right
  have hRz : Δ ≤ atomicFibreLabel d (t j) s x z :=
    ((hD.trans (inf_le_right.trans (inf_le_left.trans inf_le_right))).trans_eq
      (namedAtomicFibreLabelGraph_lookup d t s x z j)).trans inf_le_right
  have hO : Δ ≤ graphAgreementValue d.obsGraph (t i) (t j) (bSet.pair s x) :=
    le_iSup_of_le a (le_inf (hHi.trans inf_le_right) (hHj.trans inf_le_right))
  have hNC : Δ ≤ (graphAgreementValue d.labelGraph (t i) (t j) (bSet.pair s x))ᶜ := by
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    have hEq := graphAgreementValue_eq_second_lookup (k := t j) (hΓ.trans hLab) hRy
    rw [hEq]
    have hDiff : Δ ⊓ atomicFibreLabel d (t j) s x y ≤ y =ᴮ z :=
      bSet.eq_of_is_func_of_eq (inf_le_left.trans (hΓ.trans hLab)) bSet.bv_refl inf_le_right (inf_le_left.trans hRz)
    exact (le_inf hDiff (inf_le_left.trans (hD.trans (inf_le_right.trans inf_le_right)))).trans_eq inf_compl_eq_bot
  have hCell : Δ ≤ bSet.pair s x ∈ᴮ namedModelScorePairCell (bSet.prod d.training d.testing) d.obsGraph d.labelGraph (t i) (t j) true := by
    simp only [namedModelScorePairCell_mem,if_true]
    exact le_inf (bSet.prod_mem (hΓ.trans hs) hx) (le_inf hO hNC)
  have hb : Δ ≤ bSet.pair s x ∈ᴮ Bad := by
    unfold Bad namedOmegaScoreBadRows
    rw [namedScorePairFailure_mem]
    exact (le_inf hCell (le_inf (hHi.trans inf_le_left) (hHj.trans inf_le_left))).trans le_sup_right
  exact le_inf hx hb

/-- The local compatibility clause consumed by the selected atomic
predictor follows from the Bayes package and the actual rectangle law. -/
theorem namedAtomicBayesConflict_fibre_null {Γ : B} (d : ModelRiskCutNames B)
    {σ graph nulls testNull : bSet B} {a0 : ℚ} {t : OmegaScoreIndex B → bSet B}
    (μ : NamedProbabilityCutReading Γ d.training d.trainComplete d.trainMeasure d.trainNull)
    (ν : NamedProbabilityCutReading Γ d.testing d.testComplete d.testMeasure testNull)
    (ρ : NamedProbabilityCutReading Γ (bSet.prod d.training d.testing) σ graph nulls)
    (P : NamedBayesScorePackage ρ d.obsGraph d.labelGraph t a0)
    (s a : bSet B) (i j : OmegaScoreIndex B)
    (hs : Γ ≤ s ∈ᴮ d.training) (hLab : Γ ≤ bSet.is_func d.labelGraph)
    (hRect : NamedRectangleProductLaw Γ d.trainComplete d.testComplete μ.mass ν.mass ρ.mass)
    (hPoint : Γ ≤ ({s} : bSet B) ∈ᴮ d.trainComplete)
    (hAtom : Γ ≤ (({s} : bSet B) ∈ᴮ d.trainNull)ᶜ)
    (hNulls : Γ ≤ nulls ⊆ᴮ σ) (hIdeal : Γ ≤ sigmaIdealClosureValue testNull)
    (hFibre : Γ ≤ namedRelationSection d.testing (namedOmegaScoreBadRows P.score d.obsGraph d.labelGraph t i j) s ∈ᴮ d.testComplete)
    (hMeasRect : Γ ≤ bSet.prod ({s} : bSet B)
      (namedRelationSection d.testing (namedOmegaScoreBadRows P.score d.obsGraph d.labelGraph t i j) s) ∈ᴮ σ) :
    let R := namedAtomicBayesHighGraph d t (fun i => (P.score.layers i).support) s a
    let L := namedAtomicFibreLabelGraph d t s
    Γ ≤ namedRelationSection d.testing (namedAtomicCompatibilityError d.testing omegaOne R L ((omegaOne : bSet B).func i)) ((omegaOne : bSet B).func j) ∈ᴮ testNull := by
  let E := namedOmegaScoreBadRows P.score d.obsGraph d.labelGraph t i j
  let F := namedRelationSection d.testing E s
  have hE : Γ ≤ E ∈ᴮ nulls := P.pairNull i j
  have hF : Γ ≤ F ∈ᴮ testNull := namedJointNull_testFibre_null_at_atom μ ν ρ hRect s E hPoint hAtom
    (bSet.mem_of_mem_subset hNulls hE) hE hFibre hMeasRect
  have hSub := namedAtomicBayesConflict_fibre_subset d P s a i j hs hLab
  exact (le_inf (((hIdeal.trans inf_le_left).trans (iInf_le _ F)).trans (iInf_le _ _))
    (le_inf hF hSub)).trans bv_imp_elim

#print axioms namedAtomicBayesConflict_fibre_null
end A4CH
