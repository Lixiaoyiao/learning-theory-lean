import A4CHNamedBayesRiskCut
import A4CHModelSectionScores
import A4CHNamedBayesTestFibre
import A4CHNamedGeneralFubini
import A4CHNamedProductReferenceProbability

/-! Extract the literal finite-prior grid comparison from the actual
admissibility and Borel product probability laws. -/

open A4Borel A4BooleanReal A4SectionRisk Lattice
open scoped bSet Flypitch Classical BigOperators

noncomputable section
namespace A4CH

variable {B Θ : Type} [NontrivialCompleteBooleanAlgebra B] [Fintype Θ]

private theorem generic_success_eq_model (d : ModelRiskCutNames B) (rule t s : bSet B) :
    (⊤ : B) ≤ genericSuccessSection rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s d.testing =ᴮ
      namedModelSuccessSection d rule t s := by
  apply namedEvent_eq_of_mem
  intro x
  rw [genericSuccessSection_mem,namedModelSuccessSection_mem]

set_option maxHeartbeats 2600000 in
/-- Build all test-first finite-prior score and grid data from the
literal admissibility clauses of the actual named rule. -/
theorem namedRuleBayesMesh_of_admissible {Γ : B} (d : ModelRiskCutNames B) (rule : bSet B)
    (t : Θ → bSet B) (π : RationalPrior Θ) (m : ℕ) (hm : 0 < m)
    {testNull jointGraph jointNull : bSet B}
    (train : NamedProbabilityCutReading Γ d.training d.trainComplete d.trainMeasure d.trainNull)
    (test : NamedProbabilityCutReading Γ d.testing d.testComplete d.testMeasure testNull)
    (joint : NamedProbabilityCutReading Γ (bSet.prod d.training d.testing)
      (namedProductBorel d.training d.testing d.trainComplete d.testComplete) jointGraph jointNull)
    (hRect : NamedRectangleProductLaw Γ d.trainComplete d.testComplete train.mass test.mass joint.mass)
    (hNull : Γ ≤ A4CodedNull.sigmaIdealClosureValue d.trainNull)
    (hNulls : Γ ≤ d.trainNull ⊆ᴮ d.trainComplete)
    (hR : d.reals = roundedCutCarrier B) (hLess : d.realRatLess = modelRealRationalLessGraph B)
    (hRat : ∀ q : ℚ, Γ ≤ rationalTag q ∈ᴮ d.rationals)
    (hProbFn : Γ ≤ bSet.is_function d.testComplete (roundedCutCarrier B) d.testMeasure)
    (hObs : Γ ≤ bSet.is_function (bSet.prod d.targets (bSet.prod d.training d.testing)) d.obsCarrier d.obsGraph)
    (hLab : Γ ≤ bSet.is_function (bSet.prod d.targets (bSet.prod d.training d.testing)) d.labelCarrier d.labelGraph)
    (hTar : ∀ i, Γ ≤ t i ∈ᴮ d.targets)
    (hBorel : ∀ p : BayesPattern Θ, Γ ≤
      namedBayesPattern (bSet.prod d.training d.testing) d.obsGraph d.labelGraph t p ∈ᴮ
        namedProductBorel d.training d.testing d.trainComplete d.testComplete)
    (hAd : Γ ≤ d.admissible rule) :
    Nonempty (NamedRuleBayesMesh Γ d rule t π (bayesPatternWeight π) train.mass m
      (fun p => joint.mass (namedBayesPattern (bSet.prod d.training d.testing) d.obsGraph d.labelGraph t p))) := by
  let S := d.training
  let X := d.testing
  let E (p : BayesPattern Θ) := namedBayesPattern (bSet.prod S X) d.obsGraph d.labelGraph t p
  have hFun : Γ ≤ bSet.is_func d.testMeasure := hProbFn.trans (inf_le_left.trans inf_le_left)
  have hsupp (i : Θ) := (le_inf (hAd.trans (inf_le_right.trans (iInf_le _ (t i)))) (hTar i)).trans bv_imp_elim
  have hScores (i : Θ) := exists_namedLearnerScore_of_admissibility d rule (t i) test train.finite.sigma hNulls
    hR hLess hFun hRat ((hsupp i).trans inf_le_left) ((hsupp i).trans inf_le_right)
  choose N hNi f hf using hScores
  let e := Fintype.equivFin Θ
  let R (n : ℕ) := if hn : n < Fintype.card Θ then N (e.symm ⟨n,hn⟩) else ∅
  let bad := namedIndexedUnion R
  have hEmpty : Γ ≤ (∅ : bSet B) ∈ᴮ d.trainNull :=
    (le_inf (le_inf le_rfl train.finite.empty_mem) train.finite.empty).trans
      (le_bihimp_iff.mp (train.null_iff ∅)).2
  have hRNull (n : ℕ) : Γ ≤ R n ∈ᴮ d.trainNull := by
    unfold R
    split_ifs with hn
    · exact hNi _
    · exact hEmpty
  have hBad : Γ ≤ bad ∈ᴮ d.trainNull := namedIndexedUnion_null R hNull hRNull
  have hBadMeas : Γ ≤ bad ∈ᴮ d.trainComplete := bSet.mem_of_mem_subset hNulls hBad
  have hBadZero : Γ ≤ train.mass bad =ᴮ checkedCut 0 :=
    (le_inf (le_inf le_rfl hBadMeas) hBad).trans (le_bihimp_iff.mp (train.null_iff bad)).1
  have hExclude (i : Θ) (s : bSet B) : (s ∈ᴮ bad)ᶜ ≤ (s ∈ᴮ N i)ᶜ := by
    apply compl_le_compl
    unfold bad
    rw [namedIndexedUnion_mem]
    refine le_iSup_of_le (e i).val ?_
    unfold R
    rw [dif_pos (e i).isLt]
    have he : (⟨(e i).val,(e i).isLt⟩ : Fin (Fintype.card Θ)) = e i := Fin.ext rfl
    rw [he, e.symm_apply_apply]
  have hLearn (i : Θ) (s : bSet B) : (Γ ⊓ (s ∈ᴮ S)) ⊓ (s ∈ᴮ bad)ᶜ ≤
      bSet.pair (namedModelSuccessSection d rule (t i) s) ((f i).value s) ∈ᴮ d.testMeasure :=
    (inf_le_inf_left _ (hExclude i s)).trans (hf i s)
  have hBayes (p : BayesPattern Θ) := namedProductBorel_section_integral train test joint hRect hFun (E p) (hBorel p)
  choose g hG using hBayes
  let score : Θ ⊕ BayesPattern Θ → NamedUnitTrainingScore Γ S d.trainComplete := Sum.elim f g
  refine ⟨⟨score,bad,hBad,hBadMeas,hBadZero,?_,?_,?_⟩⟩
  · intro i s
    rw [modelSuccessProbability_lookup]
    exact hLearn i s
  · intro s
    let Δ := (Γ ⊓ (s ∈ᴮ S)) ⊓ (s ∈ᴮ bad)ᶜ
    let P (i : Θ) := genericSuccessSection rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier (t i) s X
    have hΓ : Δ ≤ Γ := inf_le_left.trans inf_le_left
    have hS : Δ ≤ s ∈ᴮ S := inf_le_left.trans inf_le_right
    have hNs (i : Θ) : Δ ≤ namedModelSuccessSection d rule (t i) s ∈ᴮ d.testComplete :=
      bSet.mem_left_of_prod_mem (bSet.mem_of_mem_subset (hΓ.trans (hProbFn.trans inf_le_right)) (hLearn i s))
    have hPm (i : Θ) : Δ ≤ P i ∈ᴮ d.testComplete :=
      bSet.mem_congr (le_top.trans (bSet.bv_symm (generic_success_eq_model d rule (t i) s))) bSet.bv_refl (hNs i)
    have hP (i : Θ) : Δ ≤ bSet.pair (P i) (test.mass (P i)) ∈ᴮ d.testMeasure :=
      (le_inf hΓ (hPm i)).trans (test.lookup (P i))
    have hF (i : Θ) : Δ ≤ (f i).value s =ᴮ test.mass (P i) :=
      bSet.eq_of_is_func_of_eq (hΓ.trans hFun) (le_top.trans (bSet.bv_symm (generic_success_eq_model d rule (t i) s)))
        (hLearn i s) (hP i)
    have hPat (p : BayesPattern Θ) : Δ ≤ namedTestFibre X (E p) s ∈ᴮ d.testComplete :=
      inf_le_left.trans ((hG p).1 s)
    have hVal (p : BayesPattern Θ) : Δ ≤ (g p).value s =ᴮ test.mass (namedTestFibre X (E p) s) := by
      rw [(hG p).2.1 s]
      exact bSet.bv_refl
    have hRule : Δ ≤ ruleGraphValue rule S X d.obsCarrier d.labelCarrier := hΓ.trans (hAd.trans inf_le_left)
    have hB := namedFinitePrior_testFibre_le_Bayes π rule d.obsGraph d.labelGraph d.targets S X
      d.obsCarrier d.labelCarrier d.testComplete s t test.mass (test.finite.on hΓ) hRule
      (hΓ.trans hObs) (hΓ.trans hLab) hS (fun i => hΓ.trans (hTar i)) hPm hPat
    have hRC : Δ ≤ namedBayesFibreCut S X d.obsGraph d.labelGraph t s test.mass π =ᴮ
        finiteWeightedCut (bayesPatternWeight π) (fun p => (g p).value s) :=
      finiteWeightedCut_congr _ _ _ (fun p => bSet.bv_symm (hVal p))
    have hLC : Δ ≤ finiteWeightedCut π.mass (fun i => test.mass (P i)) =ᴮ
        finiteWeightedCut π.mass (fun i => (f i).value s) :=
      finiteWeightedCut_congr _ _ _ (fun i => bSet.bv_symm (hF i))
    exact bSet.bv_rw'' hRC (bSet.bv_rw'' hLC hB bSet.B_ext_subset_left) bSet.B_ext_subset_right
  · intro p
    exact bSet.bv_rw'' (hG p).2.2.2 (((g p).namedIntegral_grid_bounds train.finite train.one m hm).trans inf_le_left)
      bSet.B_ext_subset_right

#print axioms namedRuleBayesMesh_of_admissible

end A4CH
