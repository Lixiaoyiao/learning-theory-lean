import A4CHNamedPrefixScoreBridge
import A4CHNamedPolicyChargeCompatibility

/-! Agreement/conflict cells of the genuine observation and label
graphs supply the exact local Boolean comparisons for the prefix rule. -/

open Lattice A4Borel A4BooleanReal A4CodedNull
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def namedModelScorePairCell (Z obs lab h k : bSet B) (conflict : Bool) : bSet B :=
  namedEventIntersection (graphAgreementEvent Z obs h k)
    (if conflict then namedRelativeComplement Z (graphAgreementEvent Z lab h k) else graphAgreementEvent Z lab h k)

theorem namedModelScorePairCell_mem (Z obs lab h k z : bSet B) (conflict : Bool) :
    (z ∈ᴮ namedModelScorePairCell Z obs lab h k conflict) =
      (z ∈ᴮ Z) ⊓ (graphAgreementValue obs h k z ⊓
        (if conflict then (graphAgreementValue lab h k z)ᶜ else graphAgreementValue lab h k z)) := by
  cases conflict
  · simp only [namedModelScorePairCell, Bool.false_eq_true, if_false,namedEventIntersection_mem,
      graphAgreementEvent_mem]
    ac_rfl
  · simp only [namedModelScorePairCell, if_true,namedEventIntersection_mem,namedRelativeComplement_mem,
      graphAgreementEvent_mem]
    have he (a b : B) : a ⊓ (a ⊓ b)ᶜ = a ⊓ bᶜ := by
      rw [compl_inf,inf_sup_left,inf_compl_eq_bot,bot_sup_eq]
    rw [he]
    ac_rfl

theorem namedModelScorePairCell_sigma {G : B} {Z σ obs lab h k : bSet B}
    (conflict : Bool) (hS : G ≤ sigmaFamilyValue Z σ)
    (hO : G ≤ graphAgreementEvent Z obs h k ∈ᴮ σ)
    (hL : G ≤ graphAgreementEvent Z lab h k ∈ᴮ σ) :
    G ≤ namedModelScorePairCell Z obs lab h k conflict ∈ᴮ σ := by
  unfold namedModelScorePairCell
  cases conflict
  · exact namedEventIntersection_sigma hS hO hL
  · exact namedEventIntersection_sigma hS hO (namedRelativeComplement_sigma hS hL)

theorem namedAgreementOn_of_subset_modelScorePairCell {G : B} {Z obs lab h k U : bSet B} {conflict : Bool}
    (hSub : G ≤ U ⊆ᴮ namedModelScorePairCell Z obs lab h k conflict) :
    G ≤ namedAgreementOn obs lab U h k conflict := by
  unfold namedAgreementOn
  apply le_iInf
  intro z
  rw [← deduction]
  have he := bSet.mem_of_mem_subset (inf_le_left.trans hSub)
    (inf_le_right : G ⊓ (z ∈ᴮ U) ≤ z ∈ᴮ U)
  rw [namedModelScorePairCell_mem] at he
  exact he.trans inf_le_right

/-- A genuine first graph lookup reduces agreement to the corresponding
second graph lookup on all Boolean bands. -/
theorem graphAgreementValue_eq_second_lookup {G : B} {g h k z y : bSet B}
    (hF : G ≤ bSet.is_func g) (hy : G ≤ bSet.pair (bSet.pair h z) y ∈ᴮ g) :
    G ⊓ graphAgreementValue g h k z = G ⊓ (bSet.pair (bSet.pair k z) y ∈ᴮ g) := by
  unfold graphAgreementValue
  apply le_antisymm
  · apply le_inf inf_le_left
    rw [inf_iSup_eq']
    apply iSup_le
    intro v
    have he : G ⊓ ((bSet.pair (bSet.pair h z) v ∈ᴮ g) ⊓ (bSet.pair (bSet.pair k z) v ∈ᴮ g)) ≤
        v =ᴮ y :=
      bSet.eq_of_is_func_of_eq (inf_le_left.trans hF) bSet.bv_refl (inf_le_right.trans inf_le_left)
        (inf_le_left.trans hy)
    exact bSet.mem_congr (bSet.pair_congr bSet.bv_refl he) bSet.bv_refl (inf_le_right.trans inf_le_right)
  · exact le_inf inf_le_left (le_iSup_of_le y (le_inf (inf_le_left.trans hy) inf_le_right))

private theorem context_inf_eq {G a b c d : B} (h₁ : G ⊓ a = G ⊓ c) (h₂ : G ⊓ b = G ⊓ d) :
    G ⊓ (a ⊓ b) = G ⊓ (c ⊓ d) := by
  calc
    _ = (G ⊓ a) ⊓ (G ⊓ b) := by ac_rfl
    _ = (G ⊓ c) ⊓ (G ⊓ d) := by rw [h₁,h₂]
    _ = _ := by ac_rfl

private theorem context_not_eq {G a b : B} (h : G ⊓ a = G ⊓ b) :
    G ⊓ aᶜ = G ⊓ bᶜ := by
  have he (x : B) : G ⊓ (G ⊓ x)ᶜ = G ⊓ xᶜ := by
    rw [compl_inf,inf_sup_left,inf_compl_eq_bot,bot_sup_eq]
  rw [← he a,← he b,h]

/-- The actual model label and observation graph lookups instantiate the
pair exception equality for the prefix predictor. -/
theorem prefixIncompatibility_eq_modelScorePairFailure_on {G : B}
    {Z obs lab h k E H L i j q z a y H₁ H₂ : bSet B}
    (hZ : G ≤ z ∈ᴮ Z) (hObs : G ≤ bSet.is_func obs) (hLab : G ≤ bSet.is_func lab)
    (ha : G ≤ bSet.pair (bSet.pair h z) a ∈ᴮ obs)
    (hy : G ≤ bSet.pair (bSet.pair h z) y ∈ᴮ lab)
    (hEligible : G ⊓ (bSet.pair j q ∈ᴮ E) = G ⊓ (bSet.pair (bSet.pair k z) a ∈ᴮ obs))
    (hLabel : G ⊓ (bSet.pair (bSet.pair j q) y ∈ᴮ L) = G ⊓ (bSet.pair (bSet.pair k z) y ∈ᴮ lab))
    (h₁ : G ⊓ (bSet.pair i q ∈ᴮ H) = G ⊓ (z ∈ᴮ H₁))
    (h₂ : G ⊓ (bSet.pair j q ∈ᴮ H) = G ⊓ (z ∈ᴮ H₂)) :
    G ⊓ (prefixScorePairCompatible E H L i j q y)ᶜ =
      G ⊓ (z ∈ᴮ namedScorePairFailure (namedModelScorePairCell Z obs lab h k false)
        (namedModelScorePairCell Z obs lab h k true) H₁ H₂) := by
  have hO := hEligible.trans (graphAgreementValue_eq_second_lookup hObs ha).symm
  have hL := hLabel.trans (graphAgreementValue_eq_second_lookup hLab hy).symm
  have hAnchor (x : B) : G ⊓ ((z ∈ᴮ Z) ⊓ x) = G ⊓ x := by
    rw [← inf_assoc,inf_eq_left.mpr hZ]
  apply prefixIncompatibility_eq_namedScorePairFailure_on _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ h₁ h₂
  · rw [namedModelScorePairCell_mem]
    simp only [Bool.false_eq_true,if_false,hAnchor]
    exact context_inf_eq hO hL
  · rw [namedModelScorePairCell_mem]
    simp only [if_true,hAnchor]
    exact context_inf_eq hO (context_not_eq hL)

/-- Actual pair-exception rows on the base training/test space. -/
def namedOmegaScoreBadRows {G : B} {Z σ : bSet B}
    {charge : (omegaOne : bSet B).type → bSet B → bSet B} {law : bSet B → bSet B} {θ : ℚ}
    (H : NamedOmegaStrictScores G Z σ charge law θ) (obs lab : bSet B)
    (targets : (omegaOne : bSet B).type → bSet B) (i j : (omegaOne : bSet B).type) : bSet B :=
  namedScorePairFailure (namedModelScorePairCell Z obs lab (targets i) (targets j) false)
    (namedModelScorePairCell Z obs lab (targets i) (targets j) true)
    (H.layers i).support (H.layers j).support

theorem namedOmegaScoreBadRows_null {G : B} {Z σ obs lab graph nulls : bSet B}
    {charge : (omegaOne : bSet B).type → bSet B → bSet B} {θ : ℚ}
    (L : NamedProbabilityCutReading G Z σ graph nulls)
    (H : NamedOmegaStrictScores G Z σ charge L.mass θ)
    (targets : (omegaOne : bSet B).type → bSet B) (i j : (omegaOne : bSet B).type)
    (hC : ∀ k, NamedBoundedCutCharge G σ (charge k)) (hθ : 1/2 ≤ θ) (hθ₁ : θ < 1)
    (hO : G ≤ graphAgreementEvent Z obs (targets i) (targets j) ∈ᴮ σ)
    (hL : G ≤ graphAgreementEvent Z lab (targets i) (targets j) ∈ᴮ σ)
    (hAgree : ∀ U : bSet B, (G ⊓ (U ∈ᴮ σ)) ⊓ namedAgreementOn obs lab U (targets i) (targets j) false ≤
      charge i U =ᴮ charge j U)
    (hBudget : ∀ U : bSet B, (G ⊓ (U ∈ᴮ σ)) ⊓ namedAgreementOn obs lab U (targets i) (targets j) true ≤
      addCut (charge i U) (charge j U) ⊆ᴮ L.mass U) :
    G ≤ namedOmegaScoreBadRows H obs lab targets i j ∈ᴮ σ ∧
      G ≤ namedOmegaScoreBadRows H obs lab targets i j ∈ᴮ nulls := by
  exact namedScorePairFailure_null L (H.layers i) (H.layers j) (hC i) (hC j) hθ hθ₁
    (namedModelScorePairCell_sigma false L.finite.sigma hO hL)
    (namedModelScorePairCell_sigma true L.finite.sigma hO hL)
    (fun U hU hCell => (le_inf (le_inf le_rfl hU) (namedAgreementOn_of_subset_modelScorePairCell hCell)).trans
      (hAgree U))
    (fun U hU hCell => (le_inf (le_inf le_rfl hU) (namedAgreementOn_of_subset_modelScorePairCell hCell)).trans
      (hBudget U))

/-- The common-space prefix exception for an actual checked target is
a single named reference-law null set. -/
theorem namedOmegaScoreBadPrefix_null {G : B} {Z σ obs lab graph nulls : bSet B}
    {charge : (omegaOne : bSet B).type → bSet B → bSet B} {θ : ℚ}
    (L : NamedProbabilityCutReading G Z σ graph nulls)
    (H : NamedOmegaStrictScores G Z σ charge L.mass θ)
    (targets : (omegaOne : bSet B).type → bSet B) (i : (omegaOne : bSet B).type)
    (hC : ∀ k, NamedBoundedCutCharge G σ (charge k)) (hθ : 1/2 ≤ θ) (hθ₁ : θ < 1)
    (hIdeal : G ≤ sigmaIdealClosureValue nulls)
    (hO : ∀ j, G ≤ graphAgreementEvent Z obs (targets i) (targets j) ∈ᴮ σ)
    (hL : ∀ j, G ≤ graphAgreementEvent Z lab (targets i) (targets j) ∈ᴮ σ)
    (hAgree : ∀ j (U : bSet B), (G ⊓ (U ∈ᴮ σ)) ⊓ namedAgreementOn obs lab U (targets i) (targets j) false ≤
      charge i U =ᴮ charge j U)
    (hBudget : ∀ j (U : bSet B), (G ⊓ (U ∈ᴮ σ)) ⊓ namedAgreementOn obs lab U (targets i) (targets j) true ≤
      addCut (charge i U) (charge j U) ⊆ᴮ L.mass U) :
    G ≤ namedBadUnion Z ((omegaOne : bSet B).func i)
      (namedOmegaScoreTable (namedOmegaScoreBadRows H obs lab targets i)) ∈ᴮ nulls := by
  have hi : G ≤ (omegaOne : bSet B).func i ∈ᴮ omegaOne := by
    rw [bSet.mem_unfold]
    exact le_iSup_of_le i (le_inf (le_top.trans_eq (bSet.check_bval_top PSet.aleph_one (i := i)).symm) bSet.bv_refl)
  have hEmpty : G ≤ (∅ : bSet B) ∈ᴮ nulls :=
    (le_inf (le_inf le_rfl L.finite.empty_mem) L.finite.empty).trans (le_bihimp_iff.mp (L.null_iff _)).2
  exact namedOmegaScoreTable_prefix_null _ hi hIdeal hEmpty
    (fun j => (namedOmegaScoreBadRows_null L H targets i j hC hθ hθ₁ (hO j) (hL j) (hAgree j) (hBudget j)).2)

/-- A true observation/label record outside its common-space null prefix
has exactly the exception-free condition needed by the existing predictor. -/
theorem not_namedPrefixIncompatibilityUnion_of_modelScoreCells {G D : B}
    {Z σ A Y obs lab E L z a y : bSet B}
    {charge : (omegaOne : bSet B).type → bSet B → bSet B} {law : bSet B → bSet B} {θ : ℚ}
    (H : NamedOmegaStrictScores G Z σ charge law θ)
    (targets : (omegaOne : bSet B).type → bSet B) (i : (omegaOne : bSet B).type)
    (hZ : D ≤ z ∈ᴮ Z) (hA : D ≤ a ∈ᴮ A)
    (hO : D ≤ bSet.is_func obs) (hL : D ≤ bSet.is_func lab) (hT : D ≤ bSet.is_func L)
    (ha : D ≤ bSet.pair (bSet.pair (targets i) z) a ∈ᴮ obs)
    (hy : D ≤ bSet.pair (bSet.pair (targets i) z) y ∈ᴮ lab)
    (hY : D ≤ bSet.pair (bSet.pair ((omegaOne : bSet B).func i) (bSet.pair z a)) y ∈ᴮ L)
    (hGood : D ≤ (z ∈ᴮ namedBadUnion Z ((omegaOne : bSet B).func i)
      (namedOmegaScoreTable (namedOmegaScoreBadRows H obs lab targets i)))ᶜ)
    (hRead : ∀ (j : bSet B) (k : (omegaOne : bSet B).type),
      let R := (D ⊓ (j ∈ᴮ (omegaOne : bSet B).func i)) ⊓ (j =ᴮ (omegaOne : bSet B).func k)
      (R ⊓ (bSet.pair j (bSet.pair z a) ∈ᴮ E) = R ⊓ (bSet.pair (bSet.pair (targets k) z) a ∈ᴮ obs)) ∧
      (R ⊓ (bSet.pair (bSet.pair j (bSet.pair z a)) y ∈ᴮ L) = R ⊓ (bSet.pair (bSet.pair (targets k) z) y ∈ᴮ lab))) :
    D ≤ (bSet.pair z a ∈ᴮ namedBadUnion (bSet.prod Z A) ((omegaOne : bSet B).func i)
      (namedPrefixIncompatibility omegaOne (bSet.prod Z A) Y E (H.liftedRelation A) L ((omegaOne : bSet B).func i)))ᶜ := by
  apply not_namedPrefixIncompatibilityUnion_of_compatible hT hY
  intro j
  let I := (omegaOne : bSet B).func i
  let Q := (D ⊓ (j ∈ᴮ I))
  have hi : D ≤ I ∈ᴮ (omegaOne : bSet B) := by
    rw [bSet.mem_unfold]
    exact le_iSup_of_le i (le_inf (le_top.trans_eq (bSet.check_bval_top PSet.aleph_one (i := i)).symm) bSet.bv_refl)
  have hSub : D ≤ I ⊆ᴮ (omegaOne : bSet B) :=
    (le_inf ((bSet.check_Ord PSet.aleph_one_Ord : D ≤ bSet.Ord (omegaOne : bSet B)).trans
      (inf_le_right.trans (iInf_le _ I))) hi).trans bv_imp_elim
  have hjω : Q ≤ j ∈ᴮ (omegaOne : bSet B) :=
    bSet.mem_of_mem_subset (inf_le_left.trans hSub) inf_le_right
  rw [omegaOne_checkedIndex_cover] at hjω
  refine (le_inf le_rfl hjω).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro k
  let R := Q ⊓ (j =ᴮ (omegaOne : bSet B).func k)
  have hRD : R ≤ D := inf_le_left.trans inf_le_left
  have hRk : R ≤ j =ᴮ (omegaOne : bSet B).func k := inf_le_right
  have hRead₁ : R ⊓ (bSet.pair I (bSet.pair z a) ∈ᴮ H.liftedRelation A) = R ⊓ (z ∈ᴮ (H.layers i).support) := by
    rw [H.liftedRelation_lookup]
    exact (show R ⊓ ((z ∈ᴮ (H.layers i).support) ⊓ (a ∈ᴮ A)) = (R ⊓ (a ∈ᴮ A)) ⊓ (z ∈ᴮ (H.layers i).support) by ac_rfl).trans
      (by rw [inf_eq_left.mpr (hRD.trans hA)])
  have hRead₂ : R ⊓ (bSet.pair j (bSet.pair z a) ∈ᴮ H.liftedRelation A) = R ⊓ (z ∈ᴮ (H.layers k).support) := by
    unfold NamedOmegaStrictScores.liftedRelation
    rw [namedOmegaScoreTable_lookup_on _ j k _ hRk]
    have hp : (bSet.pair z a ∈ᴮ bSet.prod (H.layers k).support A) = ((z ∈ᴮ (H.layers k).support) ⊓ (a ∈ᴮ A)) :=
      le_antisymm (le_inf (bSet.mem_left_of_prod_mem le_rfl) (bSet.mem_right_of_prod_mem le_rfl))
        (bSet.prod_mem inf_le_left inf_le_right)
    rw [hp]
    exact (show R ⊓ ((z ∈ᴮ (H.layers k).support) ⊓ (a ∈ᴮ A)) = (R ⊓ (a ∈ᴮ A)) ⊓ (z ∈ᴮ (H.layers k).support) by ac_rfl).trans
      (by rw [inf_eq_left.mpr (hRD.trans hA)])
  have hPair := prefixIncompatibility_eq_modelScorePairFailure_on (hRD.trans hZ) (hRD.trans hO) (hRD.trans hL)
    (hRD.trans ha) (hRD.trans hy) (hRead j k).1 (hRead j k).2 hRead₁ hRead₂
  exact prefixCompatible_of_not_namedOmegaScoreTable_exception (namedOmegaScoreBadRows H obs lab targets i) k
    (inf_le_left.trans inf_le_right) hRk (hRD.trans hZ) (hRD.trans hGood) hPair

#print axioms namedAgreementOn_of_subset_modelScorePairCell
#print axioms prefixIncompatibility_eq_modelScorePairFailure_on
#print axioms namedOmegaScoreBadRows_null
#print axioms namedOmegaScoreBadPrefix_null
#print axioms not_namedPrefixIncompatibilityUnion_of_modelScoreCells
end A4CH

