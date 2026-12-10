import A4CHAtomicBayesRows
import A4CHNamedProductSections
import A4CHBayesMixedUpperFromPatches

/-! The atomic selector's agreement tests are sections of the original
named Borel agreement events of the labels. -/

open A4BooleanReal A4Borel A4SectionRisk Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private def atomicAgreementSection (d : ModelRiskCutNames B) (t : OmegaScoreIndex B → bSet B)
    (s : bSet B) (i j : OmegaScoreIndex B) : bSet B :=
  namedRelationSection d.testing (graphAgreementEvent (bSet.prod d.training d.testing)
    d.labelGraph (t i) (t j)) s

set_option maxHeartbeats 1350000 in
theorem namedAtomicAgreement_checked_eq_section {D : B} (d : ModelRiskCutNames B)
    (t : OmegaScoreIndex B → bSet B) (s : bSet B) (i j : OmegaScoreIndex B)
    (hs : D ≤ s ∈ᴮ d.training)
    (hLab : D ≤ bSet.is_function (bSet.prod d.targets (bSet.prod d.training d.testing)) d.labelCarrier d.labelGraph) :
    D ≤ namedAtomicAgreement d.testing d.labelCarrier (namedAtomicFibreLabelGraph d t s)
      ((omegaOne : bSet B).func i) ((omegaOne : bSet B).func j) =ᴮ atomicAgreementSection d t s i j := by
  apply namedEvent_eq_of_mem
  intro x
  rw [namedAtomicAgreement_mem,atomicAgreementSection,namedRelationSection_mem,graphAgreementEvent_mem]
  let E := D ⊓ (x ∈ᴮ d.testing)
  rw [← inf_assoc,← inf_assoc,← inf_assoc,
    inf_eq_left.mpr (bSet.prod_mem (inf_le_left.trans hs) (inf_le_right : E ≤ x ∈ᴮ d.testing))]
  unfold graphAgreementValue
  simp only [inf_iSup_eq',namedAtomicFibreLabelGraph_lookup]
  apply iSup_congr
  intro y
  have hY {Q : B} {v k : bSet B} (hQ : Q ≤ D) (ha : Q ≤ bSet.pair k v ∈ᴮ d.labelGraph) :
      Q ≤ v ∈ᴮ d.labelCarrier :=
    bSet.mem_right_of_prod_mem (bSet.mem_of_mem_subset
      (hQ.trans (bSet.subset_prod_of_is_function hLab)) ha)
  apply le_antisymm
  · exact le_inf inf_le_left (le_inf (inf_le_right.trans (inf_le_right.trans (inf_le_left.trans inf_le_right)))
      (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_right))))
  · refine le_inf inf_le_left (le_inf (hY (inf_le_left.trans inf_le_left)
      (inf_le_right.trans inf_le_left)) (le_inf ?_ ?_))
    · exact le_inf (le_inf (inf_le_left.trans inf_le_right)
        (hY (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))) (inf_le_right.trans inf_le_left)
    · exact le_inf (le_inf (inf_le_left.trans inf_le_right)
        (hY (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right))) (inf_le_right.trans inf_le_right)

private theorem namedAtomicAgreement_indices_congr {G : B} (X Y L : bSet B) {i i' j j' : bSet B}
    (hi : G ≤ i =ᴮ i') (hj : G ≤ j =ᴮ j') :
    G ≤ namedAtomicAgreement X Y L i j =ᴮ namedAtomicAgreement X Y L i' j' := by
  apply namedEvent_eq_of_mem
  intro x
  rw [namedAtomicAgreement_mem,namedAtomicAgreement_mem,← inf_assoc,← inf_assoc,inf_iSup_eq',inf_iSup_eq']
  apply iSup_congr
  intro y
  have step (a b c e : bSet B) (ha : G ≤ a =ᴮ c) (hb : G ≤ b =ᴮ e) :
      (G ⊓ (x ∈ᴮ X)) ⊓ ((y ∈ᴮ Y) ⊓
        ((bSet.pair (bSet.pair a x) y ∈ᴮ L) ⊓ (bSet.pair (bSet.pair b x) y ∈ᴮ L))) ≤
      (G ⊓ (x ∈ᴮ X)) ⊓ ((y ∈ᴮ Y) ⊓
        ((bSet.pair (bSet.pair c x) y ∈ᴮ L) ⊓ (bSet.pair (bSet.pair e x) y ∈ᴮ L))) := by
    let D := (G ⊓ (x ∈ᴮ X)) ⊓ ((y ∈ᴮ Y) ⊓
      ((bSet.pair (bSet.pair a x) y ∈ᴮ L) ⊓ (bSet.pair (bSet.pair b x) y ∈ᴮ L)))
    have hg : D ≤ G := inf_le_left.trans inf_le_left
    exact le_inf inf_le_left (le_inf (inf_le_right.trans inf_le_left)
      (le_inf (bSet.mem_congr (bSet.pair_congr (bSet.pair_congr (hg.trans ha) bSet.bv_refl) bSet.bv_refl)
        bSet.bv_refl (inf_le_right.trans (inf_le_right.trans inf_le_left)))
        (bSet.mem_congr (bSet.pair_congr (bSet.pair_congr (hg.trans hb) bSet.bv_refl) bSet.bv_refl)
          bSet.bv_refl (inf_le_right.trans (inf_le_right.trans inf_le_right)))))
  exact le_antisymm (step i j i' j' hi hj) (step i' j' i j (bSet.bv_symm hi) (bSet.bv_symm hj))

set_option maxHeartbeats 1600000 in
theorem namedAtomicLabelAgreement_of_productBorel {G : B} (d : ModelRiskCutNames B)
    (t : OmegaScoreIndex B → bSet B)
    (hσ : G ≤ sigmaFamilyValue d.training d.trainComplete) (hτ : G ≤ sigmaFamilyValue d.testing d.testComplete)
    (hLab : G ≤ bSet.is_function (bSet.prod d.targets (bSet.prod d.training d.testing)) d.labelCarrier d.labelGraph)
    (hAgree : ∀ i j, G ≤ graphAgreementEvent (bSet.prod d.training d.testing) d.labelGraph (t i) (t j) ∈ᴮ
      namedExperimentProductBorel d.training d.testing d.trainComplete d.testComplete)
    (s : bSet B) :
    G ⊓ (s ∈ᴮ namedTrainingPointAtoms d.training d.trainNull) ≤
      ⨅ i : bSet B, (i ∈ᴮ omegaOne) ⟹ ⨅ j : bSet B, (j ∈ᴮ omegaOne) ⟹
        (namedAtomicAgreement d.testing d.labelCarrier (namedAtomicFibreLabelGraph d t s) i j ∈ᴮ d.testComplete) := by
  let D := G ⊓ (s ∈ᴮ namedTrainingPointAtoms d.training d.trainNull)
  have hD : D ≤ G := inf_le_left
  have hs : D ≤ s ∈ᴮ d.training :=
    (inf_le_right.trans_eq (namedTrainingPointAtoms_mem d.training d.trainNull s)).trans inf_le_left
  let E := namedAtomicAgreement d.testing d.labelCarrier (namedAtomicFibreLabelGraph d t s)
  have hAt (i j : OmegaScoreIndex B) : D ≤ E ((omegaOne : bSet B).func i) ((omegaOne : bSet B).func j) ∈ᴮ d.testComplete := by
    have hEq := namedAtomicAgreement_checked_eq_section d t s i j hs (hD.trans hLab)
    have hM : D ≤ atomicAgreementSection d t s i j ∈ᴮ d.testComplete :=
      namedProductBorel_testSection_measurable (hD.trans hσ) (hD.trans hτ) (hD.trans (hAgree i j)) hs
    exact bSet.mem_congr (bSet.bv_symm hEq) bSet.bv_refl hM
  apply le_iInf
  intro u
  rw [← deduction]
  apply le_iInf
  intro v
  rw [← deduction,omegaOne_checkedIndex_cover,omegaOne_checkedIndex_cover,inf_iSup_eq']
  apply iSup_le
  intro j
  rw [inf_iSup_eq',iSup_inf_eq']
  apply iSup_le
  intro i
  exact bSet.mem_congr (bSet.bv_symm (namedAtomicAgreement_indices_congr d.testing d.labelCarrier
    (namedAtomicFibreLabelGraph d t s) (inf_le_left.trans inf_le_right) inf_le_right))
    bSet.bv_refl (inf_le_left.trans (inf_le_left.trans (hAt i j)))

set_option maxHeartbeats 1450000 in
/-- The default-label agreement event is the actual label singleton
fibre, including on mixed internal indices of the target enumeration. -/
theorem namedAtomicDefaultAgreement_of_labelFibres {G : B} (d : ModelRiskCutNames B)
    (t label : OmegaScoreIndex B → bSet B) (default s : bSet B)
    (hLab : G ≤ bSet.is_function (bSet.prod d.targets (bSet.prod d.training d.testing)) d.labelCarrier d.labelGraph)
    (hTarget : ∀ i, G ≤ t i ∈ᴮ d.targets) (hDef : G ≤ default ∈ᴮ d.labelCarrier)
    (hLabelFunction : ∀ i, G ≤ bSet.is_func (label i))
    (hLabelBorel : ∀ i, G ≤ namedLabelFiber d.testing (label i) default ∈ᴮ d.testComplete)
    (hLabelEq : G ⊓ (s ∈ᴮ d.training) ≤ ⨅ i : OmegaScoreIndex B, ⨅ (x : bSet B) (y : bSet B),
      atomicFibreLabel d (t i) s x y ⟹ (bSet.pair x y ∈ᴮ label i)) :
    G ⊓ (s ∈ᴮ namedTrainingPointAtoms d.training d.trainNull) ≤
      ⨅ i : bSet B, (i ∈ᴮ omegaOne) ⟹
        (namedAtomicDefaultAgreement d.testing (namedAtomicFibreLabelGraph d t s) i default ∈ᴮ d.testComplete) := by
  let D := G ⊓ (s ∈ᴮ namedTrainingPointAtoms d.training d.trainNull)
  let L := namedAtomicFibreLabelGraph d t s
  have hD : D ≤ G := inf_le_left
  have hs : D ≤ s ∈ᴮ d.training :=
    (inf_le_right.trans_eq (namedTrainingPointAtoms_mem d.training d.trainNull s)).trans inf_le_left
  have hEq (i : OmegaScoreIndex B) : D ≤
      namedAtomicDefaultAgreement d.testing L ((omegaOne : bSet B).func i) default =ᴮ
        namedLabelFiber d.testing (label i) default := by
    apply namedEvent_eq_of_mem
    intro x
    rw [namedAtomicDefaultAgreement_mem,namedLabelFiber_mem,← inf_assoc,← inf_assoc]
    let E := D ⊓ (x ∈ᴮ d.testing)
    have hE : E ≤ G := inf_le_left.trans hD
    have hS : E ≤ s ∈ᴮ d.training := inf_le_left.trans hs
    have hx : E ≤ x ∈ᴮ d.testing := inf_le_right
    change E ⊓ (bSet.pair (bSet.pair ((omegaOne : bSet B).func i) x) default ∈ᴮ
      namedAtomicFibreLabelGraph d t s) = E ⊓ (bSet.pair x default ∈ᴮ label i)
    rw [namedAtomicFibreLabelGraph_lookup,← inf_assoc,inf_eq_left.mpr (le_inf hx (hE.trans hDef))]
    let key := bSet.pair (t i) (bSet.pair s x)
    have hKey : E ≤ key ∈ᴮ bSet.prod d.targets (bSet.prod d.training d.testing) :=
      bSet.prod_mem (hE.trans (hTarget i)) (bSet.prod_mem hS hx)
    let y := bSet.function_eval (hE.trans hLab) key hKey
    have hy : E ≤ (y ∈ᴮ d.labelCarrier) ⊓ (bSet.pair key y ∈ᴮ d.labelGraph) := bSet.function_eval_spec
    have hRule (v : bSet B) : E ≤ atomicFibreLabel d (t i) s x v ⟹ (bSet.pair x v ∈ᴮ label i) :=
      (le_inf hE hS).trans (hLabelEq.trans ((iInf_le _ i).trans ((iInf_le _ x).trans (iInf_le _ v))))
    apply le_antisymm
    · exact le_inf inf_le_left ((le_inf (inf_le_left.trans (hRule default)) inf_le_right).trans bv_imp_elim)
    · have hy' : E ≤ bSet.pair x y ∈ᴮ label i :=
        (le_inf (hRule y) (hy.trans inf_le_right)).trans bv_imp_elim
      have he : E ⊓ (bSet.pair x default ∈ᴮ label i) ≤ y =ᴮ default :=
        bSet.eq_of_is_func_of_eq (inf_le_left.trans (hE.trans (hLabelFunction i))) bSet.bv_refl
          (inf_le_left.trans hy') inf_le_right
      exact le_inf inf_le_left (bSet.mem_congr (bSet.pair_congr bSet.bv_refl he) bSet.bv_refl
        (inf_le_left.trans (hy.trans inf_le_right)))
  apply le_iInf
  intro u
  rw [← deduction,omegaOne_checkedIndex_cover,inf_iSup_eq']
  apply iSup_le
  intro i
  let W := D ⊓ (u =ᴮ (omegaOne : bSet B).func i)
  have hMove : W ≤ namedAtomicDefaultAgreement d.testing L u default =ᴮ
      namedAtomicDefaultAgreement d.testing L ((omegaOne : bSet B).func i) default := by
    apply namedEvent_eq_of_mem
    intro x
    rw [namedAtomicDefaultAgreement_mem,namedAtomicDefaultAgreement_mem]
    apply le_antisymm
    · exact le_inf inf_le_left (le_inf (inf_le_right.trans inf_le_left)
        (bSet.mem_congr (bSet.pair_congr (bSet.pair_congr (inf_le_left.trans inf_le_right) bSet.bv_refl) bSet.bv_refl)
          bSet.bv_refl (inf_le_right.trans inf_le_right)))
    · exact le_inf inf_le_left (le_inf (inf_le_right.trans inf_le_left)
        (bSet.mem_congr (bSet.pair_congr (bSet.pair_congr (bSet.bv_symm (inf_le_left.trans inf_le_right)) bSet.bv_refl) bSet.bv_refl)
          bSet.bv_refl (inf_le_right.trans inf_le_right)))
  exact bSet.mem_congr (bSet.bv_symm (bSet.bv_trans hMove (inf_le_left.trans (hEq i)))) bSet.bv_refl
    (inf_le_left.trans (hD.trans (hLabelBorel i)))

#print axioms namedAtomicLabelAgreement_of_productBorel
#print axioms namedAtomicDefaultAgreement_of_labelFibres

end A4CH
