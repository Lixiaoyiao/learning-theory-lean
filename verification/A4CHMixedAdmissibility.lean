import A4CHMixedSections
import A4CHMixedCompletion

/-! Test-first admissibility of the mixed predictor. Its test sections
and completed train sublevels are derived using their actual named
probability graph, never from an assumed risk bound. -/

open Lattice A4Borel A4CodedNull A4SectionRisk
open scoped Flypitch bSet

noncomputable section

namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem modelSuccessAt_training_ext (d : ModelRiskCutNames B) (rule t x : bSet B) :
    bSet.B_ext (fun s => successAtValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s x) := by
  unfold successAtValue
  have hk (G a : bSet B) : bSet.B_ext (fun s => bSet.pair (bSet.pair t (bSet.pair s x)) a ∈ᴮ G) :=
    bSet.B_ext_term (fun p => bSet.pair p a ∈ᴮ G) (fun s => bSet.pair t (bSet.pair s x))
      bSet.B_ext_pair_mem_left (fun h => bSet.pair_congr bSet.bv_refl (bSet.pair_congr h bSet.bv_refl))
  have hr (a y : bSet B) : bSet.B_ext (fun s => bSet.pair (bSet.pair (bSet.pair s x) a) y ∈ᴮ rule) :=
    bSet.B_ext_term (fun p => bSet.pair p y ∈ᴮ rule) (fun s => bSet.pair (bSet.pair s x) a)
      bSet.B_ext_pair_mem_left (fun h => bSet.pair_congr (bSet.pair_congr h bSet.bv_refl) bSet.bv_refl)
  exact bSet.B_ext_iSup (h := fun a => bSet.B_ext_inf bSet.B_ext_const
    (bSet.B_ext_iSup (h := fun y => bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_inf
      (bSet.B_ext_inf (hk d.obsGraph a) (hk d.labelGraph y)) (hr a y)))))

theorem namedModelSuccessSection_train_congr (d : ModelRiskCutNames B) (rule t : bSet B)
    {Γ : B} {s u : bSet B} (hEq : Γ ≤ s =ᴮ u) :
    Γ ≤ namedModelSuccessSection d rule t s =ᴮ namedModelSuccessSection d rule t u := by
  have step (s u : bSet B) (h : Γ ≤ s =ᴮ u) :
      Γ ≤ namedModelSuccessSection d rule t s ⊆ᴮ namedModelSuccessSection d rule t u := by
    rw [bSet.subset_unfold']
    apply le_iInf
    intro x
    rw [← deduction,namedModelSuccessSection_mem,namedModelSuccessSection_mem]
    exact le_inf (inf_le_right.trans inf_le_left)
      ((le_inf (inf_le_left.trans h) (inf_le_right.trans inf_le_right)).trans
        (modelSuccessAt_training_ext d rule t x s u))
  exact bSet.subset_ext (step s u hEq) (step u s (bSet.bv_symm hEq))

/-- Strict rational sublevel of the evaluation graph on one test event. -/
def namedMeasuredEventBelow (d : ModelRiskCutNames B) (q E : bSet B) : B :=
  ⨆ p : bSet B, (p ∈ᴮ d.reals) ⊓
    ((bSet.pair E p ∈ᴮ d.testMeasure) ⊓ (bSet.pair p q ∈ᴮ d.realRatLess))

private theorem namedMeasuredEventBelow_ext (d : ModelRiskCutNames B) (q : bSet B) :
    bSet.B_ext (namedMeasuredEventBelow d q) :=
  bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const
    (bSet.B_ext_inf bSet.B_ext_pair_mem_left bSet.B_ext_const))

def namedRuleProbabilitySublevel (d : ModelRiskCutNames B) (rule t q : bSet B) : bSet B :=
  bSet.subset.mk (u := d.training) (fun k =>
    namedMeasuredEventBelow d q (namedModelSuccessSection d rule t (d.training.func k)))

theorem namedRuleProbabilitySublevel_mem (d : ModelRiskCutNames B) (rule t q s : bSet B) :
    (s ∈ᴮ namedRuleProbabilitySublevel d rule t q) = (s ∈ᴮ d.training) ⊓
      namedMeasuredEventBelow d q (namedModelSuccessSection d rule t s) :=
  comprehension_mem_value d.training _ (bSet.B_ext_term (namedMeasuredEventBelow d q)
    (namedModelSuccessSection d rule t) (namedMeasuredEventBelow_ext d q)
    (namedModelSuccessSection_train_congr d rule t)) s

/-- Equality of probability evaluations under changes on a null test
event. This is the law's completion invariance, before any learner. -/
def namedTestMeasureNullInvariant (d : ModelRiskCutNames B) (testNull : bSet B) : B :=
  ⨅ (P : bSet B) (Q : bSet B) (F : bSet B),
    ((((P ∈ᴮ d.testComplete) ⊓ (Q ∈ᴮ d.testComplete)) ⊓ (F ∈ᴮ testNull)) ⊓ namedAgreesOff P Q F) ⟹
    ⨅ p : bSet B, biimp (bSet.pair P p ∈ᴮ d.testMeasure) (bSet.pair Q p ∈ᴮ d.testMeasure)

private theorem namedMeasuredEventBelow_congr {Γ : B} {d : ModelRiskCutNames B} {P Q q : bSet B}
    (h : Γ ≤ ⨅ p : bSet B, biimp (bSet.pair P p ∈ᴮ d.testMeasure) (bSet.pair Q p ∈ᴮ d.testMeasure)) :
    Γ ≤ biimp (namedMeasuredEventBelow d q P) (namedMeasuredEventBelow d q Q) := by
  apply le_inf
  · rw [← deduction]
    unfold namedMeasuredEventBelow
    rw [inf_iSup_eq']
    apply iSup_le
    intro p
    apply le_iSup_of_le p
    exact le_inf (inf_le_right.trans inf_le_left)
      (le_inf ((le_inf (inf_le_left.trans ((h.trans (iInf_le _ p)).trans biimp_mp))
        (inf_le_right.trans (inf_le_right.trans inf_le_left))).trans bv_imp_elim)
        (inf_le_right.trans (inf_le_right.trans inf_le_right)))
  · rw [← deduction]
    unfold namedMeasuredEventBelow
    rw [inf_iSup_eq']
    apply iSup_le
    intro p
    apply le_iSup_of_le p
    exact le_inf (inf_le_right.trans inf_le_left)
      (le_inf ((le_inf (inf_le_left.trans ((h.trans (iInf_le _ p)).trans biimp_mpr))
        (inf_le_right.trans (inf_le_right.trans inf_le_left))).trans bv_imp_elim)
        (inf_le_right.trans (inf_le_right.trans inf_le_right)))

/-- The target's high-score event is an actual named relation on
training and test records. Its sublevels are supplied by the product
law's test-section probability, independently of the learner. -/
def namedProxyProbabilitySublevels (d : ModelRiskCutNames B) (R : bSet B) : B :=
  ⨅ q : bSet B, (q ∈ᴮ d.rationals) ⟹ ⨆ V : bSet B, (V ∈ᴮ d.trainComplete) ⊓
    ⨅ s : bSet B, biimp (s ∈ᴮ V) ((s ∈ᴮ d.training) ⊓ namedMeasuredEventBelow d q
      (namedRelationSection d.testing R s))

private theorem diffuseSectionPatch {Γ : B} {d : ModelRiskCutNames B}
    {atomic diffuse At t s R testBorel testNull : bSet B}
    (hCompletion : d.testComplete = namedCompletedFamily d.testing testBorel testNull)
    (hs : Γ ≤ s ∈ᴮ d.training) (ha : Γ ≤ (s ∈ᴮ At)ᶜ)
    (hN : Γ ≤ sigmaIdealClosureValue testNull)
    (hLaw : Γ ≤ namedTestMeasureNullInvariant d testNull)
    (hProxy : Γ ≤ namedRelationSection d.testing R s ∈ᴮ d.testComplete)
    (hPatch : Γ ≤ ⨆ F : bSet B, (F ∈ᴮ testNull) ⊓
      namedAgreesOff (namedModelSuccessSection d diffuse t s) (namedRelationSection d.testing R s) F) :
    let P := namedModelSuccessSection d (modelMixedRule d At atomic diffuse) t s
    (Γ ≤ P ∈ᴮ d.testComplete) ∧
    Γ ≤ ⨅ p : bSet B, biimp (bSet.pair P p ∈ᴮ d.testMeasure)
      (bSet.pair (namedRelationSection d.testing R s) p ∈ᴮ d.testMeasure) := by
  let P := namedModelSuccessSection d (modelMixedRule d At atomic diffuse) t s
  let Q := namedRelationSection d.testing R s
  let F₀ := namedModelSuccessSection d diffuse t s
  have he : Γ ≤ P =ᴮ F₀ := namedModelSuccessSection_mixed_eq d At atomic diffuse t s false hs ha
  have hEx : Γ ≤ ⨆ F : bSet B, (F ∈ᴮ testNull) ⊓ namedAgreesOff P Q F := by
    refine (le_inf he hPatch).trans ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro F
    apply le_iSup_of_le F
    have he' : (P =ᴮ F₀) ⊓ ((F ∈ᴮ testNull) ⊓ namedAgreesOff F₀ Q F) ≤ F₀ =ᴮ P :=
      bSet.bv_symm inf_le_left
    have hAgreeExt : bSet.B_ext (fun A => namedAgreesOff A Q F) :=
      bSet.B_ext_iInf (h := fun _ => bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ :=
        bSet.B_ext_inf (bSet.B_ext_imp (h₁ := bSet.B_ext_mem_right) (h₂ := bSet.B_ext_const))
          (bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := bSet.B_ext_mem_right))))
    exact le_inf (inf_le_right.trans inf_le_left)
      ((le_inf he' (inf_le_right.trans inf_le_right)).trans (hAgreeExt F₀ P))
  have hExt : bSet.B_ext (fun F => (F ∈ᴮ testNull) ⊓ namedAgreesOff P Q F) :=
    bSet.B_ext_inf bSet.B_ext_mem_left (bSet.B_ext_iInf (h := fun _ => bSet.B_ext_imp
      (h₁ := bSet.B_ext_neg (h := bSet.B_ext_mem_right)) (h₂ := bSet.B_ext_const)))
  obtain ⟨F,hF⟩ := bSet.exists_convert hEx hExt
  have hPC : Γ ≤ P ∈ᴮ d.testComplete := by
    rw [hCompletion] at hProxy ⊢
    exact namedCompletedFamily_modify hN hProxy bSet.subset.mk_subset (hF.trans inf_le_left) (hF.trans inf_le_right)
  have hAt := (((hLaw.trans (iInf_le _ P)).trans (iInf_le _ Q)).trans (iInf_le _ F))
  exact ⟨hPC,(le_inf hAt (le_inf (le_inf (le_inf hPC hProxy) (hF.trans inf_le_left))
    (hF.trans inf_le_right))).trans bv_imp_elim⟩

/-- Both clause values in the actual test-first admissibility formula
follow on each target, with a countable atomic part and a diffuse
high-score proxy under the named completed laws. -/
theorem modelMixedRule_targetwise_admissible {Γ : B} (d : ModelRiskCutNames B)
    (At atomic diffuse t R E trainBorel testBorel testNull : bSet B)
    (hTestComplete : d.testComplete = namedCompletedFamily d.testing testBorel testNull)
    (hTrainComplete : d.trainComplete = namedCompletedFamily d.training trainBorel d.trainNull)
    (hTestNull : Γ ≤ sigmaIdealClosureValue testNull) (hTrainNull : Γ ≤ sigmaIdealClosureValue d.trainNull)
    (hTrainBorel : Γ ≤ sigmaFamilyValue d.training trainBorel)
    (hAtoms : Γ ≤ At ⊆ᴮ d.training) (hCount : Γ ≤ bSet.injects_into At bSet.omega)
    (hSingleton : Γ ≤ ⨅ s : bSet B, (s ∈ᴮ d.training) ⟹ (({s} : bSet B) ∈ᴮ trainBorel))
    (hLaw : Γ ≤ namedTestMeasureNullInvariant d testNull)
    (hProxy : Γ ≤ namedProxyProbabilitySublevels d R)
    (hProxyTest : Γ ≤ ⨅ s : bSet B, (s ∈ᴮ d.training) ⟹ (namedRelationSection d.testing R s ∈ᴮ d.testComplete))
    (hE : Γ ≤ E ∈ᴮ d.trainNull)
    (hAtomic : Γ ≤ ⨅ s : bSet B, ((s ∈ᴮ d.training) ⊓ (s ∈ᴮ At)) ⟹
      (namedModelSuccessSection d atomic t s ∈ᴮ d.testComplete))
    (hDiffuse : Γ ≤ ⨅ s : bSet B, (((s ∈ᴮ d.training) ⊓ (s ∈ᴮ At)ᶜ) ⊓ (s ∈ᴮ E)ᶜ) ⟹
      ⨆ F : bSet B, (F ∈ᴮ testNull) ⊓
        namedAgreesOff (namedModelSuccessSection d diffuse t s) (namedRelationSection d.testing R s) F) :
    let g := modelMixedRule d At atomic diffuse
    (Γ ≤ sectionAdmissibilityValue g d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t
      d.training d.testing d.trainNull d.testComplete) ∧
    (Γ ≤ probabilityAdmissibilityValue g d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t
      d.training d.testing d.trainComplete d.testMeasure d.rationals d.reals d.realRatLess) := by
  let g := modelMixedRule d At atomic diffuse
  let D (s : bSet B) := ((Γ ⊓ ((s ∈ᴮ d.training) ⊓ (s ∈ᴮ At)ᶜ)) ⊓ (s ∈ᴮ E)ᶜ)
  have hD (s : bSet B) :
      (D s ≤ namedModelSuccessSection d g t s ∈ᴮ d.testComplete) ∧
      D s ≤ ⨅ p : bSet B, biimp (bSet.pair (namedModelSuccessSection d g t s) p ∈ᴮ d.testMeasure)
        (bSet.pair (namedRelationSection d.testing R s) p ∈ᴮ d.testMeasure) := by
    have hg : D s ≤ Γ := inf_le_left.trans inf_le_left
    have hs : D s ≤ s ∈ᴮ d.training := inf_le_left.trans (inf_le_right.trans inf_le_left)
    have ha : D s ≤ (s ∈ᴮ At)ᶜ := inf_le_left.trans (inf_le_right.trans inf_le_right)
    exact diffuseSectionPatch hTestComplete hs ha (hg.trans hTestNull) (hg.trans hLaw)
      ((le_inf (hg.trans (hProxyTest.trans (iInf_le _ s))) hs).trans bv_imp_elim)
      ((le_inf (hg.trans (hDiffuse.trans (iInf_le _ s))) (le_inf (le_inf hs ha) inf_le_right)).trans bv_imp_elim)
  constructor
  · apply le_iSup_of_le E
    refine le_inf hE ?_
    apply le_iInf
    intro s
    rw [← deduction,← deduction]
    let Δ := (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ E)ᶜ
    let a := s ∈ᴮ At
    have he : Δ = (Δ ⊓ a) ⊔ (Δ ⊓ aᶜ) := by rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
    change Δ ≤ _
    rw [he]
    apply sup_le
    · let Θ := Δ ⊓ a
      have hΓ : Θ ≤ Γ := inf_le_left.trans (inf_le_left.trans inf_le_left)
      have hs : Θ ≤ s ∈ᴮ d.training := inf_le_left.trans (inf_le_left.trans inf_le_right)
      have heq := namedModelSuccessSection_mixed_eq d At atomic diffuse t s true hs
        (show Θ ≤ s ∈ᴮ At from inf_le_right)
      have hAx : Θ ≤ namedModelSuccessSection d atomic t s ∈ᴮ d.testComplete :=
        (le_inf (hΓ.trans (hAtomic.trans (iInf_le _ s))) (le_inf hs inf_le_right)).trans bv_imp_elim
      apply le_iSup_of_le (namedModelSuccessSection d g t s)
      rw [modelSuccessSection_formula]
      exact le_inf (bSet.mem_congr (bSet.bv_symm heq) bSet.bv_refl hAx) bSet.bv_refl
    · have hDS : Δ ⊓ aᶜ ≤ D s := le_inf (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left))
        (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_right)) inf_le_right))
          (inf_le_left.trans inf_le_right)
      apply le_iSup_of_le (namedModelSuccessSection d g t s)
      rw [modelSuccessSection_formula]
      exact le_inf (hDS.trans (hD s).1) bSet.bv_refl
  · apply le_iInf
    intro q
    rw [← deduction]
    let Δ := Γ ⊓ (q ∈ᴮ d.rationals)
    let P := namedRuleProbabilitySublevel d g t q
    have hV : Δ ≤ ⨆ V : bSet B, (V ∈ᴮ d.trainComplete) ⊓
        ⨅ s : bSet B, biimp (s ∈ᴮ V) ((s ∈ᴮ d.training) ⊓
          namedMeasuredEventBelow d q (namedRelationSection d.testing R s)) :=
      (le_inf (inf_le_left.trans (hProxy.trans (iInf_le _ q))) inf_le_right).trans bv_imp_elim
    obtain ⟨V,hV⟩ := bSet.exists_convert hV (bSet.B_ext_inf bSet.B_ext_mem_left (bSet.B_ext_iInf (h := fun _ =>
      bSet.B_ext_inf (bSet.B_ext_imp (h₁ := bSet.B_ext_mem_right) (h₂ := bSet.B_ext_const))
        (bSet.B_ext_imp (h₁ := bSet.B_ext_const) (h₂ := bSet.B_ext_mem_right)))))
    apply le_iSup_of_le P
    apply le_inf
    · rw [hTrainComplete] at hV ⊢
      refine namedCompletedFamily_mix_countable (inf_le_left.trans hTrainBorel) (inf_le_left.trans hTrainNull)
        (inf_le_left.trans hAtoms) (inf_le_left.trans hCount) (inf_le_left.trans hSingleton)
        bSet.subset.mk_subset (hV.trans inf_le_left) (inf_le_left.trans hE) ?_
      apply le_iInf
      intro s
      rw [← deduction,namedRuleProbabilitySublevel_mem]
      let Ξ := Δ ⊓ (((s ∈ᴮ d.training) ⊓ (s ∈ᴮ At)ᶜ) ⊓ (s ∈ᴮ E)ᶜ)
      have hS : Ξ ≤ s ∈ᴮ d.training := inf_le_right.trans (inf_le_left.trans inf_le_left)
      have hDS : Ξ ≤ D s := le_inf (le_inf (inf_le_left.trans inf_le_left)
        (inf_le_right.trans inf_le_left)) (inf_le_right.trans inf_le_right)
      have hB := namedMeasuredEventBelow_congr (q := q) (hDS.trans (hD s).2)
      have hAt : Ξ ≤ biimp (s ∈ᴮ V) ((s ∈ᴮ d.training) ⊓
          namedMeasuredEventBelow d q (namedRelationSection d.testing R s)) :=
        inf_le_left.trans ((hV.trans inf_le_right).trans (iInf_le _ s))
      apply le_inf
      · rw [← deduction]
        have hX : Ξ ⊓ ((s ∈ᴮ d.training) ⊓ namedMeasuredEventBelow d q (namedModelSuccessSection d g t s)) ≤
            namedMeasuredEventBelow d q (namedRelationSection d.testing R s) :=
          (le_inf (inf_le_left.trans (hB.trans biimp_mp)) (inf_le_right.trans inf_le_right)).trans bv_imp_elim
        exact (le_inf (inf_le_left.trans (hAt.trans biimp_mpr)) (le_inf (inf_le_left.trans hS) hX)).trans bv_imp_elim
      · rw [← deduction]
        have hX : Ξ ⊓ (s ∈ᴮ V) ≤ (s ∈ᴮ d.training) ⊓
            namedMeasuredEventBelow d q (namedRelationSection d.testing R s) :=
          (le_inf (inf_le_left.trans (hAt.trans biimp_mp)) inf_le_right).trans bv_imp_elim
        exact le_inf (hX.trans inf_le_left) ((le_inf (inf_le_left.trans (hB.trans biimp_mpr))
          (hX.trans inf_le_right)).trans bv_imp_elim)
    · apply le_iInf
      intro s
      rw [namedRuleProbabilitySublevel_mem]
      simp only [modelSuccessProbability_lookup]
      change Δ ≤ biimp ((s ∈ᴮ d.training) ⊓ namedMeasuredEventBelow d q (namedModelSuccessSection d g t s))
        ((s ∈ᴮ d.training) ⊓ namedMeasuredEventBelow d q (namedModelSuccessSection d g t s))
      exact le_inf (deduction.mp inf_le_right) (deduction.mp inf_le_right)

#print axioms modelMixedRule_targetwise_admissible

end A4CH


