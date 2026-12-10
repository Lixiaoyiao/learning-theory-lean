import A4CHMixedPredictor

/-! Materialize successful sections of the mixed predictor in the
actual test-first decision model, with exact branch semantics. -/

open Lattice A4Borel A4SectionRisk
open scoped Flypitch bSet

noncomputable section

namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem lookup_ext {F : bSet B → bSet B} (R y : bSet B)
    (hF : ∀ u v, (u =ᴮ v) ≤ F u =ᴮ F v) :
    bSet.B_ext (fun x => bSet.pair (F x) y ∈ᴮ R) :=
  bSet.B_ext_term (fun p => bSet.pair p y ∈ᴮ R) F bSet.B_ext_pair_mem_left (fun h => h.trans (hF _ _))

theorem modelSuccessAt_test_ext (d : ModelRiskCutNames B) (rule t s : bSet B) :
    bSet.B_ext (successAtValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s) := by
  unfold successAtValue
  have hk (u v : bSet B) : (u =ᴮ v) ≤ bSet.pair t (bSet.pair s u) =ᴮ bSet.pair t (bSet.pair s v) :=
    bSet.pair_congr bSet.bv_refl (bSet.pair_congr bSet.bv_refl le_rfl)
  have hr (a u v : bSet B) : (u =ᴮ v) ≤ bSet.pair (bSet.pair s u) a =ᴮ bSet.pair (bSet.pair s v) a :=
    bSet.pair_congr (bSet.pair_congr bSet.bv_refl le_rfl) bSet.bv_refl
  exact bSet.B_ext_iSup (h := fun a => bSet.B_ext_inf bSet.B_ext_const
    (bSet.B_ext_iSup (h := fun y => bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_inf
      (bSet.B_ext_inf (lookup_ext d.obsGraph a hk) (lookup_ext d.labelGraph y hk))
      (lookup_ext rule y (hr a))))))

def namedModelSuccessSection (d : ModelRiskCutNames B) (rule t s : bSet B) : bSet B :=
  bSet.subset.mk (u := d.testing) (fun k =>
    successAtValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s (d.testing.func k))

theorem namedModelSuccessSection_mem (d : ModelRiskCutNames B) (rule t s x : bSet B) :
    (x ∈ᴮ namedModelSuccessSection d rule t s) = (x ∈ᴮ d.testing) ⊓
      successAtValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s x :=
  comprehension_mem_value _ _ (modelSuccessAt_test_ext d rule t s) x

theorem modelSuccessSection_formula (d : ModelRiskCutNames B) (rule t s E : bSet B) :
    successSectionValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s d.testing E =
      (E =ᴮ namedModelSuccessSection d rule t s) := by
  unfold successSectionValue
  simp_rw [← namedModelSuccessSection_mem d rule t s]
  apply le_antisymm
  · apply bSet.subset_ext
    · rw [bSet.subset_unfold']
      exact le_iInf (fun x => (iInf_le _ x).trans inf_le_left)
    · rw [bSet.subset_unfold']
      exact le_iInf (fun x => (iInf_le _ x).trans inf_le_right)
  · apply le_iInf
    intro x
    exact le_inf (deduction.mp (bSet.B_ext_mem_right E (namedModelSuccessSection d rule t s)))
      (deduction.mp ((le_inf (bSet.bv_symm inf_le_left) inf_le_right).trans
        (bSet.B_ext_mem_right (namedModelSuccessSection d rule t s) E)))

theorem modelSuccessProbability_lookup (d : ModelRiskCutNames B) (rule t s p : bSet B) :
    sectionProbabilityValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s d.testing d.testMeasure p =
      (bSet.pair (namedModelSuccessSection d rule t s) p ∈ᴮ d.testMeasure) := by
  unfold sectionProbabilityValue
  simp only [modelSuccessSection_formula]
  apply le_antisymm
  · apply iSup_le
    intro E
    exact (bSet.B_ext_pair_mem_left E (namedModelSuccessSection d rule t s))
  · exact le_iSup_of_le (namedModelSuccessSection d rule t s) (le_inf bSet.bv_refl le_rfl)

abbrev modelDecisionDomain (d : ModelRiskCutNames B) : bSet B :=
  bSet.prod (bSet.prod d.training d.testing) d.obsCarrier

abbrev modelMixedRule (d : ModelRiskCutNames B) (atoms atomic diffuse : bSet B) : bSet B :=
  namedMixedPredictor (modelDecisionDomain d) d.labelCarrier atoms atomic diffuse

private theorem namedMixedLookup_cond {Γ : B} (D Y atoms atomic diffuse q y : bSet B) (b : Bool)
    (hq : Γ ≤ q ∈ᴮ D) (hy : Γ ≤ y ∈ᴮ Y)
    (hCond : Γ ≤ if b then atomicDecisionCase atoms q else (atomicDecisionCase atoms q)ᶜ) :
    Γ ⊓ (bSet.pair q y ∈ᴮ namedMixedPredictor D Y atoms atomic diffuse) =
      Γ ⊓ (bSet.pair q y ∈ᴮ if b then atomic else diffuse) := by
  rw [namedMixedPredictor_pair]
  let e := atomicDecisionCase atoms q
  let a := bSet.pair q y ∈ᴮ atomic
  let d := bSet.pair q y ∈ᴮ diffuse
  change Γ ⊓ (((q ∈ᴮ D) ⊓ (y ∈ᴮ Y)) ⊓ ((e ⊓ a) ⊔ (eᶜ ⊓ d))) =
    Γ ⊓ (bSet.pair q y ∈ᴮ if b then atomic else diffuse)
  rw [← inf_assoc,inf_eq_left.mpr (le_inf hq hy),inf_sup_left]
  cases b
  · have hNo : Γ ⊓ (e ⊓ a) = ⊥ :=
      bot_unique ((le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans hCond)).trans_eq inf_compl_eq_bot)
    rw [hNo,bot_sup_eq,← inf_assoc,inf_eq_left.mpr (show Γ ≤ eᶜ from hCond)]
    rfl
  · have hNo : Γ ⊓ (eᶜ ⊓ d) = ⊥ :=
      bot_unique ((le_inf (inf_le_left.trans hCond) (inf_le_right.trans inf_le_left)).trans_eq inf_compl_eq_bot)
    rw [hNo,sup_bot_eq,← inf_assoc,inf_eq_left.mpr (show Γ ≤ e from hCond)]
    rfl

theorem namedModelSuccessSection_mixed_eq {Γ : B} (d : ModelRiskCutNames B)
    (atoms atomic diffuse t s : bSet B) (b : Bool) (hs : Γ ≤ s ∈ᴮ d.training)
    (hCond : Γ ≤ if b then s ∈ᴮ atoms else (s ∈ᴮ atoms)ᶜ) :
    Γ ≤ namedModelSuccessSection d (modelMixedRule d atoms atomic diffuse) t s =ᴮ
      namedModelSuccessSection d (if b then atomic else diffuse) t s := by
  let M := modelMixedRule d atoms atomic diffuse
  let R := if b then atomic else diffuse
  have succEq (x : bSet B) :
      (Γ ⊓ (x ∈ᴮ d.testing)) ⊓ successAtValue M d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s x =
        (Γ ⊓ (x ∈ᴮ d.testing)) ⊓ successAtValue R d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s x := by
    unfold successAtValue
    simp only [inf_iSup_eq']
    apply iSup_congr
    intro a
    apply iSup_congr
    intro y
    let k := bSet.pair t (bSet.pair s x)
    let q := bSet.pair (bSet.pair s x) a
    let Δ := ((Γ ⊓ (x ∈ᴮ d.testing)) ⊓ (a ∈ᴮ d.obsCarrier)) ⊓
      ((y ∈ᴮ d.labelCarrier) ⊓ ((bSet.pair k a ∈ᴮ d.obsGraph) ⊓ (bSet.pair k y ∈ᴮ d.labelGraph)))

    have hΓ : Δ ≤ Γ := inf_le_left.trans (inf_le_left.trans inf_le_left)
    have hD : Δ ≤ q ∈ᴮ modelDecisionDomain d := bSet.prod_mem (bSet.prod_mem (hΓ.trans hs)
      (inf_le_left.trans (inf_le_left.trans inf_le_right))) (inf_le_left.trans inf_le_right)
    have hc : Δ ≤ if b then atomicDecisionCase atoms q else (atomicDecisionCase atoms q)ᶜ := by
      rw [atomicDecisionCase_on_key]
      exact hΓ.trans hCond
    calc
      _ = Δ ⊓ (bSet.pair q y ∈ᴮ M) := by unfold Δ k q; ac_rfl
      _ = Δ ⊓ (bSet.pair q y ∈ᴮ R) :=
        namedMixedLookup_cond _ _ atoms atomic diffuse q y b hD (inf_le_right.trans inf_le_left) hc
      _ = _ := by unfold Δ k q; ac_rfl
  apply bSet.subset_ext
  · rw [bSet.subset_unfold']
    apply le_iInf
    intro x
    rw [← deduction,namedModelSuccessSection_mem,namedModelSuccessSection_mem,← inf_assoc,succEq x,inf_assoc]
    exact inf_le_right
  · rw [bSet.subset_unfold']
    apply le_iInf
    intro x
    rw [← deduction,namedModelSuccessSection_mem,namedModelSuccessSection_mem,← inf_assoc,← succEq x,inf_assoc]
    exact inf_le_right

#print axioms modelSuccessProbability_lookup
#print axioms namedModelSuccessSection_mixed_eq

end A4CH

