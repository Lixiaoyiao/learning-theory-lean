import A4CHAtomicFiberLift
import A4CHMixedSections
import A4CHNamedFiniteCutLaw

/-! An atomic training/observation table lookup determines the actual
successful test section in the manuscript's risk formula. -/

open Lattice A4Borel A4SectionRisk
open scoped Flypitch bSet

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

abbrev atomicFibreLabel (d : ModelRiskCutNames B) (t s x y : bSet B) : B :=
  bSet.pair (bSet.pair t (bSet.pair s x)) y ∈ᴮ d.labelGraph

abbrev atomicFibreObs (d : ModelRiskCutNames B) (t s x a : bSet B) : B :=
  bSet.pair (bSet.pair t (bSet.pair s x)) a ∈ᴮ d.obsGraph

def atomicFibreObservation (d : ModelRiskCutNames B) (t s a : bSet B) : B :=
  ⨅ x : bSet B, (x ∈ᴮ d.testing) ⟹ atomicFibreObs d t s x a

def namedFibreRuleSuccess (d : ModelRiskCutNames B) (t s f : bSet B) : bSet B :=
  bSet.subset.mk (u := d.testing) (fun k =>
    ⨆ y : bSet B, (y ∈ᴮ d.labelCarrier) ⊓
      (atomicFibreLabel d t s (d.testing.func k) y ⊓ (bSet.pair (d.testing.func k) y ∈ᴮ f)))

theorem namedFibreRuleSuccess_mem (d : ModelRiskCutNames B) (t s f x : bSet B) :
    (x ∈ᴮ namedFibreRuleSuccess d t s f) = (x ∈ᴮ d.testing) ⊓
      ⨆ y : bSet B, (y ∈ᴮ d.labelCarrier) ⊓
        (atomicFibreLabel d t s x y ⊓ (bSet.pair x y ∈ᴮ f)) := by
  unfold namedFibreRuleSuccess
  refine comprehension_mem_value d.testing (fun x => ⨆ y : bSet B, (y ∈ᴮ d.labelCarrier) ⊓
    (atomicFibreLabel d t s x y ⊓ (bSet.pair x y ∈ᴮ f))) ?_ x
  apply bSet.B_ext_iSup
  intro y
  apply bSet.B_ext_inf bSet.B_ext_const
  apply bSet.B_ext_inf _ bSet.B_ext_pair_mem_left
  exact bSet.B_ext_term (fun k => bSet.pair k y ∈ᴮ d.labelGraph) (fun x => bSet.pair t (bSet.pair s x))
    bSet.B_ext_pair_mem_left (fun h => bSet.pair_congr bSet.bv_refl (bSet.pair_congr bSet.bv_refl h))

/-- The lift has the selected test-fiber rule's exact successes, when
the observed training tuple is fixed across test points. -/
theorem namedAtomicFiberLift_success_eq {Γ : B} (d : ModelRiskCutNames B) (T t s a f : bSet B)
    (hT : Γ ≤ bSet.is_func T) (hObs : Γ ≤ bSet.is_func d.obsGraph)
    (hs : Γ ≤ s ∈ᴮ d.training) (ha : Γ ≤ a ∈ᴮ d.obsCarrier)
    (hRow : Γ ≤ atomicFibreObservation d t s a)
    (hf : Γ ≤ bSet.pair (bSet.pair s a) f ∈ᴮ T) :
    Γ ≤ namedModelSuccessSection d (namedAtomicFiberLift (modelDecisionDomain d) d.labelCarrier T) t s =ᴮ
      namedFibreRuleSuccess d t s f := by
  let F := namedAtomicFiberLift (modelDecisionDomain d) d.labelCarrier T
  let P := namedModelSuccessSection d F t s
  let Q := namedFibreRuleSuccess d t s f
  apply namedSet_eq_of_pointwise_iff
  intro x
  rw [show (x ∈ᴮ P) = (x ∈ᴮ d.testing) ⊓
    successAtValue F d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s x from namedModelSuccessSection_mem ..,
    show (x ∈ᴮ Q) = _ from namedFibreRuleSuccess_mem ..,← inf_assoc,← inf_assoc]
  let Δ := Γ ⊓ (x ∈ᴮ d.testing)
  have hΓ : Δ ≤ Γ := inf_le_left
  have hx : Δ ≤ x ∈ᴮ d.testing := inf_le_right
  have hLook : Δ ≤ atomicFibreObs d t s x a :=
    (le_inf (hΓ.trans (hRow.trans (iInf_le _ x))) hx).trans bv_imp_elim
  unfold successAtValue
  apply le_antisymm
  · refine le_inf inf_le_left ?_
    rw [inf_iSup_eq']
    apply iSup_le
    intro b
    simp only [inf_iSup_eq']
    apply iSup_le
    intro y
    let Θ := Δ ⊓ ((b ∈ᴮ d.obsCarrier) ⊓
      ((y ∈ᴮ d.labelCarrier) ⊓ ((atomicFibreObs d t s x b ⊓ atomicFibreLabel d t s x y) ⊓
        (bSet.pair (bSet.pair (bSet.pair s x) b) y ∈ᴮ F))))
    change Θ ≤ _
    have hΘ : Θ ≤ Γ := inf_le_left.trans hΓ
    have hY : Θ ≤ y ∈ᴮ d.labelCarrier := inf_le_right.trans (inf_le_right.trans inf_le_left)
    have hInfo : Θ ≤ (atomicFibreObs d t s x b ⊓ atomicFibreLabel d t s x y) ⊓
        (bSet.pair (bSet.pair (bSet.pair s x) b) y ∈ᴮ F) := inf_le_right.trans (inf_le_right.trans inf_le_right)
    have hba : Θ ≤ b =ᴮ a := bSet.eq_of_is_func_of_eq (hΘ.trans hObs) bSet.bv_refl
      (hInfo.trans (inf_le_left.trans inf_le_left)) (inf_le_left.trans hLook)
    let k := bSet.pair (bSet.pair s x) b
    have hk : Θ ≤ k ∈ᴮ modelDecisionDomain d := bSet.prod_mem
      (bSet.prod_mem (hΘ.trans hs) (inf_le_left.trans hx)) (inf_le_right.trans inf_le_left)
    have he := namedAtomicFiberLift_lookup (hΘ.trans hT) (bSet.pair_congr bSet.bv_refl hba) hk hY (hΘ.trans hf)
    have hout : Θ ≤ bSet.pair x y ∈ᴮ f :=
      ((le_inf le_rfl (hInfo.trans inf_le_right)).trans_eq he).trans inf_le_right
    exact le_iSup_of_le y (le_inf hY (le_inf (hInfo.trans (inf_le_left.trans inf_le_right)) hout))
  · apply le_inf inf_le_left
    rw [inf_iSup_eq']
    apply iSup_le
    intro y
    let Θ := Δ ⊓ ((y ∈ᴮ d.labelCarrier) ⊓ (atomicFibreLabel d t s x y ⊓ (bSet.pair x y ∈ᴮ f)))
    have hΘ : Θ ≤ Γ := inf_le_left.trans hΓ
    let k := bSet.pair (bSet.pair s x) a
    have hk : Θ ≤ k ∈ᴮ modelDecisionDomain d := bSet.prod_mem
      (bSet.prod_mem (hΘ.trans hs) (inf_le_left.trans hx)) (hΘ.trans ha)
    have hy : Θ ≤ y ∈ᴮ d.labelCarrier := inf_le_right.trans inf_le_left
    have hr := namedAtomicFiberLift_lookup (hΘ.trans hT) bSet.bv_refl hk hy (hΘ.trans hf)
    have hOut : Θ ≤ bSet.pair k y ∈ᴮ F :=
      ((le_inf le_rfl (inf_le_right.trans (inf_le_right.trans inf_le_right))).trans_eq hr.symm).trans inf_le_right
    exact le_iSup_of_le a (le_inf (hΘ.trans ha) (le_iSup_of_le y (le_inf hy
      (le_inf (le_inf (inf_le_left.trans hLook) (inf_le_right.trans (inf_le_right.trans inf_le_left))) hOut))))

#print axioms namedAtomicFiberLift_success_eq

end A4CH
