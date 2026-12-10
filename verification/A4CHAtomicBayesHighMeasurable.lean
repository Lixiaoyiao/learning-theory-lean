import A4CHAtomicBayesBranchProduct

/-! A training-only observed transcript preserves the measurable
test section of each actual high event after restriction. -/

open Lattice A4Borel A4SectionRisk
open scoped Flypitch bSet

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem namedAtomicObservedRow_sigma {Γ : B} (d : ModelRiskCutNames B) (t s a H : bSet B)
    (hSigma : Γ ≤ sigmaFamilyValue d.testing d.testComplete)
    (hObs : Γ ≤ bSet.is_func d.obsGraph)
    (hE : Γ ≤ namedRelationSection d.testing H s ∈ᴮ d.testComplete)
    (hConst : Γ ≤ ⨆ b : bSet B, (b ∈ᴮ d.obsCarrier) ⊓ atomicFibreObservation d t s b) :
    Γ ≤ namedAtomicObservedRow d t s a H ∈ᴮ d.testComplete := by
  let P := namedAtomicObservedRow d t s a H
  let E := namedRelationSection d.testing H s
  refine (le_inf le_rfl hConst).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro b
  let D := Γ ⊓ ((b ∈ᴮ d.obsCarrier) ⊓ atomicFibreObservation d t s b)
  let e := a =ᴮ b
  have hD : D = (D ⊓ e) ⊔ (D ⊓ eᶜ) := by rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
  change D ≤ P ∈ᴮ d.testComplete
  rw [hD]
  apply sup_le
  · have he : D ⊓ e ≤ P =ᴮ E := by
      apply bSet.subset_ext
      · apply namedEvent_subset_of_mem
        intro x
        rw [namedAtomicObservedRow_mem,namedRelationSection_mem]
        exact le_inf (inf_le_right.trans inf_le_left) (inf_le_right.trans (inf_le_right.trans inf_le_left))
      · apply namedEvent_subset_of_mem
        intro x
        rw [namedAtomicObservedRow_mem,namedRelationSection_mem]
        let K := (D ⊓ e) ⊓ ((x ∈ᴮ d.testing) ⊓ (bSet.pair s x ∈ᴮ H))
        have h : K ≤ atomicFibreObs d t s x b :=
          (le_inf (inf_le_left.trans (inf_le_left.trans (inf_le_right.trans (inf_le_right.trans (iInf_le _ x)))))
            (inf_le_right.trans inf_le_left)).trans bv_imp_elim
        exact le_inf (inf_le_right.trans inf_le_left) (le_inf (inf_le_right.trans inf_le_right)
          (bSet.mem_congr (bSet.pair_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans inf_le_right))) bSet.bv_refl h))
    exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl (inf_le_left.trans (inf_le_left.trans hE))
  · have he : D ⊓ eᶜ ≤ P ⊆ᴮ (∅ : bSet B) := by
      apply namedEvent_subset_of_mem
      intro x
      rw [namedAtomicObservedRow_mem]
      let K := (D ⊓ eᶜ) ⊓ ((x ∈ᴮ d.testing) ⊓ ((bSet.pair s x ∈ᴮ H) ⊓ atomicFibreObs d t s x a))
      have hx : K ≤ x ∈ᴮ d.testing := inf_le_right.trans inf_le_left
      have h : K ≤ atomicFibreObs d t s x b :=
        (le_inf (inf_le_left.trans (inf_le_left.trans (inf_le_right.trans (inf_le_right.trans (iInf_le _ x))))) hx).trans bv_imp_elim
      have he : K ≤ e := bSet.eq_of_is_func_of_eq
        (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans hObs))) bSet.bv_refl
        (inf_le_right.trans (inf_le_right.trans inf_le_right)) h
      exact ((le_inf he (inf_le_left.trans inf_le_right)).trans_eq inf_compl_eq_bot).trans bot_le
    have hempty : Γ ≤ (∅ : bSet B) ∈ᴮ d.testComplete := hSigma.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))
    exact bSet.mem_congr (bSet.subset_ext bSet.empty_subset he) bSet.bv_refl (inf_le_left.trans (inf_le_left.trans hempty))

theorem namedAtomicBayesHighGraph_sections_sigma {Γ : B} (d : ModelRiskCutNames B)
    (t H : OmegaScoreIndex B → bSet B) (s a : bSet B)
    (hSigma : Γ ≤ sigmaFamilyValue d.testing d.testComplete)
    (hObs : Γ ≤ bSet.is_func d.obsGraph)
    (hE : ∀ i, Γ ≤ namedRelationSection d.testing (H i) s ∈ᴮ d.testComplete)
    (hConst : ∀ i, Γ ≤ ⨆ b : bSet B, (b ∈ᴮ d.obsCarrier) ⊓ atomicFibreObservation d (t i) s b) :
    Γ ≤ ⨅ j : bSet B, (j ∈ᴮ omegaOne) ⟹
      (namedRelationSection d.testing (namedAtomicBayesHighGraph d t H s a) j ∈ᴮ d.testComplete) := by
  let R := namedAtomicBayesHighGraph d t H s a
  apply omegaOne_forall_of_checked (fun j => namedRelationSection d.testing R j ∈ᴮ d.testComplete)
  · intro j k
    apply bSet.mem_congr _ bSet.bv_refl inf_le_right
    have step (j k : bSet B) (h : (j =ᴮ k) ⊓ (namedRelationSection d.testing R j ∈ᴮ d.testComplete) ≤ j =ᴮ k) :
        (j =ᴮ k) ⊓ (namedRelationSection d.testing R j ∈ᴮ d.testComplete) ≤
          namedRelationSection d.testing R j ⊆ᴮ namedRelationSection d.testing R k := by
      apply namedEvent_subset_of_mem
      intro x
      rw [namedRelationSection_mem,namedRelationSection_mem]
      exact le_inf (inf_le_right.trans inf_le_left) (bSet.mem_congr
        (bSet.pair_congr (inf_le_left.trans h) bSet.bv_refl) bSet.bv_refl (inf_le_right.trans inf_le_right))
    apply bSet.subset_ext (step j k inf_le_left)
    apply namedEvent_subset_of_mem
    intro x
    rw [namedRelationSection_mem,namedRelationSection_mem]
    exact le_inf (inf_le_right.trans inf_le_left) (bSet.mem_congr
      (bSet.pair_congr (bSet.bv_symm (inf_le_left.trans inf_le_left)) bSet.bv_refl)
      bSet.bv_refl (inf_le_right.trans inf_le_right))
  · intro i
    have he : Γ ≤ namedRelationSection d.testing R ((omegaOne : bSet B).func i) =ᴮ namedAtomicObservedRow d (t i) s a (H i) := by
      apply namedSet_eq_of_pointwise_iff
      intro x
      rw [namedRelationSection_mem,show (bSet.pair ((omegaOne : bSet B).func i) x ∈ᴮ R) = _ from
        namedAtomicBayesHighGraph_lookup d t H s a x i,namedAtomicObservedRow_mem]
      simp only [inf_left_idem]
    exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl (namedAtomicObservedRow_sigma d _ _ _ _ hSigma hObs (hE i) (hConst i))

#print axioms namedAtomicBayesHighGraph_sections_sigma

end A4CH
