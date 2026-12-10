import A4CHDiffusePrefixRiskSuccess

/-! The actual joint predictor uses exactly the atomic branch on named
atomic training records and the diffuse branch on all other records. -/

open Lattice A4Borel A4SectionRisk
open scoped Flypitch bSet

noncomputable section

namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- The atomic branch reads the training component of the decision key. -/
def atomicDecisionCase (atoms q : bSet B) : B :=
  ⨆ s : bSet B, (s ∈ᴮ atoms) ⊓
    ⨆ x : bSet B, ⨆ a : bSet B, q =ᴮ bSet.pair (bSet.pair s x) a

theorem atomicDecisionCase_ext (atoms : bSet B) : bSet.B_ext (atomicDecisionCase atoms) :=
  bSet.B_ext_iSup (h := fun _ => bSet.B_ext_inf bSet.B_ext_const (bSet.B_ext_iSup (h := fun _ =>
    bSet.B_ext_iSup (h := fun _ => bSet.B_ext_bv_eq_left))))

theorem atomicDecisionCase_on_key (atoms s x a : bSet B) :
    atomicDecisionCase atoms (bSet.pair (bSet.pair s x) a) = s ∈ᴮ atoms := by
  apply le_antisymm
  · apply iSup_le
    intro t
    rw [inf_iSup_eq']
    apply iSup_le
    intro y
    rw [inf_iSup_eq']
    apply iSup_le
    intro b
    exact bSet.mem_congr (bSet.bv_symm (inf_le_right.trans
      (bSet.eq_of_eq_pair_left.trans bSet.eq_of_eq_pair_left))) bSet.bv_refl inf_le_left
  · exact le_iSup_of_le s (le_inf le_rfl (le_iSup_of_le x (le_iSup_of_le a bSet.bv_refl)))

private def gluedPrediction (atoms atomic diffuse q y : bSet B) : B :=
  (atomicDecisionCase atoms q ⊓ (bSet.pair q y ∈ᴮ atomic)) ⊔
  ((atomicDecisionCase atoms q)ᶜ ⊓ (bSet.pair q y ∈ᴮ diffuse))

def namedMixedPredictor (D Y atoms atomic diffuse : bSet B) : bSet B :=
  namedPairRelation D Y (gluedPrediction atoms atomic diffuse)

theorem namedMixedPredictor_pair (D Y atoms atomic diffuse q y : bSet B) :
    (bSet.pair q y ∈ᴮ namedMixedPredictor D Y atoms atomic diffuse) =
      ((q ∈ᴮ D) ⊓ (y ∈ᴮ Y)) ⊓ gluedPrediction atoms atomic diffuse q y := by
  unfold namedMixedPredictor
  apply namedPairRelation_mem
  · intro z
    unfold gluedPrediction
    exact bSet.B_ext_sup (h₁ := bSet.B_ext_inf (atomicDecisionCase_ext atoms) bSet.B_ext_pair_mem_left)
      (h₂ := bSet.B_ext_inf (bSet.B_ext_neg (h := atomicDecisionCase_ext atoms)) bSet.B_ext_pair_mem_left)
  · intro s
    unfold gluedPrediction
    exact bSet.B_ext_sup (h₁ := bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_right)
      (h₂ := bSet.B_ext_inf bSet.B_ext_const bSet.B_ext_pair_mem_right)

private theorem gluedPrediction_single {Γ : B} {atoms atomic diffuse q y z : bSet B}
    (hA : Γ ≤ bSet.is_func atomic) (hD : Γ ≤ bSet.is_func diffuse)
    (hY : Γ ≤ gluedPrediction atoms atomic diffuse q y)
    (hZ : Γ ≤ gluedPrediction atoms atomic diffuse q z) : Γ ≤ y =ᴮ z := by
  let a := atomicDecisionCase atoms q
  let A₁ := bSet.pair q y ∈ᴮ atomic
  let A₂ := bSet.pair q z ∈ᴮ atomic
  let D₁ := bSet.pair q y ∈ᴮ diffuse
  let D₂ := bSet.pair q z ∈ᴮ diffuse
  have h : Γ ≤ ((a ⊓ A₁) ⊔ (aᶜ ⊓ D₁)) ⊓ ((a ⊓ A₂) ⊔ (aᶜ ⊓ D₂)) := le_inf hY hZ
  refine (le_inf le_rfl h).trans ?_
  simp only [inf_sup_left,inf_sup_right]
  apply sup_le
  · apply sup_le
    · exact bSet.eq_of_is_func_of_eq (inf_le_left.trans hA) bSet.bv_refl
        (inf_le_right.trans (inf_le_left.trans inf_le_right))
        (inf_le_right.trans (inf_le_right.trans inf_le_right))
    · exact ((le_inf (inf_le_right.trans (inf_le_right.trans inf_le_left))
        (inf_le_right.trans (inf_le_left.trans inf_le_left))).trans_eq inf_compl_eq_bot).trans bot_le
  · apply sup_le
    · exact ((le_inf (inf_le_right.trans (inf_le_left.trans inf_le_left))
        (inf_le_right.trans (inf_le_right.trans inf_le_left))).trans_eq inf_compl_eq_bot).trans bot_le
    · exact bSet.eq_of_is_func_of_eq (inf_le_left.trans hD) bSet.bv_refl
        (inf_le_right.trans (inf_le_left.trans inf_le_right))
        (inf_le_right.trans (inf_le_right.trans inf_le_right))

/-- Combining the two actual graph rules preserves totality at every
typed key. Each component needs totality only on its own branch. -/
theorem namedMixedPredictor_is_function {Γ : B} (D Y atoms atomic diffuse : bSet B)
    (hAtomic : Γ ≤ bSet.is_func atomic) (hDiffuse : Γ ≤ bSet.is_func diffuse)
    (hA : Γ ≤ ⨅ q : bSet B, ((q ∈ᴮ D) ⊓ atomicDecisionCase atoms q) ⟹
      ⨆ y : bSet B, (y ∈ᴮ Y) ⊓ (bSet.pair q y ∈ᴮ atomic))
    (hD : Γ ≤ ⨅ q : bSet B, ((q ∈ᴮ D) ⊓ (atomicDecisionCase atoms q)ᶜ) ⟹
      ⨆ y : bSet B, (y ∈ᴮ Y) ⊓ (bSet.pair q y ∈ᴮ diffuse)) :
    Γ ≤ bSet.is_function D Y (namedMixedPredictor D Y atoms atomic diffuse) := by
  let G := namedMixedPredictor D Y atoms atomic diffuse
  let P := gluedPrediction atoms atomic diffuse
  have hMem (q y : bSet B) : (bSet.pair q y ∈ᴮ G) = ((q ∈ᴮ D) ⊓ (y ∈ᴮ Y)) ⊓ P q y :=
    namedMixedPredictor_pair D Y atoms atomic diffuse q y
  refine le_inf (le_inf ?_ ?_) bSet.subset.mk_subset
  · apply le_iInf
    intro q
    apply le_iInf
    intro r
    apply le_iInf
    intro y
    apply le_iInf
    intro z
    rw [← deduction,← deduction]
    let Δ := (Γ ⊓ ((bSet.pair q y ∈ᴮ G) ⊓ (bSet.pair r z ∈ᴮ G))) ⊓ (q =ᴮ r)
    have hΓ : Δ ≤ Γ := inf_le_left.trans inf_le_left
    have hy : Δ ≤ bSet.pair q y ∈ᴮ G := inf_le_left.trans (inf_le_right.trans inf_le_left)
    have hz : Δ ≤ bSet.pair q z ∈ᴮ G := (le_inf (bSet.bv_symm inf_le_right)
      (inf_le_left.trans (inf_le_right.trans inf_le_right))).trans (bSet.B_ext_pair_mem_left r q)
    rw [hMem] at hy hz
    exact gluedPrediction_single (hΓ.trans hAtomic) (hΓ.trans hDiffuse) (hy.trans inf_le_right) (hz.trans inf_le_right)
  · apply le_iInf
    intro q
    rw [← deduction]
    let Δ := Γ ⊓ (q ∈ᴮ D)
    let e := atomicDecisionCase atoms q
    have he : Δ = (Δ ⊓ e) ⊔ (Δ ⊓ eᶜ) := by rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
    change Δ ≤ _
    rw [he]
    apply sup_le
    · have hEx : Δ ⊓ e ≤ ⨆ y : bSet B, (y ∈ᴮ Y) ⊓ (bSet.pair q y ∈ᴮ atomic) :=
        (le_inf (inf_le_left.trans (inf_le_left.trans (hA.trans (iInf_le _ q))))
          (le_inf (inf_le_left.trans inf_le_right) inf_le_right)).trans bv_imp_elim
      refine (le_inf le_rfl hEx).trans ?_
      rw [inf_iSup_eq']
      apply iSup_le
      intro y
      apply le_iSup_of_le y
      rw [hMem]
      exact le_inf (inf_le_right.trans inf_le_left) (le_inf (le_inf
        (inf_le_left.trans (inf_le_left.trans inf_le_right)) (inf_le_right.trans inf_le_left))
        ((le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)).trans le_sup_left))
    · have hEx : Δ ⊓ eᶜ ≤ ⨆ y : bSet B, (y ∈ᴮ Y) ⊓ (bSet.pair q y ∈ᴮ diffuse) :=
        (le_inf (inf_le_left.trans (inf_le_left.trans (hD.trans (iInf_le _ q))))
          (le_inf (inf_le_left.trans inf_le_right) inf_le_right)).trans bv_imp_elim
      refine (le_inf le_rfl hEx).trans ?_
      rw [inf_iSup_eq']
      apply iSup_le
      intro y
      apply le_iSup_of_le y
      rw [hMem]
      exact le_inf (inf_le_right.trans inf_le_left) (le_inf (le_inf
        (inf_le_left.trans (inf_le_left.trans inf_le_right)) (inf_le_right.trans inf_le_left))
        ((le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)).trans le_sup_right))

/-- Empty training tuples never enter the diffuse branch. -/
theorem diffuseTrainingValue_zero (X atoms training : bSet B) :
    diffuseTrainingValue X atoms training 0 = ⊥ := by
  unfold diffuseTrainingValue
  apply le_antisymm (iSup_le fun i => Fin.elim0 i) bot_le

#print axioms namedMixedPredictor_is_function
#print axioms diffuseTrainingValue_zero

end A4CH
