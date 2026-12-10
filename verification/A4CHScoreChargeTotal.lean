import A4CHCompatibleCutFamily
import A4CHNamedReferenceGraph

/-! Extend the score family to every model event name. Off the event's
measurable condition use the empty event. The extension preserves the
actual probability graph, including its countable-additivity clauses. -/

open A4BooleanReal A4Borel Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def totalScoreEvent {Γ : B} {σ : bSet B} (h0 : Γ ≤ (∅ : bSet B) ∈ᴮ σ) (U : bSet B) :
    ScoreEvent Γ σ := by
  let d := U ∈ᴮ σ
  let V := bSet.two_term_mixture d dᶜ inf_compl_eq_bot U (∅ : bSet B)
  have h := bSet.mixing_lemma_two_term d dᶜ inf_compl_eq_bot U (∅ : bSet B)
  refine ⟨V,?_⟩
  have hs : Γ = (Γ ⊓ d) ⊔ (Γ ⊓ dᶜ) := by rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
  rw [hs]
  exact sup_le
    (bSet.mem_congr (bSet.bv_symm (inf_le_right.trans h.1)) bSet.bv_refl inf_le_right)
    (bSet.mem_congr (bSet.bv_symm (inf_le_right.trans h.2)) bSet.bv_refl (inf_le_left.trans h0))

theorem totalScoreEvent_eq {Γ D : B} {σ U : bSet B} (h0 : Γ ≤ (∅ : bSet B) ∈ᴮ σ)
    (hU : D ≤ U ∈ᴮ σ) : D ≤ (totalScoreEvent h0 U).val =ᴮ U :=
  hU.trans (bSet.mixing_lemma_two_term (U ∈ᴮ σ) (U ∈ᴮ σ)ᶜ inf_compl_eq_bot U (∅ : bSet B)).1

private theorem totalScoreEvent_eq_empty {Γ D : B} {σ U : bSet B} (h0 : Γ ≤ (∅ : bSet B) ∈ᴮ σ)
    (hU : D ≤ (U ∈ᴮ σ)ᶜ) : D ≤ (totalScoreEvent h0 U).val =ᴮ (∅ : bSet B) :=
  hU.trans (bSet.mixing_lemma_two_term (U ∈ᴮ σ) (U ∈ᴮ σ)ᶜ inf_compl_eq_bot U (∅ : bSet B)).2

theorem totalScoreEvent_congr {Γ D : B} {σ U V : bSet B} (h0 : Γ ≤ (∅ : bSet B) ∈ᴮ σ)
    (he : D ≤ U =ᴮ V) : D ≤ (totalScoreEvent h0 U).val =ᴮ (totalScoreEvent h0 V).val := by
  let u := U ∈ᴮ σ
  have heq : D = (D ⊓ u) ⊔ (D ⊓ uᶜ) := by rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
  rw [heq]
  apply sup_le
  · have hV : D ⊓ u ≤ V ∈ᴮ σ := bSet.mem_congr (inf_le_left.trans he) bSet.bv_refl inf_le_right
    exact bSet.bv_trans (totalScoreEvent_eq h0 inf_le_right)
      (bSet.bv_trans (inf_le_left.trans he) (bSet.bv_symm (totalScoreEvent_eq h0 hV)))
  · have hV : D ⊓ uᶜ ≤ (V ∈ᴮ σ)ᶜ :=
      (le_inf (inf_le_left.trans he) inf_le_right).trans (bSet.B_ext_neg (h := bSet.B_ext_mem_left) U V)
    exact bSet.bv_trans (totalScoreEvent_eq_empty h0 inf_le_right)
      (bSet.bv_symm (totalScoreEvent_eq_empty h0 hV))

def totalScoreCharge {T : Type} {Γ : B} {σ : bSet B} (h0 : Γ ≤ (∅ : bSet B) ∈ᴮ σ)
    (ν : T → ScoreEvent Γ σ → bSet B) (i : T) (U : bSet B) : bSet B := ν i (totalScoreEvent h0 U)

private theorem preparedEvent_union {Γ D : B} {σ U V : bSet B}
    (h0 : Γ ≤ (∅ : bSet B) ∈ᴮ σ) (hU : D ≤ U ∈ᴮ σ) (hV : D ≤ V ∈ᴮ σ) :
    D ≤ namedUnion₂ (totalScoreEvent h0 U).val (totalScoreEvent h0 V).val =ᴮ namedUnion₂ U V := by
  have hu := totalScoreEvent_eq h0 hU
  have hv := totalScoreEvent_eq h0 hV
  apply namedEvent_eq_of_mem
  intro z
  simp only [namedUnion₂_mem,inf_sup_left]
  have step {A D₁ : bSet B} (h : D ≤ A =ᴮ D₁) : D ⊓ (z ∈ᴮ A) = D ⊓ (z ∈ᴮ D₁) := by
    apply le_antisymm
    · exact le_inf inf_le_left (bSet.mem_congr bSet.bv_refl (inf_le_left.trans h) inf_le_right)
    · exact le_inf inf_le_left (bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans h)) inf_le_right)
  rw [step hu,step hv]

theorem totalScoreCharge_dominated {T : Type} {Γ : B} {Z σ obs lab : bSet B}
    {t : T → bSet B} {μ : bSet B → bSet B} {a : ℚ} {ν : T → ScoreEvent Γ σ → bSet B}
    (hμ : NamedFiniteCutLaw Γ Z σ μ)
    (hν : CompatibleScoreFamily (Z := Z) obs lab t μ a ν) (i : T) (U : bSet B) :
    Γ ⊓ (U ∈ᴮ σ) ≤ totalScoreCharge hμ.empty_mem ν i U ⊆ᴮ μ U := by
  let D := Γ ⊓ (U ∈ᴮ σ)
  let V := totalScoreEvent hμ.empty_mem U
  have he : D ≤ μ V.val =ᴮ μ U := (le_inf inf_le_left (totalScoreEvent_eq hμ.empty_mem inf_le_right)).trans (hμ.congr _ _)
  have hle : D ≤ ν i V ⊆ᴮ μ V.val := inf_le_left.trans (hν.dominated i V)
  exact bSet.bv_rw'' he hle bSet.B_ext_subset_right

set_option maxHeartbeats 1700000 in
theorem totalScoreCharge_finite {T : Type} {Γ : B} {Z σ obs lab : bSet B}
    {t : T → bSet B} {μ : bSet B → bSet B} {a : ℚ} {ν : T → ScoreEvent Γ σ → bSet B}
    (hμ : NamedFiniteCutLaw Γ Z σ μ)
    (hν : CompatibleScoreFamily (Z := Z) obs lab t μ a ν) (i : T) :
    NamedFiniteCutLaw Γ Z σ (totalScoreCharge hμ.empty_mem ν i) := by
  let V (U : bSet B) := totalScoreEvent hμ.empty_mem U
  refine ⟨hμ.sigma,fun U => ?_,fun U => ?_,fun U => ?_,fun U W => ?_,?_,fun U W => ?_⟩
  · exact inf_le_left.trans (hν.typed i (V U))
  · exact inf_le_left.trans (hν.nonnegative i (V U))
  · exact bSet.subset_trans' (totalScoreCharge_dominated hμ hν i U) (hμ.bounded U)
  · exact (le_inf inf_le_left (totalScoreEvent_congr hμ.empty_mem inf_le_right)).trans (hν.congr i (V U) (V W))
  · exact (le_inf le_rfl (totalScoreEvent_eq hμ.empty_mem hμ.empty_mem)).trans (hν.zero i (V ∅))
  · let D := Γ ⊓ ((U ∈ᴮ σ) ⊓ (W ∈ᴮ σ)) ⊓ namedDisjointValue U W
    have hΓ : D ≤ Γ := inf_le_left.trans inf_le_left
    have hU : D ≤ U ∈ᴮ σ := inf_le_left.trans (inf_le_right.trans inf_le_left)
    have hW : D ≤ W ∈ᴮ σ := inf_le_left.trans (inf_le_right.trans inf_le_right)
    have hu := totalScoreEvent_eq hμ.empty_mem hU
    have hw := totalScoreEvent_eq hμ.empty_mem hW
    have hD : D ≤ namedDisjointValue (V U).val (V W).val := by
      apply le_iInf
      intro z
      rw [← deduction]
      have h1 : D ⊓ ((z ∈ᴮ (V U).val) ⊓ (z ∈ᴮ (V W).val)) ≤ z ∈ᴮ U :=
        bSet.mem_congr bSet.bv_refl (inf_le_left.trans hu) (inf_le_right.trans inf_le_left)
      have h2 : D ⊓ ((z ∈ᴮ (V U).val) ⊓ (z ∈ᴮ (V W).val)) ≤ z ∈ᴮ W :=
        bSet.mem_congr bSet.bv_refl (inf_le_left.trans hw) (inf_le_right.trans inf_le_right)
      exact (le_inf (inf_le_left.trans (inf_le_right.trans (iInf_le _ z))) (le_inf h1 h2)).trans bv_imp_elim
    have hS : D ≤ namedUnion₂ U W ∈ᴮ σ := namedUnion₂_sigma (hΓ.trans hμ.sigma) hU hW
    have he : D ≤ namedUnion₂ (V U).val (V W).val =ᴮ (V (namedUnion₂ U W)).val :=
      bSet.bv_trans (preparedEvent_union hμ.empty_mem hU hW) (bSet.bv_symm (totalScoreEvent_eq hμ.empty_mem hS))
    exact (le_inf hΓ (le_inf hD he)).trans (hν.add i (V U) (V W) (V (namedUnion₂ U W)))

theorem totalScoreCharge_total {T : Type} {Γ : B} {Z σ obs lab : bSet B}
    {t : T → bSet B} {μ : bSet B → bSet B} {a : ℚ} {ν : T → ScoreEvent Γ σ → bSet B}
    (hμ : NamedFiniteCutLaw Γ Z σ μ)
    (hν : CompatibleScoreFamily (Z := Z) obs lab t μ a ν) (hZ : Γ ≤ Z ∈ᴮ σ) (i : T) :
    Γ ≤ checkedCut a ⊆ᴮ totalScoreCharge hμ.empty_mem ν i Z :=
  (le_inf le_rfl (totalScoreEvent_eq hμ.empty_mem hZ)).trans (hν.total i _)

theorem totalScoreCharge_countable {T : Type} {Γ : B} {Z σ obs lab : bSet B}
    {t : T → bSet B} {μ : bSet B → bSet B} {a : ℚ} {ν : T → ScoreEvent Γ σ → bSet B}
    (hμ : NamedFiniteCutLaw Γ Z σ μ) (hcount : NamedCountablyAdditiveCutCharge Γ σ μ)
    (hν : CompatibleScoreFamily (Z := Z) obs lab t μ a ν) (i : T) :
    NamedCountablyAdditiveCutCharge Γ σ (totalScoreCharge hμ.empty_mem ν i) :=
  (totalScoreCharge_finite hμ hν i).toNamedBoundedCutCharge.countablyAdditive_of_dominated
    hcount hμ.sigma (fun U => totalScoreCharge_dominated hμ hν i U)

private theorem agreementOn_replace_event {Γ : B} {U V obs lab h k : bSet B} {conflict : Bool}
    (hU : Γ ≤ U =ᴮ V) (hAgree : Γ ≤ namedAgreementOn obs lab V h k conflict) :
    Γ ≤ namedAgreementOn obs lab U h k conflict := by
  apply le_iInf
  intro z
  rw [← deduction]
  exact namedAgreementOn_at (inf_le_left.trans hAgree)
    (bSet.mem_congr bSet.bv_refl (inf_le_left.trans hU) inf_le_right)

theorem totalScoreCharge_agree {T : Type} {Γ : B} {Z σ obs lab : bSet B}
    {t : T → bSet B} {μ : bSet B → bSet B} {a : ℚ} {ν : T → ScoreEvent Γ σ → bSet B}
    (hμ : NamedFiniteCutLaw Γ Z σ μ) (hν : CompatibleScoreFamily (Z := Z) obs lab t μ a ν) (i j : T) (U : bSet B)
    (hU : Γ ≤ U ∈ᴮ σ) (hW : Γ ≤ namedAgreementOn obs lab U (t i) (t j) false) :
    Γ ≤ totalScoreCharge hμ.empty_mem ν i U =ᴮ totalScoreCharge hμ.empty_mem ν j U :=
  (le_inf le_rfl (agreementOn_replace_event (totalScoreEvent_eq hμ.empty_mem hU) hW)).trans
    (hν.agree i j (totalScoreEvent hμ.empty_mem U))

theorem totalScoreCharge_budget {T : Type} {Γ : B} {Z σ obs lab : bSet B}
    {t : T → bSet B} {μ : bSet B → bSet B} {a : ℚ} {ν : T → ScoreEvent Γ σ → bSet B}
    (hμ : NamedFiniteCutLaw Γ Z σ μ) (hν : CompatibleScoreFamily (Z := Z) obs lab t μ a ν) (i j : T) (U : bSet B)
    (hU : Γ ≤ U ∈ᴮ σ) (hW : Γ ≤ namedAgreementOn obs lab U (t i) (t j) true) :
    Γ ≤ addCut (totalScoreCharge hμ.empty_mem ν i U) (totalScoreCharge hμ.empty_mem ν j U) ⊆ᴮ μ U := by
  let V := totalScoreEvent hμ.empty_mem U
  have he : Γ ≤ V.val =ᴮ U := totalScoreEvent_eq hμ.empty_mem hU
  have hw : Γ ≤ addCut (ν i V) (ν j V) ⊆ᴮ μ V.val :=
    (le_inf le_rfl (agreementOn_replace_event he hW)).trans (hν.budget i j V)
  exact bSet.bv_rw'' ((le_inf le_rfl he).trans (hμ.congr _ _)) hw bSet.B_ext_subset_right

#print axioms totalScoreCharge_finite
#print axioms totalScoreCharge_countable
#print axioms totalScoreCharge_agree
#print axioms totalScoreCharge_budget

end A4CH
