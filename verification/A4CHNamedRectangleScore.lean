import A4CHNamedProductComplementScore
import A4CHNamedRectangleSections

/-! A datum in a named measurable rectangle has a two-valued section
score, even if the nonzero score is a varying internal real. -/

open A4Borel A4BooleanReal Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- In the model, keep the event on one Boolean condition and use the
empty event on the other condition. -/
def namedEventOnBand (U : bSet B) (a : B) : bSet B :=
  bSet.subset.mk (u := U) (fun _ => a)

theorem namedEventOnBand_mem (U : bSet B) (a : B) (s : bSet B) :
    (s ∈ᴮ namedEventOnBand U a) = (s ∈ᴮ U) ⊓ a :=
  comprehension_mem_value U _ bSet.B_ext_const s

theorem namedEventOnBand_sigma {Γ : B} {S σ U : bSet B}
    (hσ : Γ ≤ sigmaFamilyValue S σ) (hU : Γ ≤ U ∈ᴮ σ) (a : B) :
    Γ ≤ namedEventOnBand U a ∈ᴮ σ := by
  have ha : Γ = (Γ ⊓ a) ⊔ (Γ ⊓ aᶜ) := by rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
  nth_rw 1 [ha]
  apply sup_le
  · have hEq : Γ ⊓ a ≤ namedEventOnBand U a =ᴮ U := by
      apply namedEvent_eq_of_mem
      intro z
      rw [namedEventOnBand_mem,← inf_assoc,inf_right_comm Γ a,inf_right_idem]
    exact bSet.mem_congr (bSet.bv_symm hEq) bSet.bv_refl (inf_le_left.trans hU)
  · have hEq : Γ ⊓ aᶜ ≤ namedEventOnBand U a =ᴮ (∅ : bSet B) := by
      apply namedEvent_eq_of_mem
      intro z
      rw [namedEventOnBand_mem,← inf_assoc,inf_right_comm Γ aᶜ,inf_assoc,compl_inf_eq_bot,inf_bot_eq]
      exact (le_antisymm (bSet.bot_of_mem_empty inf_le_right) bot_le).symm
    exact bSet.mem_congr (bSet.bv_symm hEq) bSet.bv_refl
      (inf_le_left.trans (hσ.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))))

private theorem rectangle_pair_mem (A C s x : bSet B) :
    (bSet.pair s x ∈ᴮ bSet.prod A C) = (s ∈ᴮ A) ⊓ (x ∈ᴮ C) :=
  le_antisymm (le_inf (bSet.mem_left_of_prod_mem le_rfl) (bSet.mem_right_of_prod_mem le_rfl))
    (bSet.prod_mem inf_le_left inf_le_right)

theorem namedRectangle_section_on {D : B} (A C X s : bSet B)
    (hA : D ≤ s ∈ᴮ A) (hC : D ≤ C ⊆ᴮ X) :
    D ≤ namedRelationSection X (bSet.prod A C) s =ᴮ C := by
  apply namedEvent_eq_of_mem
  intro x
  rw [namedRelationSection_mem,rectangle_pair_mem]
  apply le_antisymm
  · exact le_inf inf_le_left (inf_le_right.trans (inf_le_right.trans inf_le_right))
  · exact le_inf inf_le_left
      (le_inf (bSet.mem_of_mem_subset (inf_le_left.trans hC) inf_le_right)
        (le_inf (inf_le_left.trans hA) inf_le_right))

theorem namedRectangle_section_off {D : B} (A C X s : bSet B)
    (hA : D ≤ (s ∈ᴮ A)ᶜ) :
    D ≤ namedRelationSection X (bSet.prod A C) s =ᴮ (∅ : bSet B) := by
  apply namedEvent_eq_of_mem
  intro x
  rw [namedRelationSection_mem,rectangle_pair_mem]
  apply le_antisymm _ ((bSet.bot_of_mem_empty inf_le_right).trans bot_le)
  exact ((le_inf (inf_le_right.trans (inf_le_right.trans inf_le_left))
    (inf_le_left.trans hA)).trans inf_compl_eq_bot.le).trans bot_le

private theorem local_lt_congr {D : B} {a b : bSet B} (q : ℚ) (h : D ≤ a =ᴮ b) :
    D ⊓ (checkedCut q ⊆ᴮ a)ᶜ = D ⊓ (checkedCut q ⊆ᴮ b)ᶜ := by
  apply le_antisymm
  · exact le_inf inf_le_left ((le_inf (inf_le_left.trans h) inf_le_right).trans
      (bSet.B_ext_neg (h := bSet.B_ext_subset_right) a b))
  · exact le_inf inf_le_left ((le_inf (bSet.bv_symm (inf_le_left.trans h)) inf_le_right).trans
      (bSet.B_ext_neg (h := bSet.B_ext_subset_right) b a))

private theorem split_center {D a x y : B} (h₁ : (D ⊓ a) ⊓ x = (D ⊓ a) ⊓ y)
    (h₀ : (D ⊓ aᶜ) ⊓ x = (D ⊓ aᶜ) ⊓ y) :
    D ⊓ x = D ⊓ y := by
  have he (v : B) : ((D ⊓ a) ⊓ v) ⊔ ((D ⊓ aᶜ) ⊓ v) = D ⊓ v := by
    rw [← inf_sup_right,← inf_sup_left,sup_compl_eq_top,inf_top_eq]
  rw [← he x,h₁,h₀,he]

set_option maxHeartbeats 2050000 in
/-- On the actual training carrier, the score of a measurable rectangle
uses exactly the value of its vertical factor inside the horizontal
factor and zero outside. Its graph evaluations and strict sublevels are
both established on the full Boolean condition. -/
theorem namedRectangle_section_score {Γ : B} {S X σ τ A C graph nulls : bSet B}
    (hσ : Γ ≤ sigmaFamilyValue S σ) (ν : NamedProbabilityCutReading Γ X τ graph nulls)
    (hA : Γ ≤ A ∈ᴮ σ) (hC : Γ ≤ C ∈ᴮ τ) :
    ∃ f : NamedUnitTrainingScore Γ S σ,
      (∀ s, f.value s = ν.mass (namedRelationSection X (bSet.prod A C) s)) ∧
      (∀ s, Γ ⊓ (s ∈ᴮ S) ≤ namedRelationSection X (bSet.prod A C) s ∈ᴮ τ) ∧
      ∀ s, Γ ⊓ (s ∈ᴮ S) ≤ bSet.pair (namedRelationSection X (bSet.prod A C) s) (f.value s) ∈ᴮ graph := by
  let T (s : bSet B) := namedRelationSection X (bSet.prod A C) s
  let r (q : ℚ) := (checkedCut q ⊆ᴮ ν.mass C)ᶜ
  let z (q : ℚ) := (checkedCut q ⊆ᴮ (checkedCut 0 : bSet B))ᶜ
  let U (q : ℚ) := namedUnion₂ (namedEventOnBand A (r q))
    (namedEventOnBand (namedRelativeComplement S A) (z q))
  have hSecOn (s : bSet B) : (Γ ⊓ (s ∈ᴮ S)) ⊓ (s ∈ᴮ A) ≤ T s =ᴮ C :=
    namedRectangle_section_on A C X s inf_le_right
      (inf_le_left.trans (inf_le_left.trans (sigmaEvent_subset ν.finite.sigma hC)))
  have hSecOff (s : bSet B) : (Γ ⊓ (s ∈ᴮ S)) ⊓ (s ∈ᴮ A)ᶜ ≤ T s =ᴮ (∅ : bSet B) :=
    namedRectangle_section_off A C X s inf_le_right
  have hMeas (s : bSet B) : Γ ⊓ (s ∈ᴮ S) ≤ T s ∈ᴮ τ := by
    let D := Γ ⊓ (s ∈ᴮ S)
    have hSplit : D = (D ⊓ (s ∈ᴮ A)) ⊔ (D ⊓ (s ∈ᴮ A)ᶜ) := by rw [← inf_sup_left,sup_compl_eq_top,inf_top_eq]
    change D ≤ _
    rw [hSplit]
    exact sup_le
      (bSet.mem_congr (bSet.bv_symm (hSecOn s)) bSet.bv_refl (inf_le_left.trans (inf_le_left.trans hC)))
      (bSet.mem_congr (bSet.bv_symm (hSecOff s)) bSet.bv_refl
        (inf_le_left.trans (inf_le_left.trans ν.finite.empty_mem)))
  have hValueOn (s : bSet B) : (Γ ⊓ (s ∈ᴮ S)) ⊓ (s ∈ᴮ A) ≤ ν.mass (T s) =ᴮ ν.mass C :=
    (le_inf (inf_le_left.trans inf_le_left) (hSecOn s)).trans (ν.finite.congr _ _)
  have hValueOff (s : bSet B) : (Γ ⊓ (s ∈ᴮ S)) ⊓ (s ∈ᴮ A)ᶜ ≤ ν.mass (T s) =ᴮ checkedCut 0 :=
    bSet.bv_trans ((le_inf (inf_le_left.trans inf_le_left) (hSecOff s)).trans (ν.finite.congr _ _))
      (inf_le_left.trans (inf_le_left.trans ν.finite.empty))
  have hU (q : ℚ) : Γ ≤ U q ∈ᴮ σ := namedUnion₂_sigma hσ
    (namedEventOnBand_sigma hσ hA (r q))
    (namedEventOnBand_sigma hσ (namedRelativeComplement_sigma hσ hA) (z q))
  have hLt (q : ℚ) (s : bSet B) :
      (Γ ⊓ (s ∈ᴮ S)) ⊓ (s ∈ᴮ U q) = (Γ ⊓ (s ∈ᴮ S)) ⊓ (checkedCut q ⊆ᴮ ν.mass (T s))ᶜ := by
    let D := Γ ⊓ (s ∈ᴮ S)
    let a := s ∈ᴮ A
    change D ⊓ (s ∈ᴮ U q) = D ⊓ _
    apply split_center (a := a)
    · refine Eq.trans ?_ (local_lt_congr q (hValueOn s)).symm
      unfold U
      rw [namedUnion₂_mem,namedEventOnBand_mem,namedEventOnBand_mem,namedRelativeComplement_mem,inf_sup_left]
      have hFirst : (D ⊓ a) ⊓ (a ⊓ r q) = (D ⊓ a) ⊓ r q := by
        rw [← inf_assoc,inf_right_idem]
      have hSecond : (D ⊓ a) ⊓ (((s ∈ᴮ S) ⊓ aᶜ) ⊓ z q) = ⊥ :=
        le_bot_iff.mp ((le_inf (inf_le_left.trans inf_le_right)
          (inf_le_right.trans (inf_le_left.trans inf_le_right))).trans inf_compl_eq_bot.le)
      rw [hFirst,hSecond,sup_bot_eq]
    · refine Eq.trans ?_ (local_lt_congr q (hValueOff s)).symm
      unfold U
      rw [namedUnion₂_mem,namedEventOnBand_mem,namedEventOnBand_mem,namedRelativeComplement_mem,inf_sup_left]
      have hFirst : (D ⊓ aᶜ) ⊓ (a ⊓ r q) = ⊥ :=
        le_bot_iff.mp ((le_inf (inf_le_right.trans inf_le_left)
          (inf_le_left.trans inf_le_right)).trans inf_compl_eq_bot.le)
      have hS : D ⊓ aᶜ ≤ s ∈ᴮ S := inf_le_left.trans inf_le_right
      have hSecond : (D ⊓ aᶜ) ⊓ (((s ∈ᴮ S) ⊓ aᶜ) ⊓ z q) = (D ⊓ aᶜ) ⊓ z q := by
        rw [← inf_assoc,inf_eq_left.mpr (le_inf hS inf_le_right)]
      rw [hFirst,hSecond,bot_sup_eq]
  exact ⟨⟨ν.mass ∘ T,U,
    fun s => (le_inf inf_le_left (hMeas s)).trans (ν.finite.typed _),
    fun s => (le_inf inf_le_left (hMeas s)).trans (ν.finite.nonnegative _),
    fun s => (le_inf inf_le_left (hMeas s)).trans (ν.finite.bounded _), hU,hLt⟩,
    fun _ => rfl,hMeas,fun s => (le_inf inf_le_left (hMeas s)).trans (ν.lookup _)⟩

#print axioms namedEventOnBand_sigma
#print axioms namedRectangle_section_score

end A4CH
