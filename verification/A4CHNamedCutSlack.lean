import A4CHNamedSignedApproximation

/-! Rational lower-cut comparison with an explicit additive slack. -/

open Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH
open A4BooleanReal

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

/-- Under a Boolean condition, every strict lower test for the first cut
implies the shifted lower test for the second cut. -/
def NamedCutSlackLE (G : B) (C D : bSet B) (ε : ℚ) : Prop :=
  ∀ q : ℚ, G ⊓ (rationalTag q ∈ᴮ C) ≤ rationalTag (q-ε) ∈ᴮ D

theorem namedCutSlackLE_of_not_differenceAbove {G : B} {C D : bSet B} {ε : ℚ}
    (hC : G ≤ C ∈ᴮ roundedCutCarrier B)
    (h : G ≤ (namedDifferenceAbove C D ε)ᶜ) :
    NamedCutSlackLE G C D ε := by
  rw [roundedCutCarrier_mem] at hC
  intro q
  have hRound : G ≤ (rationalTag q ∈ᴮ C) ⟹
      (⨆ a : {a : ℚ // q < a}, rationalTag a.val ∈ᴮ C) :=
    hC.trans (inf_le_right.trans (iInf_le _ q))
  rw [← deduction] at hRound
  rw [← compl_compl (rationalTag (q-ε) ∈ᴮ D),le_compl_iff_disjoint_right,
    disjoint_iff_inf_le]
  let x : B := (G ⊓ (rationalTag q ∈ᴮ C)) ⊓ (rationalTag (q-ε) ∈ᴮ D)ᶜ
  change x ≤ ⊥
  refine (le_inf le_rfl (inf_le_left.trans hRound)).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro a
  let y := x ⊓ (rationalTag a.val ∈ᴮ C)
  have hY : y ≤ namedDifferenceAbove C D ε :=
    le_iSup_of_le ⟨(a.val,q-ε),by linarith [a.property]⟩
      (le_inf inf_le_right (inf_le_left.trans inf_le_right))
  exact (le_inf hY (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans h)))).trans inf_compl_eq_bot.le

theorem namedCutSlackLE_add {G : B} {C D E F : bSet B} {δ ε : ℚ}
    (h₁ : NamedCutSlackLE G C D δ) (h₂ : NamedCutSlackLE G E F ε) :
    NamedCutSlackLE G (addCut C E) (addCut D F) (δ+ε) := by
  intro r
  rw [addCut_mem,addCut_mem,inf_iSup_eq']
  apply iSup_le
  intro ab
  rcases ab with ⟨⟨a,b⟩,hab⟩
  have hShift : r-(δ+ε) < (a-δ)+(b-ε) := by linarith
  exact le_iSup_of_le ⟨(a-δ,b-ε),hShift⟩ (le_inf
    ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans (h₁ a))
    ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans (h₂ b)))

theorem namedCutSlackLE_eq {G : B} {C D E F : bSet B} {ε : ℚ}
    (h₁ : G ≤ C =ᴮ E) (h₂ : G ≤ D =ᴮ F) (h : NamedCutSlackLE G C D ε) :
    NamedCutSlackLE G E F ε := by
  intro q
  have hAt : G ⊓ (rationalTag q ∈ᴮ E) ≤ rationalTag q ∈ᴮ C :=
    bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans h₁)) inf_le_right
  exact bSet.mem_congr bSet.bv_refl (inf_le_left.trans h₂) ((le_inf inf_le_left hAt).trans (h q))

theorem namedCutSlackLE_mono {G : B} {C D : bSet B} {ε δ : ℚ}
    (hD : G ≤ D ∈ᴮ roundedCutCarrier B) (hε : ε ≤ δ)
    (h : NamedCutSlackLE G C D ε) : NamedCutSlackLE G C D δ := by
  intro q
  rcases hε.eq_or_lt with he | hlt
  · rw [← he]
    exact h q
  · exact (le_inf inf_le_left (h q)).trans (cut_down hD (by linarith))

theorem namedCutSlackLE_zero_iff {G : B} {C D : bSet B}
    (hC : G ≤ C ∈ᴮ roundedCutCarrier B) :
    NamedCutSlackLE G C D 0 ↔ G ≤ C ⊆ᴮ D := by
  constructor
  · intro h
    rw [roundedCutCarrier_mem] at hC
    apply cutSubset_of_checked
      (hC.trans (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_left))))
    intro q
    simpa only [sub_zero] using h q
  · intro h q
    rw [sub_zero]
    exact bSet.mem_of_mem_subset (inf_le_left.trans h) inf_le_right

/-- The comparison can be recovered from arbitrarily small positive
slacks, because strict lower tests on a rounded cut have open slack. -/
theorem namedCutSlackLE_of_arbitrarily_small {G : B} {C D : bSet B}
    (hC : G ≤ C ∈ᴮ roundedCutCarrier B) (hD : G ≤ D ∈ᴮ roundedCutCarrier B)
    (h : ∀ ε : ℚ, 0 < ε → NamedCutSlackLE G C D ε) :
    G ≤ C ⊆ᴮ D := by
  apply (namedCutSlackLE_zero_iff hC).mp
  rw [roundedCutCarrier_mem] at hC
  intro q
  rw [sub_zero]
  have hRound : G ≤ (rationalTag q ∈ᴮ C) ⟹
      (⨆ a : {a : ℚ // q < a}, rationalTag a.val ∈ᴮ C) :=
    hC.trans (inf_le_right.trans (iInf_le _ q))
  rw [← deduction] at hRound
  refine (le_inf inf_le_left hRound).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro a
  let ε := (a.val-q)/2
  have hε : 0 < ε := by dsimp [ε]; linarith [a.property]
  exact (le_inf inf_le_left (h ε hε a.val)).trans (cut_down hD (by dsimp [ε]; linarith [a.property]))

#print axioms namedCutSlackLE_of_not_differenceAbove
#print axioms namedCutSlackLE_of_arbitrarily_small
end A4CH

