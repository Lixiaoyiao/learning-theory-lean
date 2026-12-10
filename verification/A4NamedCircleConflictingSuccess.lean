import A4NamedCircleSuccess

/-! The actual single-task success formula cannot succeed on two incompatible
targets that supply the same training observation. -/

open LeanPapers.DirectSums.Risk A4RationalCovers A4SectionRisk Lattice
open scoped bSet Flypitch

noncomputable section

namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I
private abbrev Train {I : Type} (n : ℕ) := circleTupleCarrier (markedCircleInputCarrier I) n
private abbrev Obs {I : Type} (n : ℕ) := circleTupleCarrier (markedCircleLabelCarrier I) n

private def success {I : Type} (T : Name I) (n : ℕ) (rule t s x : Name I) : B I :=
  successAtValue rule (markedCircleObservationGraph T n) (markedCircleLabelGraph T (Train n))
    (Obs n) (markedCircleLabelCarrier I) t s x

private def testKey {I : Type} (s x a : Name I) : Name I := bSet.pair (bSet.pair s x) a

private theorem successAt_given_names {I : Type} (T : Name I) (n : ℕ) (rule t s x a y : Name I) {Γ : B I}
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I) (ht : Γ ≤ t ∈ᴮ markedCircleTargetCarrier T)
    (hs : Γ ≤ s ∈ᴮ Train n) (hx : Γ ≤ x ∈ᴮ markedCircleInputCarrier I)
    (ha : Γ ≤ bSet.pair (bSet.pair t (bSet.pair s x)) a ∈ᴮ markedCircleObservationGraph T n)
    (hy : Γ ≤ bSet.pair (bSet.pair t (bSet.pair s x)) y ∈ᴮ markedCircleLabelGraph T (Train n)) :
    Γ ⊓ success T n rule t s x = Γ ⊓ (bSet.pair (testKey s x a) y ∈ᴮ rule) := by
  obtain ⟨a',y',_,_,ha',hy',h⟩ := markedCircle_successAt T n rule t s x hT ht hs hx
  change Γ ⊓ success T n rule t s x = Γ ⊓ (bSet.pair (testKey s x a') y' ∈ᴮ rule) at h
  rw [h]
  have hA := markedCircleObservationGraph_unique T n t s x a' a ha' ha
  have hY := bSet.eq_of_is_func_of_eq (le_top.trans (markedCircleLabelGraph_is_func T (Train n))) bSet.bv_refl hy' hy
  have hEq : Γ ≤ bSet.pair (testKey s x a') y' =ᴮ bSet.pair (testKey s x a) y :=
    bSet.pair_congr (bSet.pair_congr bSet.bv_refl hA) hY
  apply le_antisymm
  · exact le_inf inf_le_left (bSet.mem_congr (inf_le_left.trans hEq) bSet.bv_refl inf_le_right)
  · exact le_inf inf_le_left (bSet.mem_congr (inf_le_left.trans (bSet.bv_symm hEq)) bSet.bv_refl inf_le_right)

/-- A common observation and incompatible true labels force pairwise
disjointness of the two actual success events of any functional rule. -/
theorem markedCircle_incompatibleTargets_disjointSuccess {I : Type} (T : Name I) (n : ℕ)
    (rule t₀ t₁ s x a y₀ y₁ : Name I) {Γ : B I}
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I) (hr : Γ ≤ bSet.is_func rule)
    (ht₀ : Γ ≤ t₀ ∈ᴮ markedCircleTargetCarrier T) (ht₁ : Γ ≤ t₁ ∈ᴮ markedCircleTargetCarrier T)
    (hs : Γ ≤ s ∈ᴮ Train n) (hx : Γ ≤ x ∈ᴮ markedCircleInputCarrier I)
    (ha₀ : Γ ≤ bSet.pair (bSet.pair t₀ (bSet.pair s x)) a ∈ᴮ markedCircleObservationGraph T n)
    (ha₁ : Γ ≤ bSet.pair (bSet.pair t₁ (bSet.pair s x)) a ∈ᴮ markedCircleObservationGraph T n)
    (hy₀ : Γ ≤ bSet.pair (bSet.pair t₀ (bSet.pair s x)) y₀ ∈ᴮ markedCircleLabelGraph T (Train n))
    (hy₁ : Γ ≤ bSet.pair (bSet.pair t₁ (bSet.pair s x)) y₁ ∈ᴮ markedCircleLabelGraph T (Train n))
    (hDifferent : Γ ≤ (y₀ =ᴮ y₁)ᶜ) :
    Γ ⊓ successAtValue rule (markedCircleObservationGraph T n) (markedCircleLabelGraph T (Train n))
      (Obs n) (markedCircleLabelCarrier I) t₀ s x ⊓
      successAtValue rule (markedCircleObservationGraph T n) (markedCircleLabelGraph T (Train n))
        (Obs n) (markedCircleLabelCarrier I) t₁ s x ≤ ⊥ := by
  let Δ := (Γ ⊓ success T n rule t₀ s x) ⊓ success T n rule t₁ s x
  have hΓ : Δ ≤ Γ := inf_le_left.trans inf_le_left
  have hS₀ := (inf_le_left : Δ ≤ Γ ⊓ success T n rule t₀ s x).trans_eq
    (successAt_given_names T n rule t₀ s x a y₀ hT ht₀ hs hx ha₀ hy₀)
  have hS₁ := (le_inf hΓ (inf_le_right : Δ ≤ success T n rule t₁ s x)).trans_eq
    (successAt_given_names T n rule t₁ s x a y₁ hT ht₁ hs hx ha₁ hy₁)
  have hY : Δ ≤ y₀ =ᴮ y₁ := bSet.eq_of_is_func_of_eq (hΓ.trans hr) bSet.bv_refl
    (hS₀.trans inf_le_right) (hS₁.trans inf_le_right)
  exact (le_inf hY (hΓ.trans hDifferent)).trans inf_compl_eq_bot.le

#print axioms markedCircle_incompatibleTargets_disjointSuccess

end A4MarkedCircle
