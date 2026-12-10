import A4NamedCircleObservations
import A4SectionRiskFormulas

/-! The first-order success event uses the experiment's actual named observations and labels. -/

open LeanPapers.DirectSums.Risk A4RationalCovers A4SectionRisk
open Lattice
open scoped bSet Flypitch

noncomputable section

namespace A4MarkedCircle

private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I
private abbrev train {I : Type} (n : ℕ) := circleTupleCarrier (markedCircleInputCarrier I) n
private abbrev outputs {I : Type} (n : ℕ) := circleTupleCarrier (markedCircleLabelCarrier I) n

/-- On a condition with a legitimate example, the success formula looks up
exactly the rule's value on the observed training labels, and compares it
to the experiment's test label. Both witnesses are actual internal names. -/
theorem markedCircle_successAt {I : Type} (T : Name I) (n : ℕ) (rule t s x : Name I) {Γ : B I}
    (hT : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I) (ht : Γ ≤ t ∈ᴮ markedCircleTargetCarrier T)
    (hs : Γ ≤ s ∈ᴮ train n) (hx : Γ ≤ x ∈ᴮ markedCircleInputCarrier I) :
    ∃ a y : Name I, (Γ ≤ a ∈ᴮ outputs n) ∧ (Γ ≤ y ∈ᴮ markedCircleLabelCarrier I) ∧
      (Γ ≤ bSet.pair (bSet.pair t (bSet.pair s x)) a ∈ᴮ markedCircleObservationGraph T n) ∧
      (Γ ≤ bSet.pair (bSet.pair t (bSet.pair s x)) y ∈ᴮ markedCircleLabelGraph T (train n)) ∧
      Γ ⊓ successAtValue rule (markedCircleObservationGraph T n) (markedCircleLabelGraph T (train n))
        (outputs n) (markedCircleLabelCarrier I) t s x =
      Γ ⊓ (bSet.pair (bSet.pair (bSet.pair s x) a) y ∈ᴮ rule) := by
  let obs := markedCircleObservationGraph T n
  let lab := markedCircleLabelGraph T (train n)
  let key := bSet.pair t (bSet.pair s x)
  have hObs := markedCircleObservationGraph_total T n hT t s x ht hs hx
  have hLab := markedCircleLabelGraph_total T (train n) hT t s x ht hs hx
  obtain ⟨a,ha⟩ := bSet.exists_convert hObs
    (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_right)
  obtain ⟨y,hy⟩ := bSet.exists_convert hLab
    (bSet.B_ext_inf bSet.B_ext_mem_left bSet.B_ext_pair_mem_right)
  refine ⟨a,y,ha.trans inf_le_left,hy.trans inf_le_left,ha.trans inf_le_right,hy.trans inf_le_right,?_⟩
  change Γ ⊓ successAtValue rule obs lab (outputs n) (markedCircleLabelCarrier I) t s x = _
  apply le_antisymm
  · rw [successAtValue,inf_iSup_eq']
    apply iSup_le
    intro a'
    rw [← inf_assoc,inf_iSup_eq']
    apply iSup_le
    intro y'
    let Δ := (Γ ⊓ (a' ∈ᴮ outputs n)) ⊓ ((y' ∈ᴮ markedCircleLabelCarrier I) ⊓
      (((bSet.pair key a' ∈ᴮ obs) ⊓ (bSet.pair key y' ∈ᴮ lab)) ⊓
        (bSet.pair (bSet.pair (bSet.pair s x) a') y' ∈ᴮ rule)))
    have hΓ : Δ ≤ Γ := inf_le_left.trans inf_le_left
    have ha' : Δ ≤ bSet.pair key a' ∈ᴮ obs :=
      inf_le_right.trans (inf_le_right.trans (inf_le_left.trans inf_le_left))
    have hy' : Δ ≤ bSet.pair key y' ∈ᴮ lab :=
      inf_le_right.trans (inf_le_right.trans (inf_le_left.trans inf_le_right))
    have hA : Δ ≤ a' =ᴮ a := markedCircleObservationGraph_unique T n t s x a' a ha'
      (hΓ.trans (ha.trans inf_le_right))
    have hY : Δ ≤ y' =ᴮ y := bSet.eq_of_is_func_of_eq
      (le_top.trans (markedCircleLabelGraph_is_func T (train n))) bSet.bv_refl hy'
      (hΓ.trans (hy.trans inf_le_right))
    exact le_inf hΓ (bSet.mem_congr (bSet.pair_congr (bSet.pair_congr bSet.bv_refl hA) hY) bSet.bv_refl
      (inf_le_right.trans (inf_le_right.trans inf_le_right)))
  · refine le_inf inf_le_left (le_iSup_of_le a (le_inf (inf_le_left.trans (ha.trans inf_le_left)) ?_))
    exact le_iSup_of_le y (le_inf (inf_le_left.trans (hy.trans inf_le_left))
      (le_inf (le_inf (inf_le_left.trans (ha.trans inf_le_right)) (inf_le_left.trans (hy.trans inf_le_right)))
        inf_le_right))

#print axioms markedCircle_successAt

end A4MarkedCircle
