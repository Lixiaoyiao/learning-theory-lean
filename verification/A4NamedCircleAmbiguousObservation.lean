import A4NamedCircleObservations
import A4NamedCircleConflictingSuccess

/-! The single ordinary observation from Appendix A.4 produces the same
actual labeled training tuple under the constant and translated targets. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.StandardCircle A4RationalCovers
open LeanPapers.DirectSums.Risk.MeasurableEventGerm MeasureTheory Set
open A4SectionRisk Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4MarkedCircle

private abbrev Sample (I : Type) := I → ℕ → Bool
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I

private def circleZeroName (I : Type) : Name I := namedCircleParam (fun _ : Sample I => 0) measurable_const

def oneOrdinarySample {I : Type} {n : ℕ} (j : Fin n) (p : Name I) : Fin n → Name I :=
  fun i => if i = j then tagged 2 p else tagged 0 (circleZeroName I)

def oneOrdinaryLabels {I : Type} {n : ℕ} (j : Fin n) (p : Name I) : Fin n → Name I :=
  fun i => if i = j then tagged 3 p else tagged 0 (circleZeroName I)

private theorem evalObservationLabel {I : Type} (T : Name I) (k : Fin 2) (j : Fin 3)
    (t x y : Sample I → G) (ht : Measurable t) (hx : Measurable x) (hy : Measurable y) {Γ : B I}
    (hT : Γ ≤ tagged k.val (namedCircleParam t ht) ∈ᴮ markedCircleTargetCarrier T)
    (hPoint : ∀ ω, labelPoint k j (t ω) (x ω) = y ω) :
    Γ ≤ bSet.pair (bSet.pair (tagged k.val (namedCircleParam t ht)) (bSet.pair ∅ (tagged j.val (namedCircleParam x hx))))
      (tagged (labelTag k j).val (namedCircleParam y hy)) ∈ᴮ markedCircleLabelGraph T (circleTupleCarrier (markedCircleInputCarrier I) 0) := by
  have h := markedCircleLabelGraph_entry T (circleTupleCarrier (markedCircleInputCarrier I) 0) ∅ k j t x ht hx hT
    (bSet.mem_singleton_of_eq bSet.bv_refl)
  have he : (⊤ : B I) ≤ namedCircleParam (fun ω => labelPoint k j (t ω) (x ω)) (labelPoint_measurable k j t x ht hx) =ᴮ
      namedCircleParam y hy := by
    rw [← ofSet_univ]
    exact namedCircleParam_congr _ _ _ _ MeasurableSet.univ (ae_of_all _ fun ω _ => hPoint ω)
  exact bSet.mem_congr (bSet.pair_congr bSet.bv_refl (bSet.pair_congr bSet.bv_refl (le_top.trans he))) bSet.bv_refl h

/-- Put the ordinary input at any prescribed column position. A constant
target `t` and a translated target `s` have the very same training tuple
and label tuple when that input has circle coordinate `t-s`. -/
theorem markedCircle_ambiguousObservation {I : Type} (T : Name I) {n : ℕ} (j : Fin n)
    (f g : Sample I → G) (hf : Measurable f) (hg : Measurable g) (test : Name I) {Γ : B I}
    (hSmall : Γ ≤ namedCircleParam f hf ∈ᴮ T) (hTest : Γ ≤ test ∈ᴮ markedCircleInputCarrier I) :
    let t := tagged 0 (namedCircleParam f hf)
    let s := tagged 1 (namedCircleParam g hg)
    let train := circleTupleName n (oneOrdinarySample j (namedCircleParam (fun ω => f ω - g ω) (hf.sub hg)))
    let labels := circleTupleName n (oneOrdinaryLabels j (namedCircleParam f hf))
    (Γ ≤ bSet.pair (bSet.pair t (bSet.pair train test)) labels ∈ᴮ markedCircleObservationGraph T n) ∧
    Γ ≤ bSet.pair (bSet.pair s (bSet.pair train test)) labels ∈ᴮ markedCircleObservationGraph T n := by
  let x := fun ω => f ω - g ω
  let hx := hf.sub hg
  let xs := oneOrdinarySample j (namedCircleParam x hx)
  let ys := oneOrdinaryLabels j (namedCircleParam f hf)
  have hT := constantTarget_mem T _ hSmall
  have hS := translationTarget_mem T _ (le_top.trans (namedCircleParam_mem g hg) : Γ ≤ _)
  have hs (i : Fin n) : Γ ≤ xs i ∈ᴮ markedCircleInputCarrier I := by
    by_cases hi : i = j
    · simp only [xs,oneOrdinarySample,if_pos hi]
      exact bSet.prod_mem (le_top.trans (bSet.mem_mk' (markTags I) (2 : Fin 3))) (le_top.trans (namedCircleParam_mem x hx))
    · simp only [xs,oneOrdinarySample,if_neg hi]
      exact bSet.prod_mem (le_top.trans (bSet.mem_mk' (markTags I) (0 : Fin 3))) (le_top.trans (namedCircleParam_mem _ measurable_const))
  have ha (i : Fin n) : Γ ≤ ys i ∈ᴮ markedCircleLabelCarrier I := by
    by_cases hi : i = j
    · simp only [ys,oneOrdinaryLabels,if_pos hi]
      exact bSet.prod_mem (le_top.trans (bSet.mem_mk' (finiteTagCarrier I 4) (3 : Fin 4))) (le_top.trans (namedCircleParam_mem f hf))
    · simp only [ys,oneOrdinaryLabels,if_neg hi]
      exact bSet.prod_mem (le_top.trans (bSet.mem_mk' (finiteTagCarrier I 4) (0 : Fin 4))) (le_top.trans (namedCircleParam_mem _ measurable_const))
  refine ⟨markedCircleObservationGraph_of_components T n _ test xs ys hT hTest hs ha ?_,
    markedCircleObservationGraph_of_components T n _ test xs ys hS hTest hs ha ?_⟩
  · intro i
    by_cases hi : i = j
    · simp only [xs,ys,oneOrdinarySample,oneOrdinaryLabels,if_pos hi]
      exact evalObservationLabel T 0 2 f x f hf hx hf hT (fun _ => by simp [labelPoint])
    · simp only [xs,ys,oneOrdinarySample,oneOrdinaryLabels,if_neg hi]
      exact evalObservationLabel T 0 0 f _ _ hf measurable_const measurable_const hT (fun _ => by simp [labelPoint])
  · intro i
    by_cases hi : i = j
    · simp only [xs,ys,oneOrdinarySample,oneOrdinaryLabels,if_pos hi]
      exact evalObservationLabel T 1 2 g x f hg hx hf hS (fun _ => by simp [labelPoint,x,sub_add_cancel])
    · simp only [xs,ys,oneOrdinarySample,oneOrdinaryLabels,if_neg hi]
      exact evalObservationLabel T 1 0 g _ _ hg measurable_const measurable_const hS (fun _ => by simp [labelPoint])

#print axioms markedCircle_ambiguousObservation

/-- The common marker test already distinguishes the two ambiguous targets.
This is the pointwise obstruction needed before taking conditional risks. -/
theorem markedCircle_ambiguousMarker_disjoint {I : Type} (T rule : Name I) {n : ℕ} (j : Fin n)
    (f g : Sample I → G) (hf : Measurable f) (hg : Measurable g) {Γ : B I}
    (hSub : (⊤ : B I) ≤ T ⊆ᴮ circleParamSpace I)
    (hSmall : Γ ≤ namedCircleParam f hf ∈ᴮ T) (hRule : Γ ≤ bSet.is_func rule) :
    let C := circleTupleCarrier (markedCircleInputCarrier I) n
    let A := circleTupleCarrier (markedCircleLabelCarrier I) n
    let marker := tagged 1 (circleZeroName I)
    let train := circleTupleName n (oneOrdinarySample j (namedCircleParam (fun ω => f ω-g ω) (hf.sub hg)))
    let t := tagged 0 (namedCircleParam f hf)
    let s := tagged 1 (namedCircleParam g hg)
    Γ ⊓ successAtValue rule (markedCircleObservationGraph T n) (markedCircleLabelGraph T C)
      A (markedCircleLabelCarrier I) t train marker ⊓
        successAtValue rule (markedCircleObservationGraph T n) (markedCircleLabelGraph T C)
          A (markedCircleLabelCarrier I) s train marker ≤ ⊥ := by
  let C := circleTupleCarrier (markedCircleInputCarrier I) n
  let marker := tagged 1 (circleZeroName I)
  let t := tagged 0 (namedCircleParam f hf)
  let s := tagged 1 (namedCircleParam g hg)
  let xs := oneOrdinarySample j (namedCircleParam (fun ω => f ω-g ω) (hf.sub hg))
  let train := circleTupleName n xs
  let a := circleTupleName n (oneOrdinaryLabels j (namedCircleParam f hf))
  let yt := tagged 1 (namedCircleParam f hf)
  let ys := tagged 2 (namedCircleParam g hg)
  have hMarker : Γ ≤ marker ∈ᴮ markedCircleInputCarrier I :=
    bSet.prod_mem (le_top.trans (bSet.mem_mk' (markTags I) (1 : Fin 3))) (le_top.trans (namedCircleParam_mem _ measurable_const))
  have hTrain : Γ ≤ train ∈ᴮ C := by
    apply circleTupleName_mem
    intro i
    by_cases h : i = j
    · simp only [xs,oneOrdinarySample,if_pos h]
      exact bSet.prod_mem (le_top.trans (bSet.mem_mk' (markTags I) (2 : Fin 3))) (le_top.trans (namedCircleParam_mem _ (hf.sub hg)))
    · simp only [xs,oneOrdinarySample,if_neg h]
      exact bSet.prod_mem (le_top.trans (bSet.mem_mk' (markTags I) (0 : Fin 3))) (le_top.trans (namedCircleParam_mem _ measurable_const))
  have hT : Γ ≤ t ∈ᴮ markedCircleTargetCarrier T := constantTarget_mem T _ hSmall
  have hS : Γ ≤ s ∈ᴮ markedCircleTargetCarrier T := translationTarget_mem T _ (le_top.trans (namedCircleParam_mem g hg))
  have hYt : Γ ≤ bSet.pair (bSet.pair t (bSet.pair train marker)) yt ∈ᴮ markedCircleLabelGraph T C :=
    markedCircleLabelGraph_entry T C train 0 1 f (fun _ => 0) hf measurable_const hT hTrain
  have hYs : Γ ≤ bSet.pair (bSet.pair s (bSet.pair train marker)) ys ∈ᴮ markedCircleLabelGraph T C :=
    markedCircleLabelGraph_entry T C train 1 1 g (fun _ => 0) hg measurable_const hS hTrain
  have hObs := markedCircle_ambiguousObservation T j f g hf hg marker hSmall hMarker
  have hNe : (yt =ᴮ ys) = ⊥ := le_antisymm
    ((bSet.pair_eq_pair_iff.mp (le_rfl : (yt =ᴮ ys) ≤ _)).1.trans_eq (bSet.of_nat_inj' (by decide))) bot_le
  exact markedCircle_incompatibleTargets_disjointSuccess T n rule t s train marker a yt ys
    hSub hRule hT hS hTrain hMarker hObs.1 hObs.2 hYt hYs (by rw [hNe,compl_bot]; exact le_top)

#print axioms markedCircle_ambiguousMarker_disjoint

end A4MarkedCircle
