import LeanPapers.DirectSums.Risk.ConsistentSuccessDensities
import LeanPapers.DirectSums.Risk.CountablePrefixAllocation

/-! The measurable equality events and their link to the countable-prefix
allocation of targetwise success scores. -/

open Set MeasureTheory
open scoped ENNReal BigOperators Classical

noncomputable section

namespace LeanPapers.DirectSums.Risk

variable {I X A Y : Type*} [MeasurableSpace X]

def targetAgreementEvent (train : I → X → A) (label : I → X → Y)
    (hT : ∀ i j, MeasurableSet {x | train i x = train j x})
    (hL : ∀ i j, MeasurableSet {x | label i x = label j x}) (i j : I) : MeasurableEvent X :=
  ⟨{x | train i x = train j x ∧ label i x = label j x},(hT i j).inter (hL i j)⟩

def distinctTargetEvent (train : I → X → A) (label : I → X → Y)
    (hT : ∀ i j, MeasurableSet {x | train i x = train j x})
    (hL : ∀ i j, MeasurableSet {x | label i x = label j x}) (F : Finset I) : MeasurableEvent X := by
  refine ⟨{x | (∀ i ∈ F, ∀ j ∈ F, train i x = train j x) ∧
    ∀ i ∈ F, ∀ j ∈ F, i ≠ j → label i x ≠ label j x},?_⟩
  have h1 := MeasurableSet.iInter (fun i : ↥F => MeasurableSet.iInter (fun j : ↥F => hT i.val j.val))
  have h2 := MeasurableSet.iInter (fun i : ↥F => MeasurableSet.iInter (fun j : ↥F =>
    MeasurableSet.iInter (fun _ : i.val ≠ j.val => (hL i.val j.val).compl)))
  convert h1.inter h2 using 1
  ext x
  simp

private theorem finset_lift_Iic [LinearOrder I] {i : I} (F : Finset I) (hF : ∀ j ∈ F, j ≤ i) :
    ∃ U : Finset (Iic i), U.map ⟨Subtype.val,Subtype.val_injective⟩ = F := by
  let emb : ↥F ↪ Iic i :=
    ⟨fun j => ⟨j.val,hF j.val j.property⟩,fun _ _ h => Subtype.ext (congrArg (fun k : Iic i => k.val) h)⟩
  refine ⟨Finset.univ.map emb,?_⟩
  ext j
  rw [Finset.map_map,Finset.mem_map]
  constructor
  · rintro ⟨k,_,rfl⟩
    exact k.property
  · intro hj
    exact ⟨⟨j,hj⟩,Finset.mem_univ _,rfl⟩

/-- The compactness-and-density argument yields targetwise measurable success
weights. On almost every fixed target path, its first label's interval has
exactly the prescribed length. No common conull event over all targets is used. -/
theorem exists_targetwise_prefix_density [LinearOrder I] [WellFoundedLT I]
    (μ : Measure X) [IsFiniteMeasure μ] (train : I → X → A) (label : I → X → Y)
    (hT : ∀ i j, MeasurableSet {x | train i x = train j x})
    (hL : ∀ i j, MeasurableSet {x | label i x = label j x})
    (hPrefix : ∀ i : I, Countable (Iic i)) (level : I → ℝ≥0∞)
    (hFinite : ∀ F : Finset I, ∃ ν : I → Measure X,
      ConsistentSuccessMeasures μ (targetAgreementEvent train label hT hL)
        (distinctTargetEvent train label hT hL) ν ∧ ∀ i ∈ F, level i ≤ ν i Set.univ) :
    ∃ w : I → X → ℝ≥0∞, (∀ i, Measurable (w i)) ∧ (∀ i, w i ≤ᵐ[μ] 1) ∧
      (∀ i, level i ≤ ∫⁻ x, w i x ∂μ) ∧
      ∀ i, ∀ᵐ x ∂μ, ∃ j ≤ i, label j x = label i x ∧
        PrefixAllocation.firstLabel (fun k x => train k x = train i x) label j x ∧
        let first := PrefixAllocation.firstWeight (fun k x => train k x = train i x) label w
        (min 1 (PrefixAllocation.stop first j x)).toReal -
          (min 1 (PrefixAllocation.start first j x)).toReal = (w i x).toReal := by
  obtain ⟨w,hM,hUnit,hAgree,hSeparate,hLevel⟩ := exists_consistentSuccessDensities_of_finite μ
    (targetAgreementEvent train label hT hL) (distinctTargetEvent train label hT hL) level hFinite
  refine ⟨w,hM,hUnit,hLevel,fun i => ?_⟩
  letI : Countable (Iic i) := hPrefix i
  let emb : Iic i ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
  have hA (j : Iic i) : ∀ᵐ x ∂μ, train j.val x = train i x → label j.val x = label i x → w j.val x = w i x := by
    have hj := (ae_restrict_iff' (targetAgreementEvent train label hT hL j.val i).property).mp (hAgree j.val i)
    exact hj.mono (fun x h hx hy => h ⟨hx,hy⟩)
  have hB (F : Finset (Iic i)) : ∀ᵐ x ∂μ, x ∈ (distinctTargetEvent train label hT hL (F.map emb)).val →
      ∑ j ∈ F.map emb, w j x ≤ 1 :=
    (ae_restrict_iff' (distinctTargetEvent train label hT hL (F.map emb)).property).mp (hSeparate (F.map emb))
  filter_upwards [ae_all_iff.mpr hA,ae_all_iff.mpr hB] with x hEq hCap
  apply PrefixAllocation.target_interval_length (fun k z => train k z = train i z) label w rfl
    (fun j hj => hEq ⟨j,hj⟩)
  intro F hF
  obtain ⟨U,hU⟩ := finset_lift_Iic F (fun j hj => (hF j hj).1)
  have hEvent : x ∈ (distinctTargetEvent train label hT hL F).val := by
    refine ⟨fun j hj k hk => (hF j hj).2.1.trans (hF k hk).2.1.symm,fun j hj k hk hne => ?_⟩
    rcases lt_or_gt_of_ne hne with hjk | hkj
    · exact (hF k hk).2.2 j hjk (hF j hj).2.1
    · exact fun he => (hF j hj).2.2 k hkj (hF k hk).2.1 he.symm
  rw [← hU] at hEvent ⊢
  exact hCap U hEvent

end LeanPapers.DirectSums.Risk
