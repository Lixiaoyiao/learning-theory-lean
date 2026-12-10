import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Data.Nat.Find

/-! The essential-union majority rule on the test fiber of an atomically
observed training transcript in the proof of Theorem A.4. -/

open Set MeasureTheory Filter
open scoped Classical

noncomputable section

namespace LeanPapers.DirectSums.Risk

local instance : MeasurableSpace (Option ℕ) := ⊤
local instance : MeasurableSingletonClass (Option ℕ) := ⟨fun _ => trivial⟩

private def firstIndex {X : Type*} (A : ℕ → Set X) (x : X) : Option ℕ :=
  if h : ∃ i, x ∈ A i then some (Nat.find h) else none

private theorem firstIndex_some_iff {X : Type*} (A : ℕ → Set X) (x : X) (i : ℕ) :
    firstIndex A x = some i ↔ x ∈ A i ∧ ∀ j < i, x ∉ A j := by
  unfold firstIndex
  split
  · rename_i h
    simpa only [Option.some.injEq] using (Nat.find_eq_iff (h := h) (m := i))
  · rename_i h
    simp [show x ∉ A i from fun hi => h ⟨i,hi⟩]

private theorem firstIndex_measurable {X : Type*} [MeasurableSpace X] (A : ℕ → Set X)
    (hA : ∀ i, MeasurableSet (A i)) : Measurable (firstIndex A) := by
  apply measurable_to_countable'
  intro k
  cases k with
  | none =>
    change MeasurableSet {x | firstIndex A x = none}
    have he : {x | firstIndex A x = none} = (⋃ i, A i)ᶜ := by
      ext x
      simp [firstIndex]
    rw [he]
    exact (MeasurableSet.iUnion hA).compl
  | some i =>
    change MeasurableSet {x | firstIndex A x = some i}
    have he : {x | firstIndex A x = some i} = A i ∩ ⋂ (j : ℕ) (_ : j < i), (A j)ᶜ := by
      ext x
      simp only [mem_setOf_eq,firstIndex_some_iff,mem_inter_iff,mem_iInter,mem_compl_iff]
    rw [he]
    exact (hA i).inter (MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ => (hA j).compl)))

/-- From any family of measurable sets carrying labels that agree almost
everywhere on pairwise overlaps, select one measurable label on their
essential union. A different null exceptional set is allowed for each target. -/
theorem exists_measurable_label_on_essential_union {I X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Measure X) [SFinite μ] (default : Y)
    (A : I → Set X) (hA : ∀ i, MeasurableSet (A i)) (label : I → X → Y)
    (hM : ∀ i, Measurable (label i))
    (hCompat : ∀ i j, ∀ᵐ x ∂μ, x ∈ A i → x ∈ A j → label i x = label j x) :
    ∃ f : X → Y, Measurable f ∧ ∀ i, ∀ᵐ x ∂μ, x ∈ A i → f x = label i x := by
  obtain ⟨D,hD,hcount,hae⟩ := μ.exists_ae_subset_biUnion_countable (C := Set.range A) (by
    rintro _ ⟨i,rfl⟩; exact hA i)
  by_cases hNE : D.Nonempty
  · obtain ⟨sets,hsets⟩ := hcount.exists_eq_range hNE
    have hSub (n : ℕ) : ∃ i, A i = sets n := hD (hsets.symm ▸ mem_range_self n)
    choose idx hidx using hSub
    let B (n : ℕ) := A (idx n)
    have hCover : ⋃₀ D = ⋃ n, B n := by
      rw [hsets,sUnion_range]
      exact congrArg iUnion (funext (fun i => (hidx i).symm))
    let pick (z : X × Option ℕ) := z.2.elim default (fun n => label (idx n) z.1)
    have hp : Measurable pick := measurable_from_prod_countable_left (fun o => by
      cases o with
      | none => exact measurable_const
      | some n => exact hM (idx n))
    let f (x : X) := pick (x,firstIndex B x)
    refine ⟨f,hp.comp (measurable_id.prodMk (firstIndex_measurable _ (fun i => hA (idx i)))),fun i => ?_⟩
    have ht : A i ≤ᵐ[μ] ⋃ n, B n := hCover ▸ hae (A i) (mem_range_self i)
    have hAgree : ∀ᵐ x ∂μ, ∀ n : ℕ, x ∈ A i → x ∈ B n → label i x = label (idx n) x :=
      ae_all_iff.mpr (fun n => hCompat i (idx n))
    filter_upwards [ht,hAgree] with x hx he hxi
    have hu : ∃ n, x ∈ B n := mem_iUnion.mp (hx hxi)
    change pick (x,firstIndex B x) = label i x
    rw [firstIndex,dif_pos hu]
    exact (he (Nat.find hu) hxi (Nat.find_spec hu)).symm
  · have hEmpty : D = ∅ := Set.not_nonempty_iff_eq_empty.mp hNE
    refine ⟨fun _ => default,measurable_const, fun i => ?_⟩
    have hi := hae (A i) (mem_range_self i)
    rw [hEmpty,sUnion_empty] at hi
    filter_upwards [hi] with x hx hxi
    exact (hx hxi).elim

/-- The atomic-transcript rule in A.4, given its feasible success weights.
Two labels at the same test point cannot both have strict majority mass. -/
theorem exists_measurable_strict_majority_label {I X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Measure X) [SFinite μ] (default : Y)
    (score : I → X → ℝ) (hScore : ∀ i, Measurable (score i))
    (label : I → X → Y) (hLabel : ∀ i, Measurable (label i))
    (hPair : ∀ i j, ∀ᵐ x ∂μ, label i x ≠ label j x → score i x+score j x ≤ 1) :
    ∃ f : X → Y, Measurable f ∧ ∀ i, ∀ᵐ x ∂μ, 1/2 < score i x → f x = label i x := by
  apply exists_measurable_label_on_essential_union μ default (fun i => {x | 1/2 < score i x})
    (fun i => measurableSet_lt measurable_const (hScore i)) label hLabel
  intro i j
  filter_upwards [hPair i j] with x hx hi hj
  by_contra hne
  change 1/2 < score i x at hi
  change 1/2 < score j x at hj
  linarith [hx hne]

end LeanPapers.DirectSums.Risk
