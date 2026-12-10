import LeanPapers.DirectSums.Risk.Finite
import Mathlib.Data.Finset.Max

/-! Empirical mode with ties broken by the first occurrence. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

def sampleLabelCount {I Y : Type*} (S : Finset I) (s : I → Y) (y : Y) : ℕ :=
  (S.filter (fun i => s i = y)).card

def modalPositions {I Y : Type*} (S : Finset I) (s : I → Y) : Finset I :=
  S.filter (fun i => ∀ j ∈ S, sampleLabelCount S s (s j) ≤ sampleLabelCount S s (s i))

theorem modalPositions_nonempty {I Y : Type*} (S : Finset I) (s : I → Y) (hS : S.Nonempty) :
    (modalPositions S s).Nonempty := by
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image S (fun j => sampleLabelCount S s (s j)) hS
  exact ⟨i,Finset.mem_filter.mpr ⟨hi,hmax⟩⟩

/-- The first observed position among all labels tied at maximum multiplicity. -/
def firstModePosition {I Y : Type*} [LinearOrder I] (S : Finset I) (s : I → Y) (hS : S.Nonempty) : I :=
  (modalPositions S s).min' (modalPositions_nonempty S s hS)

theorem firstModePosition_mem_modal {I Y : Type*} [LinearOrder I] (S : Finset I) (s : I → Y) (hS : S.Nonempty) :
    firstModePosition S s hS ∈ modalPositions S s := Finset.min'_mem _ _

theorem firstModePosition_mem {I Y : Type*} [LinearOrder I] (S : Finset I) (s : I → Y) (hS : S.Nonempty) :
    firstModePosition S s hS ∈ S := (Finset.mem_filter.mp (firstModePosition_mem_modal S s hS)).1

theorem labelCount_le_firstMode {I Y : Type*} [LinearOrder I] (S : Finset I) (s : I → Y) (hS : S.Nonempty) (y : Y) :
    sampleLabelCount S s y ≤ sampleLabelCount S s (s (firstModePosition S s hS)) := by
  by_cases h : ∃ j ∈ S, s j = y
  · obtain ⟨j,hj,rfl⟩ := h
    exact (Finset.mem_filter.mp (firstModePosition_mem_modal S s hS)).2 j hj
  · have he : S.filter (fun i => s i = y) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj =>
      h ⟨j,(Finset.mem_filter.mp hj).1,(Finset.mem_filter.mp hj).2⟩
    simp [sampleLabelCount,he]

theorem sampleLabelCount_comp_injective {I Y Z : Type*} (S : Finset I) (s : I → Y) (f : Y → Z)
    (hf : Function.Injective f) (y : Y) : sampleLabelCount S (f ∘ s) (f y) = sampleLabelCount S s y := by
  have he : S.filter (fun i => f (s i) = f y) = S.filter (fun i => s i = y) := by
    ext i
    simp [hf.eq_iff]
  exact congrArg Finset.card he

theorem firstModePosition_comp_injective {I Y Z : Type*} [LinearOrder I] (S : Finset I) (s : I → Y)
    (hS : S.Nonempty) (f : Y → Z) (hf : Function.Injective f) :
    firstModePosition S (f ∘ s) hS = firstModePosition S s hS := by
  have he : modalPositions S (f ∘ s) = modalPositions S s := by
    ext i
    change i ∈ S.filter (fun i => ∀ j ∈ S,
      sampleLabelCount S (f ∘ s) (f (s j)) ≤ sampleLabelCount S (f ∘ s) (f (s i))) ↔ _
    simp only [modalPositions, Finset.mem_filter, sampleLabelCount_comp_injective S s f hf]
  apply le_antisymm
  · apply Finset.min'_le
    rw [he]
    exact firstModePosition_mem_modal _ _ _
  · apply Finset.min'_le
    rw [← he]
    exact firstModePosition_mem_modal _ _ _

/-- The paper's exact tie breaking for a nonempty full sample of labels. -/
def empiricalLabelMode {Y : Type*} {n : ℕ} (s : Fin (n+1) → Y) : Y :=
  s (firstModePosition Finset.univ s Finset.univ_nonempty)

theorem empiricalLabelMode_comp_injective {Y Z : Type*} {n : ℕ} (s : Fin (n+1) → Y) (f : Y → Z)
    (hf : Function.Injective f) : empiricalLabelMode (f ∘ s) = f (empiricalLabelMode s) := by
  unfold empiricalLabelMode
  rw [firstModePosition_comp_injective _ _ _ _ hf]
  rfl

theorem labelCount_le_empiricalMode {Y : Type*} {n : ℕ} (s : Fin (n+1) → Y) (y : Y) :
    sampleLabelCount Finset.univ s y ≤ sampleLabelCount Finset.univ s (empiricalLabelMode s) :=
  labelCount_le_firstMode Finset.univ s Finset.univ_nonempty y

/-- Restricting to a mask preserves the first mode when the winning position lies in
the mask and all the masked labels retain their total counts. -/
theorem firstModePosition_eq_subset {I Y : Type*} [LinearOrder I] (S T : Finset I) (s : I → Y)
    (hS : S.Nonempty) (hT : T.Nonempty) (hsub : T ⊆ S)
    (hwinner : firstModePosition S s hS ∈ T)
    (hcounts : ∀ i ∈ T, sampleLabelCount T s (s i) = sampleLabelCount S s (s i)) :
    firstModePosition T s hT = firstModePosition S s hS := by
  let i := firstModePosition S s hS
  let j := firstModePosition T s hT
  have hj : j ∈ T := firstModePosition_mem T s hT
  have hi_max := Finset.mem_filter.mp (firstModePosition_mem_modal S s hS) |>.2
  have hj_max := Finset.mem_filter.mp (firstModePosition_mem_modal T s hT) |>.2
  have hmem : i ∈ modalPositions T s := Finset.mem_filter.mpr ⟨hwinner,fun k hk => by
    rw [hcounts k hk,hcounts i hwinner]
    exact hi_max k (hsub hk)⟩
  have hjS : j ∈ modalPositions S s := Finset.mem_filter.mpr ⟨hsub hj,fun k hk => by
    have he := hj_max i hwinner
    rw [hcounts i hwinner,hcounts j hj] at he
    exact (hi_max k hk).trans he⟩
  exact le_antisymm (Finset.min'_le _ _ hmem) (Finset.min'_le _ _ hjS)

end LeanPapers.DirectSums.Risk
