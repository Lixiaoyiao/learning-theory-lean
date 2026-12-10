import LeanPapers.DirectSums.OmegaOneBairePrefixes
import Mathlib.Topology.Baire.BaireMeasurable

/-! Comeager truth on a finite enumeration prefix, with its Boolean rules. -/

open Set Filter Topology
open scoped Ordinal Classical

noncomputable section
namespace LeanPapers.DirectSums.OmegaOne.Enumeration

/-- A set holds generically after a prefix when its failure in that cylinder is meager. -/
def Forces {a : Ordinal.{0}} (B : Set (Space a)) (p : List Node) : Prop :=
  IsMeagre (cylinder a p \ B)

private theorem meagre_diff_of_residualEq {X : Type*} [TopologicalSpace X]
    {A B : Set X} (h : A =ᵇ B) : IsMeagre (A \ B) := by
  rw [Filter.eventuallyEq_set] at h
  change (A \ B)ᶜ ∈ residual X
  filter_upwards [h] with x hx
  intro hmem
  exact hmem.2 (hx.mp hmem.1)

private theorem meagre_inter_iff_no_extension {a : Ordinal.{0}} (hω : ω ≤ a)
    {B : Set (Space a)} (hB : BaireMeasurableSet B) (p : List Node) :
    IsMeagre (cylinder a p ∩ B) ↔ ∀ q, p <+: q → Good a q → ¬ Forces B q := by
  constructor
  · intro h q hPrefix hGood hForce
    have hCover : cylinder a q ⊆ (cylinder a p ∩ B) ∪ (cylinder a q \ B) := by
      intro e he
      by_cases hmem : e ∈ B
      · exact Or.inl ⟨cylinder_subset_of_prefix hPrefix he,hmem⟩
      · exact Or.inr ⟨he,hmem⟩
    exact not_isMeagre_of_isOpen (isOpen_cylinder a q) (cylinder_nonempty hω hGood)
      ((h.union hForce).mono hCover)
  · intro h
    by_contra hm
    obtain ⟨U,hU,hEq⟩ := hB.residualEq_isOpen
    have hNE : (cylinder a p ∩ U).Nonempty := by
      by_contra hn
      apply hm
      have hsub : cylinder a p ∩ B ⊆ B \ U := by
        intro e he
        exact ⟨he.2,fun hIn => hn ⟨e,he.1,hIn⟩⟩
      exact (meagre_diff_of_residualEq hEq).mono hsub
    obtain ⟨e,hEp,hEU⟩ := hNE
    obtain ⟨q,hPrefix,hGood,_,hSub⟩ := exists_prefix_extension_in_open hU hEU hEp
    apply h q hPrefix hGood
    have hsub : cylinder a q \ B ⊆ U \ B := fun _ he => ⟨hSub he.1,he.2⟩
    exact (meagre_diff_of_residualEq hEq.symm).mono hsub

theorem forces_compl_iff {a : Ordinal.{0}} (hω : ω ≤ a)
    {B : Set (Space a)} (hB : BaireMeasurableSet B) (p : List Node) :
    Forces Bᶜ p ↔ ∀ q, p <+: q → Good a q → ¬ Forces B q := by
  rw [Forces,Set.diff_compl]
  exact meagre_inter_iff_no_extension hω hB p

theorem forces_iUnion_iff {a : Ordinal.{0}} (hω : ω ≤ a)
    (B : ℕ → Set (Space a)) (hB : ∀ i, BaireMeasurableSet (B i)) (p : List Node) :
    Forces (⋃ i, B i) p ↔
      ∀ q, p <+: q → Good a q → ∃ r, q <+: r ∧ Good a r ∧ ∃ i, Forces (B i) r := by
  have hMain := forces_compl_iff hω (BaireMeasurableSet.iUnion hB).compl p
  rw [compl_compl] at hMain
  rw [hMain]
  constructor
  · intro h q hpq hq
    by_contra hNo
    apply h q hpq hq
    rw [Forces,Set.diff_compl,Set.inter_iUnion]
    apply isMeagre_iUnion
    intro i
    apply (meagre_inter_iff_no_extension hω (hB i) q).2
    exact fun r hqr hr hf => hNo ⟨r,hqr,hr,i,hf⟩
  · intro h q hpq hq hMeagre
    obtain ⟨r,hqr,hr,i,hF⟩ := h q hpq hq
    rw [Forces,Set.diff_compl] at hMeagre
    have hsub : cylinder a q ∩ B i ⊆ cylinder a q ∩ ⋃ j, B j :=
      fun e he => ⟨he.1,Set.mem_iUnion.mpr ⟨i,he.2⟩⟩
    have hm : IsMeagre (cylinder a q ∩ B i) := hMeagre.mono hsub
    exact (meagre_inter_iff_no_extension hω (hB i) q).mp hm r hqr hr hF

theorem forces_open_iff {a : Ordinal.{0}} (hω : ω ≤ a)
    {U : Set (Space a)} (hU : IsOpen U) (p : List Node) :
    Forces U p ↔ ∀ q, p <+: q → Good a q → (cylinder a q ∩ U).Nonempty := by
  have hMain := forces_compl_iff hω hU.baireMeasurableSet.compl p
  rw [compl_compl] at hMain
  rw [hMain]
  constructor
  · intro h q hpq hq
    by_contra hNE
    apply h q hpq hq
    rw [Forces,Set.diff_compl]
    have hsub : cylinder a q ∩ U ⊆ (∅ : Set (Space a)) := fun e he => (hNE ⟨e,he⟩).elim
    exact IsMeagre.empty.mono hsub
  · intro h q hpq hq hF
    rw [Forces,Set.diff_compl] at hF
    exact not_isMeagre_of_isOpen ((isOpen_cylinder a q).inter hU) (h q hpq hq) hF

end LeanPapers.DirectSums.OmegaOne.Enumeration
