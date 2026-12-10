import A4CHNamedConceptGraphBorel

/-! Enumerate the actual measurable function graphs in the collapse,
from a countable generating sequence on the input–label product. -/

open A4Borel Lattice collapse_algebra
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

theorem collapse_checked_targets_of_measurable_concepts {G : 𝔹_collapse}
    {S X GS GX generators H : bSet 𝔹_collapse}
    (hSub : G ≤ H ⊆ᴮ namedBorelConcepts S X GS GX)
    (hNonempty : G ≤ bSet.exists_mem H)
    (C : ℕ → bSet 𝔹_collapse)
    (hC : ∀ n, G ≤ C n ∈ᴮ generatedBorelName X GX)
    (hSep : ∀ y z : bSet 𝔹_collapse, ((G ⊓ (y ∈ᴮ X)) ⊓ (z ∈ᴮ X)) ⊓
      (⨅ n : ℕ, biimp (y ∈ᴮ C n) (z ∈ᴮ C n)) ≤ y =ᴮ z)
    (hFn : G ≤ bSet.is_func generators)
    (hCode : G ≤ namedProductBorel S X (generatedBorelName S GS) (generatedBorelName X GX) ⊆ᴮ
      generatedBorelName (bSet.prod S X)
        (bSet.image bSet.omega (bSet.bv_powerset (bSet.prod S X)) generators)) :
    ∃ t : (omegaOne : bSet 𝔹_collapse).type → bSet 𝔹_collapse,
      (∀ i, G ≤ t i ∈ᴮ H) ∧
      ∀ u : bSet 𝔹_collapse, G ⊓ (u ∈ᴮ H) ≤ ⨆ i, u =ᴮ t i := by
  apply collapse_checked_targets_of_Borel_graphs (Z := bSet.prod S X) (targets := H) hFn _ hNonempty
  apply namedEvent_subset_of_mem
  intro f
  let D := G ⊓ (f ∈ᴮ H)
  have hD : D ≤ G := inf_le_left
  have hf := (bSet.mem_of_mem_subset (hD.trans hSub)
    (show D ≤ f ∈ᴮ H from inf_le_right)).trans_eq (namedBorelConcepts_mem_function S X GS GX f)
  have hProd := namedConcept_graph_productBorel
    (le_top.trans (generatedBorelName_sigmaFamily S GS)) (le_top.trans (generatedBorelName_sigmaFamily X GX))
    (hf.trans inf_le_left) (hf.trans inf_le_right) C (fun n => hD.trans (hC n))
    (fun y z => (inf_le_inf_right _ (inf_le_inf_right _ (inf_le_inf_right _ hD))).trans (hSep y z))
  exact bSet.mem_of_mem_subset (hD.trans hCode) hProd

#print axioms collapse_checked_targets_of_measurable_concepts

end A4CH
