import A4CHNamedTrainingGraphSingleton
import A4CHConceptEnumeration
import A4CHCountablePackingNames

/-! Finite observed transcripts over a countable named label carrier
form a countable space inside the Boolean-valued model. -/

open Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

set_option maxHeartbeats 1000000 in
/-- Every internal finite natural-valued graph is covered by the
checked enumeration of ground finite arrays, including mixed names. -/
theorem namedIidNaturalTrainingTuple_countable {Γ : B} (n : ℕ) :
    Γ ≤ bSet.injects_into (namedIidTrainingTuple (bSet.omega : bSet B) n) bSet.omega := by
  obtain ⟨e,he⟩ := Countable.exists_injective_nat (Fin n → ℕ)
  let graph (a : Fin n → ℕ) := namedTrainingArrayGraph (fun i => (bSet.of_nat (a i) : bSet B))
  let seq (k : ℕ) := if h : ∃ a, e a = k then graph h.choose else ∅
  have hseq (a : Fin n → ℕ) : seq (e a) = graph a := by
    let h : ∃ a', e a' = e a := ⟨a,rfl⟩
    unfold seq
    rw [dif_pos h,he h.choose_spec]
  apply injects_into_omega_of_checked_cover seq
  apply le_iInf
  intro s
  rw [← deduction]
  let D := Γ ⊓ (s ∈ᴮ namedIidTrainingTuple (bSet.omega : bSet B) n)
  obtain ⟨v,hv,hs⟩ := namedTrainingArrayGraph_exists
    (inf_le_right : D ≤ s ∈ᴮ namedIidTrainingTuple (bSet.omega : bSet B) n)
  let bit (i : Fin n) (k : ℕ) := (v i =ᴮ bSet.of_nat k)
  have hV (i : Fin n) : D ≤ ⨆ k : ℕ, bit i k := by
    have hi := hv i
    rw [bSet.mem_unfold] at hi
    exact hi.trans (iSup_le fun k => le_iSup_of_le k.down inf_le_right)
  have hChoice : D ≤ ⨆ a : Fin n → ℕ, ⨅ i, bit i (a i) :=
    (le_iInf hV).trans (finite_choice_cover bit)
  refine (le_inf le_rfl hChoice).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro a
  apply le_iSup_of_le (e a)
  rw [hseq]
  exact bSet.bv_trans (inf_le_left.trans hs)
    (namedTrainingArrayGraph_congr v (fun i => bSet.of_nat (a i)) (fun i => inf_le_right.trans (iInf_le _ i)))

/-- A finite tuple of labels from any internally countable label
carrier is internally countable. -/
theorem namedIidTrainingTuple_countable_of_labels {Γ : B} {Y : bSet B} (n : ℕ)
    (hY : Γ ≤ bSet.injects_into Y bSet.omega) :
    Γ ≤ bSet.injects_into (namedIidTrainingTuple Y n) bSet.omega :=
  bSet.injects_into_trans (functions_inject_of_codomain_injects hY) (namedIidNaturalTrainingTuple_countable n)

#print axioms namedIidNaturalTrainingTuple_countable
#print axioms namedIidTrainingTuple_countable_of_labels

end A4CH
