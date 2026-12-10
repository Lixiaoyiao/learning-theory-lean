import A4CHNamedStrictLayerIntegral
import A4CHNamedProductSections
import A4CHNamedReferenceGraph

/-! The product-section integral identity is preserved by arbitrary
increasing unions of model events. -/

open A4BooleanReal A4Borel Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

theorem countableCutSup_congr {G : B} (C D : ℕ → bSet B)
    (h : ∀ n, G ≤ C n =ᴮ D n) : G ≤ countableCutSup C =ᴮ countableCutSup D := by
  apply namedCut_eq_of_checked_mem (C := countableCutSup C) (D := countableCutSup D)
    (le_top.trans (cutName_subset _)) (le_top.trans (cutName_subset _))
  intro q
  simp only [countableCutSup_mem,inf_iSup_eq']
  apply iSup_congr
  intro n
  exact le_antisymm
    (le_inf inf_le_left (bSet.mem_congr bSet.bv_refl (inf_le_left.trans (h n)) inf_le_right))
    (le_inf inf_le_left (bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans (h n))) inf_le_right))

namespace NamedProbabilityCutReading

variable {G : B} {S X σ τ ρ tr te jt tn xn jn : bSet B}

set_option maxHeartbeats 1450000 in
/-- Actual test-section scores and their joint integration identity pass
to an increasing union, for the same three named probability graphs. -/
theorem section_integral_from_below
    (train : NamedProbabilityCutReading G S σ tr tn)
    (test : NamedProbabilityCutReading G X τ te xn)
    (joint : NamedProbabilityCutReading G (bSet.prod S X) ρ jt jn)
    (E : ℕ → bSet B) (hE : ∀ n, G ≤ E n ∈ᴮ ρ)
    (hInc : ∀ i j : ℕ, i ≤ j → G ≤ E i ⊆ᴮ E j)
    (hSec : ∀ n s, G ⊓ (s ∈ᴮ S) ≤ namedRelationSection X (E n) s ∈ᴮ τ)
    (f : ℕ → NamedUnitTrainingScore G S σ)
    (hVal : ∀ n s, G ⊓ (s ∈ᴮ S) ≤ (f n).value s =ᴮ test.mass (namedRelationSection X (E n) s))
    (hEq : ∀ n, G ≤ (f n).namedIntegral train.mass =ᴮ joint.mass (E n)) :
    let U := namedIndexedUnion E
    let g := NamedUnitTrainingScore.countableSup f train.finite.sigma
    (G ≤ U ∈ᴮ ρ) ∧ (∀ s, G ⊓ (s ∈ᴮ S) ≤ namedRelationSection X U s ∈ᴮ τ) ∧
      (∀ s, G ⊓ (s ∈ᴮ S) ≤ g.value s =ᴮ test.mass (namedRelationSection X U s)) ∧
      G ≤ g.namedIntegral train.mass =ᴮ joint.mass U := by
  let U := namedIndexedUnion E
  let g := NamedUnitTrainingScore.countableSup f train.finite.sigma
  have hSecUnion (s : bSet B) := namedRelationSection_countable_union X s E
  have hMeas (s : bSet B) : G ⊓ (s ∈ᴮ S) ≤
      namedIndexedUnion (fun n => namedRelationSection X (E n) s) ∈ᴮ τ :=
    namedIndexedUnion_sigma _ (inf_le_left.trans test.finite.sigma) (fun n => hSec n s)
  have hSecInc (s : bSet B) (i j : ℕ) (hij : i ≤ j) :
      G ⊓ (s ∈ᴮ S) ≤ namedRelationSection X (E i) s ⊆ᴮ namedRelationSection X (E j) s :=
    namedRelationSection_mono X s (inf_le_left.trans (hInc i j hij))
  refine ⟨namedIndexedUnion_sigma _ joint.finite.sigma hE,
    fun s => bSet.mem_congr (bSet.bv_symm (le_top.trans (hSecUnion s))) bSet.bv_refl (hMeas s), ?_, ?_⟩
  · intro s
    let D := G ⊓ (s ∈ᴮ S)
    let F := fun n => namedRelationSection X (E n) s
    have he := test.countable.from_below test.finite.sigma F (show D ≤ G from inf_le_left)
      (fun n => hSec n s) (hSecInc s)
    have hm : D ≤ test.mass (namedRelationSection X U s) =ᴮ test.mass (namedIndexedUnion F) :=
      (le_inf inf_le_left (le_top.trans (hSecUnion s))).trans (test.finite.congr _ _)
    exact bSet.bv_trans (countableCutSup_congr _ _ (fun n => hVal n s))
      (bSet.bv_trans (bSet.bv_symm he) (bSet.bv_symm hm))
  · have hMono (i j : ℕ) (hij : i ≤ j) (s : bSet B) :
        G ⊓ (s ∈ᴮ S) ≤ (f i).value s ⊆ᴮ (f j).value s := by
      have h := test.countable.mono_of_subset inf_le_left (hSec i s) (hSec j s) (hSecInc s i j hij)
      exact bSet.bv_rw'' (bSet.bv_symm (hVal j s))
        (bSet.bv_rw'' (bSet.bv_symm (hVal i s)) h bSet.B_ext_subset_left) bSet.B_ext_subset_right
    exact bSet.bv_trans (NamedUnitTrainingScore.namedIntegral_countableSup f train.countable train.finite.sigma hMono)
      (bSet.bv_trans (countableCutSup_congr _ _ hEq)
        (bSet.bv_symm (joint.countable.from_below joint.finite.sigma E le_rfl hE hInc)))

end NamedProbabilityCutReading

#print axioms NamedProbabilityCutReading.section_integral_from_below

end A4CH
