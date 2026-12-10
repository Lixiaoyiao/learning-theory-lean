import A4CHNamedProductMonotoneIntegral
import A4CHNamedIntegralCongruence
import A4CHNamedSectionScoreFamily

/-! Restrict actual probability readings and score integrals to a
smaller model condition, keeping their pointwise names intact. -/

open A4Borel A4BooleanReal Lattice
open scoped bSet Flypitch Classical

noncomputable section
namespace A4CH

variable {B I : Type} [NontrivialCompleteBooleanAlgebra B]

namespace NamedUnitTrainingScore

def on {G D : B} {S σ : bSet B} (f : NamedUnitTrainingScore G S σ) (hDG : D ≤ G) :
    NamedUnitTrainingScore D S σ where
  value := f.value
  sublevel := f.sublevel
  typed s := (inf_le_inf_right _ hDG).trans (f.typed s)
  nonnegative s := (inf_le_inf_right _ hDG).trans (f.nonnegative s)
  bounded s := (inf_le_inf_right _ hDG).trans (f.bounded s)
  measurable q := hDG.trans (f.measurable q)
  sublevelValue q s := by
    let D₀ := D ⊓ (s ∈ᴮ S)
    let G₀ := G ⊓ (s ∈ᴮ S)
    have h : D₀ ≤ G₀ := inf_le_inf_right _ hDG
    change D₀ ⊓ (s ∈ᴮ f.sublevel q) = D₀ ⊓ (checkedCut q ⊆ᴮ f.value s)ᶜ
    calc
      _ = D₀ ⊓ (G₀ ⊓ (s ∈ᴮ f.sublevel q)) := by rw [← inf_assoc,inf_eq_left.mpr h]
      _ = D₀ ⊓ (G₀ ⊓ (checkedCut q ⊆ᴮ f.value s)ᶜ) := congrArg (D₀ ⊓ ·) (f.sublevelValue q s)
      _ = _ := by rw [← inf_assoc,inf_eq_left.mpr h]

theorem on_integral {G D : B} {S σ : bSet B} (f : NamedUnitTrainingScore G S σ) (hDG : D ≤ G)
    (μ : bSet B → bSet B) :
    (f.on hDG).namedIntegral μ = f.namedIntegral μ := rfl

end NamedUnitTrainingScore

theorem namedRelationSection_indexedUnion (X s : bSet B) (E : I → bSet B) :
    (⊤ : B) ≤ namedRelationSection X (namedIndexedUnion E) s =ᴮ
      namedIndexedUnion (fun i => namedRelationSection X (E i) s) := by
  apply namedEvent_eq_of_mem
  intro x
  simp only [namedRelationSection_mem,namedIndexedUnion_mem,top_inf_eq,inf_iSup_eq']

theorem namedChargePrefix_mono {G : B} (E : ℕ → bSet B) {n m : ℕ} (h : n ≤ m) :
    G ≤ namedChargePrefix E n ⊆ᴮ namedChargePrefix E m := by
  apply namedEvent_subset_of_mem
  intro z
  simp only [namedChargePrefix,namedIndexedUnion_mem,inf_iSup_eq']
  apply iSup_le
  intro i
  let k : Fin m := ⟨i.val,lt_of_lt_of_le i.isLt h⟩
  exact le_iSup_of_le k inf_le_right

theorem namedRelationSection_union₂ (X s U V : bSet B) :
    (⊤ : B) ≤ namedRelationSection X (namedUnion₂ U V) s =ᴮ
      namedUnion₂ (namedRelationSection X U s) (namedRelationSection X V s) := by
  apply namedEvent_eq_of_mem
  intro x
  simp only [namedRelationSection_mem,namedUnion₂_mem,top_inf_eq,inf_sup_left]

#print axioms NamedUnitTrainingScore.on_integral
#print axioms namedRelationSection_indexedUnion

end A4CH
