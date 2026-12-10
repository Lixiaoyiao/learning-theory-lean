import A4CHAtomicFibreSuccessBridge
import A4CHNamedOmegaScoreTable

/-! Measurability of the atomic branch is transported from all checked
target readings to every target name in the actual mixed formula. -/

open Lattice A4Borel A4SectionRisk
open scoped Flypitch bSet

noncomputable section
namespace A4CH
variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem modelSuccessAt_target_ext (d : ModelRiskCutNames B) (rule s x : bSet B) :
    bSet.B_ext (fun t => successAtValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier t s x) := by
  unfold successAtValue
  have hk (G a : bSet B) : bSet.B_ext (fun t => bSet.pair (bSet.pair t (bSet.pair s x)) a ∈ᴮ G) :=
    bSet.B_ext_term (fun p => bSet.pair p a ∈ᴮ G) (fun t => bSet.pair t (bSet.pair s x))
      bSet.B_ext_pair_mem_left (fun h => bSet.pair_congr h bSet.bv_refl)
  exact bSet.B_ext_iSup (h := fun a => bSet.B_ext_inf bSet.B_ext_const
    (bSet.B_ext_iSup (h := fun y => bSet.B_ext_inf bSet.B_ext_const
      (bSet.B_ext_inf (bSet.B_ext_inf (hk d.obsGraph a) (hk d.labelGraph y)) bSet.B_ext_const))))

theorem namedModelSuccessSection_target_congr {Γ : B} (d : ModelRiskCutNames B) (rule s : bSet B)
    {t u : bSet B} (h : Γ ≤ t =ᴮ u) :
    Γ ≤ namedModelSuccessSection d rule t s =ᴮ namedModelSuccessSection d rule u s := by
  have step (t u : bSet B) (h : Γ ≤ t =ᴮ u) :
      Γ ≤ namedModelSuccessSection d rule t s ⊆ᴮ namedModelSuccessSection d rule u s := by
    apply namedEvent_subset_of_mem
    intro x
    rw [namedModelSuccessSection_mem,namedModelSuccessSection_mem]
    exact le_inf (inf_le_right.trans inf_le_left)
      ((le_inf (inf_le_left.trans h) (inf_le_right.trans inf_le_right)).trans
        (modelSuccessAt_target_ext d rule s x t u))
  exact bSet.subset_ext (step t u h) (step u t (bSet.bv_symm h))

/-- The canonical atomic fibre guarantees are the actual atomic
section-measurability premise for all targets in the mixed rule. -/
theorem namedAtomicSection_all_targets {Γ : B} (d : ModelRiskCutNames B) (t : (omegaOne : bSet B).type → bSet B)
    (At rule : bSet B)
    (hCover : ∀ u : bSet B, Γ ⊓ (u ∈ᴮ d.targets) ≤ ⨆ i, u =ᴮ t i)
    (hLocal : ∀ i s, (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ At) ≤
      namedModelSuccessSection d rule (t i) s ∈ᴮ d.testComplete) :
    ∀ u : bSet B, Γ ⊓ (u ∈ᴮ d.targets) ≤ ⨅ s : bSet B, ((s ∈ᴮ d.training) ⊓ (s ∈ᴮ At)) ⟹
      (namedModelSuccessSection d rule u s ∈ᴮ d.testComplete) := by
  intro u
  apply le_iInf
  intro s
  rw [← deduction]
  let D := (Γ ⊓ (u ∈ᴮ d.targets)) ⊓ ((s ∈ᴮ d.training) ⊓ (s ∈ᴮ At))
  have h := (inf_le_left : D ≤ Γ ⊓ (u ∈ᴮ d.targets)).trans (hCover u)
  refine (le_inf le_rfl h).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro i
  let K := D ⊓ (u =ᴮ t i)
  have hK : K ≤ (Γ ⊓ (s ∈ᴮ d.training)) ⊓ (s ∈ᴮ At) :=
    le_inf (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left))
      (inf_le_left.trans (inf_le_right.trans inf_le_left))) (inf_le_left.trans (inf_le_right.trans inf_le_right))
  have he := namedModelSuccessSection_target_congr d rule s (show K ≤ u =ᴮ t i from inf_le_right)
  exact bSet.mem_congr (bSet.bv_symm he) bSet.bv_refl (hK.trans (hLocal i s))

#print axioms namedAtomicSection_all_targets

end A4CH
