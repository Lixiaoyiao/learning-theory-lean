import A4CHNamedCutComplement
import A4CHNamedStrictLayerIntegral
import A4CHNamedProductSections
import A4CHNamedReferenceGraph

/-! Complementary product sections produce actual measurable training
scores, using the genuine test measure graph and relative complement. -/

open A4Borel A4BooleanReal Lattice
open scoped bSet Flypitch Classical

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

namespace NamedUnitTrainingScore

variable {Γ : B} {S σ : bSet B}

/-- The measurable strict sublevels of the given complementary value
are the strict superlevels of the actual original score. -/
def ofComplementaryValue (f : NamedUnitTrainingScore Γ S σ)
    (hσ : Γ ≤ sigmaFamilyValue S σ) (g : bSet B → bSet B)
    (ht : ∀ s, Γ ⊓ (s ∈ᴮ S) ≤ g s ∈ᴮ roundedCutCarrier B)
    (h0 : ∀ s, Γ ⊓ (s ∈ᴮ S) ≤ checkedCut 0 ⊆ᴮ g s)
    (h1 : ∀ s, Γ ⊓ (s ∈ᴮ S) ≤ g s ⊆ᴮ checkedCut 1)
    (hSum : ∀ s, Γ ⊓ (s ∈ᴮ S) ≤ addCut (f.value s) (g s) =ᴮ checkedCut 1) :
    NamedUnitTrainingScore Γ S σ where
  value := g
  sublevel q := f.strictSuperlevel (1-q)
  typed := ht
  nonnegative := h0
  bounded := h1
  measurable q := f.strictSuperlevel_measurable (1-q) hσ
  sublevelValue q s := (f.strictSuperlevel_mem _ _).trans
    (namedCut_complement_strictSublevel q (f.typed s) (ht s) (hSum s)).symm

end NamedUnitTrainingScore

set_option maxHeartbeats 1300000 in
/-- From actual test graph readings on a measurable section, a named
product complement has the complementary measurable score and genuine
test graph lookups on the same training carrier. -/
theorem namedRelationSection_complement_score {Γ : B} {S X σ τ U V graph nulls : bSet B}
    (f : NamedUnitTrainingScore Γ S σ) (hσ : Γ ≤ sigmaFamilyValue S σ)
    (ν : NamedProbabilityCutReading Γ X τ graph nulls) (hFun : Γ ≤ bSet.is_func graph)
    (hV : Γ ≤ relativeComplementValue (bSet.prod S X) U V)
    (hMeas : ∀ s, Γ ⊓ (s ∈ᴮ S) ≤ namedRelationSection X U s ∈ᴮ τ)
    (hRead : ∀ s, Γ ⊓ (s ∈ᴮ S) ≤ bSet.pair (namedRelationSection X U s) (f.value s) ∈ᴮ graph) :
    ∃ g : NamedUnitTrainingScore Γ S σ,
      (∀ s, g.value s = ν.mass (namedRelationSection X V s)) ∧
      ∀ s, Γ ⊓ (s ∈ᴮ S) ≤ bSet.pair (namedRelationSection X V s) (g.value s) ∈ᴮ graph := by
  let g (s : bSet B) := ν.mass (namedRelationSection X V s)
  have hSec (s : bSet B) : Γ ⊓ (s ∈ᴮ S) ≤ namedRelationSection X V s =ᴮ
      namedRelativeComplement X (namedRelationSection X U s) :=
    namedRelationSection_complement (inf_le_left.trans hV) inf_le_right
  have hMeasV (s : bSet B) : Γ ⊓ (s ∈ᴮ S) ≤ namedRelationSection X V s ∈ᴮ τ :=
    bSet.mem_congr (bSet.bv_symm (hSec s)) bSet.bv_refl
      (namedRelativeComplement_sigma (inf_le_left.trans ν.finite.sigma) (hMeas s))
  have hSum (s : bSet B) : Γ ⊓ (s ∈ᴮ S) ≤ addCut (f.value s) (g s) =ᴮ checkedCut 1 := by
    let Δ := Γ ⊓ (s ∈ᴮ S)
    let A := namedRelationSection X U s
    let AC := namedRelativeComplement X A
    have hΓ : Δ ≤ Γ := inf_le_left
    have hMs : Δ ≤ A ∈ᴮ τ := hMeas s
    have hCs : Δ ≤ AC ∈ᴮ τ := namedRelativeComplement_sigma (hΓ.trans ν.finite.sigma) hMs
    have hLookup : Δ ≤ bSet.pair A (ν.mass A) ∈ᴮ graph := (le_inf hΓ hMs).trans (ν.lookup A)
    have hF : Δ ≤ f.value s =ᴮ ν.mass A :=
      bSet.eq_of_is_func_of_eq (hΓ.trans hFun) bSet.bv_refl (hRead s) hLookup
    have hG : Δ ≤ g s =ᴮ ν.mass AC := (le_inf hΓ (hSec s)).trans (ν.finite.congr _ _)
    have hDis : Δ ≤ namedDisjointValue AC A := namedEventDifference_disjoint Δ X A
    have hAdd : Δ ≤ addCut (ν.mass AC) (ν.mass A) =ᴮ ν.mass (namedUnion₂ AC A) :=
      (le_inf (le_inf hΓ (le_inf hCs hMs)) hDis).trans (ν.finite.disjointAdd AC A)
    have hUnion : Δ ≤ namedUnion₂ AC A =ᴮ X :=
      namedEventDifference_union_of_subset (sigmaEvent_subset (hΓ.trans ν.finite.sigma) hMs)
    have hUnit : Δ ≤ ν.mass (namedUnion₂ AC A) =ᴮ checkedCut 1 :=
      bSet.bv_trans ((le_inf hΓ hUnion).trans (ν.finite.congr _ _)) (hΓ.trans ν.one)
    exact bSet.bv_trans (addCut_congr hF hG)
      (bSet.bv_trans (le_top.trans (addCut_comm _ _)) (bSet.bv_trans hAdd hUnit))
  let h := f.ofComplementaryValue hσ g
    (fun s => (le_inf inf_le_left (hMeasV s)).trans (ν.finite.typed _))
    (fun s => (le_inf inf_le_left (hMeasV s)).trans (ν.finite.nonnegative _))
    (fun s => (le_inf inf_le_left (hMeasV s)).trans (ν.finite.bounded _)) hSum
  exact ⟨h,fun _ => rfl,fun s => (le_inf inf_le_left (hMeasV s)).trans (ν.lookup _)⟩

#print axioms NamedUnitTrainingScore.ofComplementaryValue
#print axioms namedRelationSection_complement_score

end A4CH
