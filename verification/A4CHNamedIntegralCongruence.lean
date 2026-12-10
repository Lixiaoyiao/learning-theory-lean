import A4CHNamedStrictLayerIntegral
import A4CHNamedProbabilityGraphBuild

/-! Local extensionality of actual named score integrals. -/

open A4Borel A4BooleanReal Lattice
open scoped bSet Flypitch Classical BigOperators

noncomputable section
namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem namedStrictSuperlevel_subset_of_values_on {Γ₁ Γ₂ D : B} {X σ : bSet B}
    (f : NamedUnitTrainingScore Γ₁ X σ) (g : NamedUnitTrainingScore Γ₂ X σ)
    (hf : D ≤ Γ₁) (hg : D ≤ Γ₂) (q : ℚ)
    (h : ∀ s, D ⊓ (s ∈ᴮ X) ≤ f.value s ⊆ᴮ g.value s) :
    D ≤ f.strictSuperlevel q ⊆ᴮ g.strictSuperlevel q := by
  apply namedEvent_subset_of_mem
  intro s
  let E := D ⊓ (s ∈ᴮ f.strictSuperlevel q)
  have hX : E ≤ s ∈ᴮ X :=
    bSet.mem_of_mem_subset (le_top.trans (f.strictSuperlevel_subset q)) inf_le_right
  have hF : E ≤ rationalTag q ∈ᴮ f.value s :=
    ((le_inf (le_inf (inf_le_left.trans hf) hX) inf_le_right).trans_eq (f.strictSuperlevel_mem q s)).trans inf_le_right
  have hG : E ≤ rationalTag q ∈ᴮ g.value s :=
    bSet.mem_of_mem_subset ((le_inf inf_le_left hX).trans (h s)) hF
  exact ((le_inf (le_inf (inf_le_left.trans hg) hX) hG).trans_eq (g.strictSuperlevel_mem q s).symm).trans
    inf_le_right

set_option maxHeartbeats 1400000 in
/-- Independently chosen score names have the same actual integral on
every condition where their pointwise values agree. -/
theorem NamedUnitTrainingScore.namedIntegral_congr_on {Γ₁ Γ₂ G D : B} {X σ : bSet B}
    (f : NamedUnitTrainingScore Γ₁ X σ) (g : NamedUnitTrainingScore Γ₂ X σ)
    (hf : D ≤ Γ₁) (hg : D ≤ Γ₂) (hD : D ≤ G) {μ : bSet B → bSet B}
    (law : NamedFiniteCutLaw G X σ μ)
    (h : ∀ s, D ⊓ (s ∈ᴮ X) ≤ f.value s =ᴮ g.value s) :
    D ≤ f.namedIntegral μ =ᴮ g.namedIntegral μ := by
  have hEv (q : ℚ) : D ≤ f.strictSuperlevel q =ᴮ g.strictSuperlevel q := by
    have hSub (s : bSet B) := (h s).trans (bSet.subset_subset_of_eq (f.value s) (g.value s))
    exact bSet.subset_ext
      (namedStrictSuperlevel_subset_of_values_on f g hf hg q (fun s => (hSub s).trans inf_le_left))
      (namedStrictSuperlevel_subset_of_values_on g f hg hf q (fun s => (hSub s).trans inf_le_right))
  apply countableCutSup_congr_on
  intro m
  apply scaleCut_congr
  apply finiteCutSum_congr
  intro j
  exact (le_inf hD (hEv (cutMeshValue (m+1) (j.val+1)))).trans (law.congr _ _)

#print axioms NamedUnitTrainingScore.namedIntegral_congr_on

end A4CH
