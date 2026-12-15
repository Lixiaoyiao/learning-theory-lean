import Juntas.Observation
import Juntas.EmbedCore

/-! Exact product experiment for the padded trajectory. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Pairing
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype α] [DecidableEq α] (e : ι ⊕ κ ≃ α)
    {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (h : Fintype.card ι*ρ ≤ 1)
    (mode : Mode) (t M : ℕ)

abbrev State (ι κ : Type) := Example (Cube ι) × Cube κ
abbrev Tape (α : Type) (M : ℕ) :=
  Fin M → Example (Cube α) × Example (Cube α)

def targetLaw (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (mode : Mode) (M : ℕ) (f : Cube α → Bool) :=
  (observe mode (noiseStep h₀ h₁) (Law.uniform (Cube α)) M).map (both (tag f))

def initial (κ : Type) [Fintype κ] [DecidableEq κ] (μ : Law (Example (Cube ι))) :=
  μ.prodLaw (Law.uniform (Cube κ))

def update (κ : Type) [Fintype κ] [DecidableEq κ] (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1)
    (h : Fintype.card ι*ρ ≤ 1) (t : ℕ) (μ : Law (Example (Cube ι))) :
    State ι κ → Law (State ι κ) :=
  productStep (simulateStep h₀ h₁ h μ t) (noiseStep h₀ h₁)

def generated (e : ι ⊕ κ ≃ α) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1)
    (h : Fintype.card ι*ρ ≤ 1) (mode : Mode) (t M : ℕ)
    (μ : Law (Example (Cube ι))) :=
  (observe mode (update κ h₀ h₁ h t μ) (initial κ μ) M).map (both (lift e))

abbrev latent (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] :=
  (Law.uniform (Cube ι)).prodLaw (Law.uniform (Cube κ))

theorem start_product (f : Cube ι → Bool) :
    initial κ (labeled f) = (latent ι κ).map (label f) :=
  map_first _ _ _

theorem step_product (f : Cube ι → Bool) (x : Cube ι × Cube κ) :
    update κ h₀ h₁ h t (labeled f) (label f x) =
      (productStep (refusedStep h₀ h₁ h t) (noiseStep h₀ h₁) x).map (label f) := by
  change (simulateStep h₀ h₁ h (labeled f) t (tag f x.1)).prodLaw (noiseStep h₀ h₁ x.2) = _
  rw [step_label]
  exact map_first _ _ _

theorem pad_target (f : Cube ι → Bool) :
    targetLaw h₀ h₁ mode M (expand e f) =
      (observe mode (productStep (noiseStep h₀ h₁) (noiseStep h₀ h₁)) (latent ι κ) M).map
      (both (tag (expand e f) ∘ combine e)) := by
  have he : (latent ι κ).map (combine e) = Law.uniform _ := by
    rw [latent,Law.uniform_prod,Law.map_equiv_uniform]
  rw [targetLaw,← he,observe_map (product_kernel h₀ h₁ e),Law.map_comp,map_both]

theorem padded_error (f : Cube ι → Bool) :
    Close (M*(3/4:ℝ)^t) (generated e h₀ h₁ h mode t M (labeled f))
      (targetLaw h₀ h₁ mode M (expand e f)) := by
  rw [generated,start_product,observe_map (step_product h₀ h₁ h t f),
    Law.map_comp,map_both,consistent_tag,pad_target]
  apply Close.map
  apply observe_stable
  exact fun x => (rejection_transition _ _ h t x.1).product_right _

end Juntas.Pairing
