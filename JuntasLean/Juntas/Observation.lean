import Juntas.Correlated

/-! A single interface for independent pairs or consecutive edges of
a stationary path. Adjacent edges share one labeled endpoint. -/
noncomputable section
open scoped Classical
namespace Juntas

inductive Mode where
  | pairs
  | path

variable {X Y : Type} [Fintype X] [Fintype Y]
  {K R : X → Law X} {L : Y → Law Y}
def observe (mode : Mode) (K : X → Law X) (μ : Law X) (M : ℕ) : Law (Fin M → X × X) :=
  match mode with
  | .pairs => (jointStep K μ).iid M
  | .path => trajectory K 0 M μ

def both (f : X → Y) {M : ℕ} (z : Fin M → X × X) := Prod.map f f ∘ z

theorem observe_map {f : X → Y} (h : ∀ x, L (f x) = (K x).map f)
    (mode : Mode) (μ : Law X) (M : ℕ) :
    observe mode L (μ.map f) M = (observe mode K μ M).map (both f) := by
  cases mode with
  | pairs => rw [observe,observe,coupled_joint h,Law.iid_map]; rfl
  | path => exact coupled_path h μ 0 M

theorem observe_stable {ε : ℝ} (h : ∀ x, Close ε (K x) (R x))
    (mode : Mode) (μ : Law X) (M : ℕ) :
    Close (M*ε) (observe mode K μ M) (observe mode R μ M) := by
  cases mode with
  | pairs => exact (joint_stable h μ).iid M
  | path =>
    have he := trajectory_stable h 0 M (Close.refl μ (le_refl 0)) (le_refl 0)
    simpa only [Nat.cast_zero,add_zero,one_mul,zero_add] using he

omit [Fintype X] [Fintype Y] in
theorem map_both {f : X → Y} {Z : Type} (g : Y → Z) {M : ℕ} :
    both g ∘ (both f (M := M)) = both (g ∘ f) := rfl

theorem map_product {Z W : Type} [Fintype Z] [Fintype W] (μ : Law X) (ν : Law Y)
    (f : X → Z) (g : Y → W) :
    (μ.map f).prodLaw (ν.map g) = (μ.prodLaw ν).map (Prod.map f g) := by
  apply Law.ext_mean
  intro h
  simp only [Law.mean_prodLaw,Law.mean_map,Prod.map]

theorem map_first {Z : Type} [Fintype Z] (μ : Law X) (ν : Law Y)
    (f : X → Z) :
    (μ.map f).prodLaw ν = (μ.prodLaw ν).map (Prod.map f id) := by
  apply Law.ext_mean
  intro h
  simp only [Law.mean_prodLaw,Law.mean_map,Prod.map,id_eq]

end Juntas
