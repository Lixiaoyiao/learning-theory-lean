import Juntas.Correlated

/-! Padded coordinates can be wired in any order. The noise kernel
commutes with the wiring, and uniform fresh padding preserves risk. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Pairing
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype α] [DecidableEq α]
    {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1)

def permute (e : ι ≃ α) : Cube ι ≃ Cube α where
  toFun x := x ∘ e.symm
  invFun y := y ∘ e
  left_inv x := by funext i; simp
  right_inv y := by funext i; simp

theorem permute_step (e : ι ≃ α) (x : Cube ι) :
    noiseStep h₀ h₁ (permute e x) = (noiseStep h₀ h₁ x).map (permute e) := by
  apply Law.ext_mean
  intro f
  rw [Law.mean_map,Law.mean,← (permute e).sum_comp,Law.mean]
  apply sum_congr rfl
  intro y _
  rw [step_weight,step_weight]
  simp only [noiseLaw,Law.piLaw]
  rw [← e.prod_comp]
  simp [permute,shift]

variable (e : ι ⊕ κ ≃ α)

def combine : (Cube ι × Cube κ) ≃ Cube α := (joinCube ι κ).trans (permute e)
def expand (f : Cube ι → Bool) : Cube α → Bool := fun x => f ((combine e).symm x).1
def lift (p : Example (Cube ι) × Cube κ) : Example (Cube α) :=
  (combine e (p.1.1,p.2),p.1.2)
def label (f : Cube ι → Bool) : (Cube ι × Cube κ) → Example (Cube ι) × Cube κ :=
  Prod.map (tag f) id

omit [Fintype ι] [Fintype κ] [Fintype α] [DecidableEq ι] [DecidableEq κ] [DecidableEq α] in
theorem consistent_tag (f : Cube ι → Bool) :
    lift e ∘ label (κ := κ) f = tag (expand e f) ∘ combine e := by
  funext x
  simp [lift,label,tag,expand]

theorem product_kernel (x : Cube ι × Cube κ) :
    noiseStep h₀ h₁ (combine e x) =
      (productStep (noiseStep h₀ h₁) (noiseStep h₀ h₁) x).map (combine e) := by
  rw [combine,Equiv.trans_apply,permute_step,sum_noise,Law.map_comp]
  rfl

omit [Fintype ι] [Fintype κ] [Fintype α] [DecidableEq ι] [DecidableEq κ] in
theorem padded_junta {r : ℕ} {f : Cube ι → Bool} (hf : IsJunta f r) :
    IsJunta (expand e f) r := by
  obtain ⟨S,hS,hd⟩ := hf
  refine ⟨S.image (fun i => e (.inl i)),card_image_le.trans hS,?_⟩
  intro x y h
  exact hd _ _ fun i hi => h _ (mem_image_of_mem _ hi)

theorem expanded_risk {Ω : Type} [Fintype Ω] (ν : Law Ω) (f : Cube ι → Bool)
    (g : Cube α → Ω → Bool) :
    risk (labeled f) ((Law.uniform (Cube κ)).prodLaw ν)
      (fun x z => g (combine e (x,z.1)) z.2) =
    risk (labeled (expand e f)) ν g := by
  rw [risk,risk,labeled,labeled,Law.mean_prodLaw,Law.mean_map,Law.mean_prodLaw,Law.mean_map,
    ← Law.map_equiv_uniform (combine e),Law.mean_map,← Law.uniform_prod,Law.mean_prodLaw]
  simp only [Law.mean_prodLaw,expand,Equiv.symm_apply_apply]
  rfl

end Juntas.Pairing
