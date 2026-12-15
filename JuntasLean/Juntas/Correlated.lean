import Juntas.PathMap

/-! Section 2: a capped simulation with oracle access only to the
independent labeled law, for pairs and for stationary trajectories. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (h : Fintype.card ι * ρ ≤ 1)

def tag {X : Type} (f : X → Bool) (x : X) : Example X := (x,f x)

/-- The previous labeled point can be reused on timeout. -/
def simulateStep (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (h : Fintype.card ι * ρ ≤ 1) (μ : Law (Example (Cube ι))) (t : ℕ) (p : Example (Cube ι)) :=
  tries μ (fun z => keepStep ρ p.1 z.1)
    (fun z => keepStep_range h₀ h₁ h p.1 z.1) (Law.point p) t

theorem step_label (f : Cube ι → Bool) (t : ℕ) (x : Cube ι) :
    simulateStep h₀ h₁ h (labeled f) t (tag f x) = (refusedStep h₀ h₁ h t x).map (tag f) := by
  have hp : Law.point (tag f x) = (Law.point x).map (tag f) := by
    apply Law.ext_mean
    intro g
    rw [Law.mean_point,Law.mean_map,Law.mean_point]
  rw [simulateStep,hp]
  exact tries_map _ _ (fun _ => rfl) _ _ _

theorem simulated_pairs (f : Cube ι → Bool) (t M : ℕ) :
    Close (M * ((3/4:ℝ)^t))
      ((jointStep (simulateStep h₀ h₁ h (labeled f) t) (labeled f)).iid M)
      (((pairLaw ρ h₀ h₁ ι).map (Prod.map (tag f) (tag f))).iid M) := by
  have hh := coupled_joint (step_label h₀ h₁ h f t) (Law.uniform _)
  change jointStep _ (labeled f) = _ at hh
  rw [hh,← joint_noise]
  exact ((joint_stable (rejection_transition h₀ h₁ h t) _).map _).iid _

theorem simulated_path (f : Cube ι → Bool) (t M : ℕ) :
    Close (M * ((3/4:ℝ)^t))
      (trajectory (simulateStep h₀ h₁ h (labeled f) t) 0 M (labeled f))
      ((trajectory (noiseStep h₀ h₁) 0 M (Law.uniform _)).map
        (fun z => Prod.map (tag f) (tag f) ∘ z)) := by
  have hh := coupled_path (step_label h₀ h₁ h f t) (Law.uniform _) 0 M
  change trajectory _ _ _ (labeled f) = _ at hh
  rw [hh]
  have hh' := trajectory_stable (rejection_transition h₀ h₁ h t) 0 M
    (Close.refl (Law.uniform _) (le_refl 0)) (le_refl 0)
  simp only [Nat.cast_zero,add_zero,one_mul,zero_add] at hh'
  exact hh'.map _

def joinCube (ι κ : Type) : (Cube ι × Cube κ) ≃ Cube (ι ⊕ κ) :=
  ⟨fun z => Sum.elim z.1 z.2,fun x => (x ∘ Sum.inl,x ∘ Sum.inr),fun _ => rfl,
    fun _ => by funext a; cases a <;> rfl⟩

theorem sum_noise (x : Cube ι × Cube κ) :
    noiseStep h₀ h₁ (joinCube ι κ x) =
      (productStep (noiseStep h₀ h₁) (noiseStep h₀ h₁) x).map (joinCube ι κ) := by
  apply Law.ext_mean
  intro g
  rw [Law.mean_map,Law.mean,← (joinCube ι κ).sum_comp,Law.mean]
  apply sum_congr rfl
  intro z _
  rw [step_weight,productStep]
  change _ = ((noiseStep h₀ h₁ x.1).w z.1 * (noiseStep h₀ h₁ x.2).w z.2) * _
  rw [step_weight,step_weight]
  simp only [noiseLaw,Law.piLaw,Fintype.prod_sum_type]
  rfl

theorem padding_risk {Ω : Type} [Fintype Ω] (ν : Law Ω) (f : Cube ι → Bool)
    (g : Cube (ι ⊕ κ) → Ω → Bool) :
    risk (labeled f) ((Law.uniform (Cube κ)).prodLaw ν)
      (fun x z => g (joinCube ι κ (x,z.1)) z.2) =
    risk (labeled fun x => f (x ∘ Sum.inl)) ν g := by
  rw [risk,risk,labeled,labeled,Law.mean_prodLaw,Law.mean_map,Law.mean_prodLaw,Law.mean_map,
    ← Law.map_equiv_uniform (joinCube ι κ),Law.mean_map,← Law.uniform_prod,Law.mean_prodLaw]
  simp only [Law.mean_prodLaw]
  rfl

end Juntas
