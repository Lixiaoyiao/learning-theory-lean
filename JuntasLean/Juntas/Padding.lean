import Juntas.Advantage

/-! Uniform padding and postprocessing of entire independent batches. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas
variable {X Y V Z : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype Z]

def labeled [Nonempty X] (f : X → Bool) : Law (Example X) :=
  (Law.uniform X).map fun x => (x,f x)

def padExample [Nonempty V] (E : X × V ≃ Y) (z : Example X) : Law (Example Y) :=
  (Law.uniform V).map fun v => (E (z.1,v),z.2)

theorem pad_labeled [Nonempty X] [Nonempty V] [Nonempty Y] (E : X × V ≃ Y)
    {f : X → Bool} {g : Y → Bool} (h : ∀ z, g (E z) = f z.1) :
    (labeled f).bind (padExample E) = labeled g := by
  apply Law.ext_mean
  intro u
  rw [labeled,labeled,Law.mean_bind,Law.mean_map,Law.mean_map,← Law.map_equiv_uniform E,
    Law.mean_map,← Law.uniform_prod,Law.mean_prodLaw]
  simp only [padExample,Law.mean_map,h]

theorem pad_uniform [Nonempty X] [Nonempty V] [Nonempty Y] (E : X × V ≃ Y) :
    (Law.uniform _).bind (padExample E) = Law.uniform _ := by
  apply Law.ext_mean
  intro u
  rw [Law.mean_bind,← Law.uniform_prod,← Law.uniform_prod,Law.mean_prodLaw,
    Law.mean_prodLaw,← Law.map_equiv_uniform E,Law.mean_map,← Law.uniform_prod,Law.mean_prodLaw]
  apply congrArg (Law.uniform X).mean
  funext x
  simp only [padExample, Law.mean_map]
  exact Law.mean_comm _ _ (fun b v => u (E (x,v),b))

theorem Close.iid_kernel {ε : ℝ} {μ ν : Law X} {m : ℕ}
    (h : Close ε (μ.iid m) (ν.iid m)) (k : X → Law Y) :
    Close ε ((μ.bind k).iid m) ((ν.bind k).iid m) := by
  rw [Law.iid_bind,Law.iid_bind]
  exact h.bind _

/-- Postprocessing of a simulator need not know the secret. -/
theorem pad_simulator [Nonempty X] [Nonempty V] [Nonempty Y] [Nonempty Z]
    {ε : ℕ → ℝ} (K : Z → Law (Example X)) (E : X × V ≃ Y)
    (hn : (Law.uniform _).bind K = Law.uniform _)
    {f : X → Bool} {g : Y → Bool} (h : ∀ z, g (E z) = f z.1) (μ : Law Z)
    (hp : ∀ m, Close (ε m) ((μ.bind K).iid m) ((labeled f).iid m)) :
    ((Law.uniform _).bind fun z => (K z).bind (padExample E)) = Law.uniform _ ∧
    ∀ m, Close (ε m) ((μ.bind fun z => (K z).bind (padExample E)).iid m)
      ((labeled g).iid m) := by
  rw [← Law.bind_assoc,hn,pad_uniform]
  refine ⟨rfl,fun m => ?_⟩
  rw [← Law.bind_assoc,← pad_labeled E h]
  exact (hp m).iid_kernel _

end Juntas
