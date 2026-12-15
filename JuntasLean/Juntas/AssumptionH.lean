import Juntas.SourceProgram
import Juntas.Realizations

/-! Hypothesis H at the distribution in the paper, including a
single shared *uniform* secret, and the d³-sample requirement.
Efficiency is a premise about uniform implementations in a specified
model. The reduction itself will work even for each fixed secret. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas.LWE
open Gaussian Resource

abbrev SourceTest (d : ℕ) := (SourceLength d → Row (Fin d) (modulus d)) → ℝ

def challenge (d : ℕ) {U : ℝ} (h : 0 < U) :=
  (Law.uniform (Fin d → ZMod (modulus d))).bind fun s =>
    equations (SourceLength d) s (wrap h (modulus d))

def Wins (d : ℕ) (U : ℝ) (f : SourceTest d) (γ : ℝ) :=
  Test f ∧ ∃ h : 0 < U, γ ≤ (challenge d h).mean f - (Law.uniform _).mean f

theorem fixed_to_uniform {d : ℕ} {U δ γ : ℝ} {h : 0 < U} {f : SourceTest d}
    (hf : Distinguishes d (modulus d) (wrap h (modulus d)) δ f) (hg : γ ≤ δ) :
    Wins d U f γ := by
  refine ⟨hf.1,h,?_⟩
  rw [challenge,Law.mean_bind,le_sub_iff_add_le]
  refine le_trans (le_of_eq ((Law.uniform (Fin d → ZMod (modulus d))).mean_const _).symm) ?_
  exact Law.mean_mono _ fun s => le_sub_iff_add_le.mp (hg.trans (hf.2 s))

abbrev LweModel := Model SourceTest

def H (C : LweModel) (β c : ℝ) :=
  ∀ F, C.BelowScale F (sourceScale β) →
    ¬ (∀ᶠ d in atTop, Wins d (c^2*d) (F d) (1/3))

variable {β c : ℝ} {C : LweModel} {n T : ℕ → ℕ} {F : ∀ d, SourceTest d}

def workSize (n T : ℕ → ℕ) (d : ℕ) := n d + d + T d

theorem H.excludes (h : H C β c) (hb : 0 < β)
    (hn : Below β n) (ht : Below β T) (hf : C.PolynomialIn F (workSize n T)) :
    ¬ (∀ᶠ d in atTop, Wins d (c^2*d) (F d) (1/3)) :=
  h F (hf.fast (source_poly hb hn ht))

/-- Training and evaluation with a clocked stream interface. -/
structure StreamMachine (n : ℕ) where
  X : Type
  R : Type
  Ω : Type
  [outputs : Fintype X]
  [tosses : Fintype R]
  [coins : Fintype Ω]
  code : Clock.Stream (Cube (Fin n)) X R Ω

attribute [instance] StreamMachine.outputs StreamMachine.tosses StreamMachine.coins

namespace StreamMachine
variable {v d B k N r : ℕ} {U : ℝ} (A : StreamMachine v)

def learns (B : ℕ) (P : PAC.Concept v) :=
  A.code.Fits B ∧ ∀ f, P f →
    2/3 ≤ success A.code.coins A.code.eval (A.code.routine B) (labeled f) (1/4)

def implements (d N k : ℕ) (F : SourceTest d) :=
  ∃ (_h : NeZero (N.choose k)) (V : Device d v k N), F = V.auto A.code

theorem implementation (hh : Ready d v N k r B U) : ∃ F, A.implements d N k F := by
  letI := hh.support
  obtain ⟨V⟩ := hh.device
  exact ⟨V.auto A.code,hh.support,V,rfl⟩

theorem reduction {f : SourceTest d} (hh : Ready d v N k r B U)
    (hf : A.implements d N k f) {P : PAC.Concept v}
    (hp : PAC.junta v r ≤ P) (hl : A.learns B P) : Wins d U f (1/3) := by
  obtain ⟨_,V,rfl⟩ := hf
  apply fixed_to_uniform (hh.auto V A.code hl.1 ?_) (by norm_num)
  exact fun f hj => (sub_le_self _ (by norm_num : (0:ℝ) ≤ 1/20)).trans (hl.2 f (hp f hj))

end StreamMachine
end Juntas.LWE
