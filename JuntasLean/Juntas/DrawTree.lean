import Juntas.Trajectory

/-! Error accumulation for adaptive requests, with a pathwise cap.
Calls can have different finite response types and the next request
can depend on every previous answer. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Sampling

inductive Script (I : Type) (X : I → Type) (Y : Type) : ℕ → Type
  | done (n : ℕ) (y : Y) : Script I X Y n
  | draw {n : ℕ} (i : I) (next : X i → Script I X Y n) : Script I X Y (n+1)

namespace Script
variable {I Y R : Type} {X : I → Type} [∀ i, Fintype (X i)] [Fintype Y]

def law (μ : ∀ i, Law (X i)) : {n : ℕ} → Script I X Y n → Law Y
  | _,.done _ y => Law.point y
  | _,.draw i k => (μ i).bind fun x => law μ (k x)

def run (f : ∀ i, R → X i) : {n : ℕ} → Script I X Y n → (Fin n → R) → Y
  | _,.done _ y,_ => y
  | _,.draw i k,z => run f (k (f i (z 0))) (Fin.tail z)

theorem stable {μ ν : ∀ i, Law (X i)} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i, Close ε (μ i) (ν i)) {n : ℕ} (P : Script I X Y n) :
    Close (n*ε) (law μ P) (law ν P) := by
  induction P with
  | done n y => exact Close.refl _ (by positivity)
  | @draw n i k ih =>
    rw [law,law,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact (h i).bind_both ih

theorem realized [Fintype R] (ρ : Law R) (f : ∀ i, R → X i)
    {n : ℕ} (P : Script I X Y n) :
    ((ρ.iid n).map (run f P)) = law (fun i => ρ.map (f i)) P := by
  induction P with
  | done n y =>
    apply Law.ext_mean
    intro g
    simp [Law.mean_map,law,run,Law.mean_point]
  | @draw n i k ih =>
    apply Law.ext_mean
    intro g
    rw [Law.mean_map,Law.mean_iid_succ,law,Law.mean_bind,Law.mean_map]
    apply congrArg ρ.mean
    funext r
    rw [← ih,Law.mean_map]
    simp [run,Fin.tail_def]

end Script
end Juntas.Sampling
