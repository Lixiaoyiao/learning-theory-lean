import Juntas.Splice
import Juntas.Rank

/-! The sample-replacement identity for a fixed selected matrix and
arbitrary public auxiliary data. Both endpoint laws use the same
coefficient matrices throughout the entire tape. -/
noncomputable section
open Finset Module
open scoped Classical
namespace Juntas.Decoding
variable {E V T R : Type} [AddCommGroup E] [Module F2 E] [Fintype E]
  [AddCommGroup V] [Module F2 V] [Fintype V]
  [AddCommGroup T] [Module F2 T] [Fintype T]
  [AddCommGroup R] [Module F2 R] [Fintype R]
  {μ ν : Law R} (S : Signed (· + ·) μ ν)
  {X Y : Type} [Fintype X] [Fintype Y] {M : ℕ}

theorem gap_mix (μ : Law R) (p : Law X) (D : X → (T →ₗ[F2] R) → R → ℝ) :
    lpnGap μ (fun A z => p.mean fun x => D x A z) =
      p.mean (fun x => lpnGap μ (D x)) := by
  unfold lpnGap
  simp_rw [← Law.mean_uniform]
  conv_rhs => rw [Law.mean_comm]
  apply congrArg (Law.uniform _).mean
  funext A
  rw [Law.mean_sub,Law.mean_comm (response μ A),Law.mean_comm (Law.uniform R)]

variable (p : Law X) (U : X → R ≃ₗ[F2] R) (observe : X → V → R → Y)

def realRows (p : Law X) (U : X → R ≃ₗ[F2] R) (observe : X → V → R → Y)
    (ν : Law R) (C : E →ₗ[F2] V) (B : E →ₗ[F2] R) :=
  p.bind fun a => (Law.uniform E).bind fun s =>
    ν.map fun e => observe a (C s) (B s + U a e)

def idealRows (p : Law X) (observe : X → V → R → Y) :=
  p.bind fun a => (Law.uniform V).bind fun x => (Law.uniform R).map (observe a x)

theorem average_gap (C : E →ₗ[F2] V) (B : E →ₗ[F2] R) (g : Y → ℝ) :
    p.mean (fun a => gapAt ν C B (U a) (fun x y => g (observe a x y))) =
      (realRows p U observe ν C B).mean g - (idealRows p observe).mean g := by
  simp only [gapAt,realRows,idealRows,Law.mean_bind,Law.mean_map,Law.mean_uniform,Law.mean_sub]

def endpointGap (ν : Law R) (C : E →ₗ[F2] V)
    (g : (E →ₗ[F2] R) → (Fin M → Y) → ℝ) :=
  avg fun B => ((realRows p U observe ν C B).iid M).mean (g B) -
    ((idealRows p observe).iid M).mean (g B)

def branchSplice (P : (V × T) ≃ₗ[F2] E) (C : E →ₗ[F2] V)
    (g : (E →ₗ[F2] R) → (Fin M → Y) → ℝ) (A : T →ₗ[F2] R) (z : R) :=
  p.mean fun a => splice S P (U a)
    (fun B x y => oneRow (realRows p U observe ν C B) (idealRows p observe)
      (g B) (observe a x y)) A z

omit [Fintype T] in
theorem branchSplice_test (P : (V × T) ≃ₗ[F2] E) (C : E →ₗ[F2] V)
    {g : (E →ₗ[F2] R) → (Fin M → Y) → ℝ} (hg : ∀ B, Test (g B)) (hM : 0 < M)
    (A : T →ₗ[F2] R) : Test (branchSplice S p U observe P C g A) := by
  intro z
  apply Law.test_mean
  intro a
  exact splice_test S P (U a) (fun B _ _ => oneRow_test _ _ (hg B) hM _) A z

theorem branchSplice_gap (P : (V × T) ≃ₗ[F2] E) (C : E →ₗ[F2] V)
    (hP : ∀ x t, C (P (x,t)) = x)
    (g : (E →ₗ[F2] R) → (Fin M → Y) → ℝ) (hM : 0 < M) :
    lpnGap μ (branchSplice S p U observe P C g) =
      endpointGap p U observe ν C g / (M * absMass S.k) := by
  let L (B) := oneRow (realRows p U observe ν C B) (idealRows p observe) (g B)
  let D := fun a => splice S P (U a) (fun B x y => L B (observe a x y))
  change lpnGap μ (fun A z => p.mean fun a => D a A z) = _
  rw [gap_mix μ p D]
  unfold D L
  simp_rw [splice_gap S P _ C hP]
  rw [Law.mean_smul,Law.mean_average]
  simp_rw [average_gap,hybrid_identity _ _ _ hM]
  rw [endpointGap,div_mul_eq_div_div]
  simp only [div_eq_mul_inv,avg_mul_right]
  ring

end Juntas.Decoding
