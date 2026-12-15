import Juntas.Rank
import Juntas.SignedMore
import Juntas.Hybrids

/-! One sample of the binary matrix hybrid. A challenge has a public
uniform linear map and a noisy response at a hidden uniform argument.
The test never receives that argument. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding
variable {E V T R : Type} [AddCommGroup E] [Module F2 E] [Fintype E]
  [AddCommGroup V] [Module F2 V] [Fintype V]
  [AddCommGroup T] [Module F2 T] [Fintype T]
  [AddCommGroup R] [Module F2 R] [Fintype R]
  {μ ν : Law R} (S : Signed (· + ·) μ ν)

def response (μ : Law R) (A : T →ₗ[F2] R) : Law R :=
  (Law.uniform T).bind fun t => μ.addNoise (A t)

def lpnGap (μ : Law R) (D : (T →ₗ[F2] R) → R → ℝ) :=
  avg fun A => (response μ A).mean (D A) - avg (D A)

def gapAt (ν : Law R) (C : E →ₗ[F2] V) (B : E →ₗ[F2] R) (U : R ≃ₗ[F2] R)
    (g : V → R → ℝ) :=
  avg (fun s => ν.mean fun x => g (C s) (B s + U x)) - avg (fun ξ => avg (g ξ))

def splice (P : (V × T) ≃ₗ[F2] E) (U : R ≃ₗ[F2] R)
    (g : (E →ₗ[F2] R) → V → R → ℝ) (A : T →ₗ[F2] R) (z : R) :=
  avg fun L : V →ₗ[F2] R => avg fun ξ =>
    S.adjust (fun r => g (recode P U (L,A)) ξ (U (L ξ+r))) z

omit [Fintype E] [Fintype T] in
theorem splice_test (P : (V × T) ≃ₗ[F2] E) (U : R ≃ₗ[F2] R)
    {g : (E →ₗ[F2] R) → V → R → ℝ} (h : ∀ B ξ, Test (g B ξ))
    (A : T →ₗ[F2] R) : Test (splice S P U g A) := by
  intro z
  unfold splice
  simp_rw [← Law.mean_uniform]
  exact Law.test_mean _ fun _ => Law.test_mean _ fun _ =>
    S.adjust_test (fun _ => h _ _ _) z

theorem fixed_splice (P : (V × T) ≃ₗ[F2] E) (U : R ≃ₗ[F2] R)
    (C : E →ₗ[F2] V) (hP : ∀ ξ t, C (P (ξ,t)) = ξ)
    (L : V →ₗ[F2] R) (A : T →ₗ[F2] R) (g : V → R → ℝ) :
    (avg fun ξ => (response μ A).mean (S.adjust (fun r => g ξ (U (L ξ+r)))) -
      avg (S.adjust (fun r => g ξ (U (L ξ+r))))) =
    (absMass S.k)⁻¹ * gapAt ν C (recode P U (L,A)) U g := by
  let B := recode P U (L,A)
  have he (ξ : V) :
      (response μ A).mean (S.adjust (fun r => g ξ (U (L ξ+r)))) -
        avg (S.adjust (fun r => g ξ (U (L ξ+r)))) =
      (absMass S.k)⁻¹ * (avg (fun t => ν.mean fun x => g (C (P (ξ,t))) (B (P (ξ,t))+U x))
        - avg (g ξ)) := by
    have hh := S.translated_random (Law.uniform T) A (fun r => g ξ (U (L ξ+r)))
    rw [response,← Law.mean_uniform,hh,Law.mean_bind,Law.mean_uniform]
    have hn : (Law.uniform R).mean (fun x => g ξ (U (L ξ+x))) = avg (g ξ) := by
      rw [Law.mean_uniform]
      exact avg_equiv ((Equiv.addLeft (L ξ)).trans U.toEquiv) _ _ fun _ => rfl
    rw [hn,div_eq_inv_mul]
    simp only [B,hP,recode_apply,Law.addNoise,Law.mean_map,← add_assoc,map_add]
  simp_rw [he]
  rw [avg_mul,avg_sub,gapAt]
  congr 2
  refine Eq.trans (avg_prod (fun z : V × T =>
    ν.mean fun x => g (C (P z)) (B (P z) + U x))).symm ?_
  exact avg_equiv P.toEquiv _ _ (fun _ => rfl)

theorem splice_gap (P : (V × T) ≃ₗ[F2] E) (U : R ≃ₗ[F2] R)
    (C : E →ₗ[F2] V) (hP : ∀ ξ t, C (P (ξ,t)) = ξ)
    (g : (E →ₗ[F2] R) → V → R → ℝ) :
    lpnGap μ (splice S P U g) =
      (absMass S.k)⁻¹ * avg (fun B => gapAt ν C B U (g B)) := by
  unfold lpnGap splice
  have he (A : T →ₗ[F2] R) :
      (response μ A).mean (fun z => avg fun L : V →ₗ[F2] R => avg fun ξ =>
        S.adjust (fun r => g (recode P U (L,A)) ξ (U (L ξ+r))) z) -
      avg (fun z => avg fun L : V →ₗ[F2] R => avg fun ξ =>
        S.adjust (fun r => g (recode P U (L,A)) ξ (U (L ξ+r))) z) =
      avg (fun L : V →ₗ[F2] R =>
        (absMass S.k)⁻¹ * gapAt ν C (recode P U (L,A)) U (g (recode P U (L,A)))) := by
    rw [Law.mean_average,avg_comm,← avg_sub]
    apply congrArg avg
    funext L
    rw [Law.mean_average,avg_comm,← avg_sub]
    exact fixed_splice S P U C hP L A _
  simp_rw [he]
  rw [avg_comm]
  have ht : avg (fun z => (absMass S.k)⁻¹ *
      gapAt ν C (recode P U z) U (g (recode P U z))) =
      (absMass S.k)⁻¹ * avg (fun B => gapAt ν C B U (g B)) := by
    rw [avg_mul]
    apply congrArg ((absMass S.k)⁻¹ * ·)
    exact avg_equiv (recode P U) _ _ (fun _ => rfl)
  rwa [avg_prod] at ht

end Juntas.Decoding
