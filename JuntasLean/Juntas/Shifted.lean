import Juntas.PerturbTests
import Juntas.RowTest

/-! Row hybrid with explicit internal sampler laws. The public
challenge itself is never resampled. -/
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


variable (p : Law X) (U : X → R ≃ₗ[F2] R) (observe : X → V → R → Y)
    (P : (V × T) ≃ₗ[F2] E) (C : E →ₗ[F2] V)
    (g : (E →ₗ[F2] R) → (Fin M → Y) → ℝ)

def shifted (κ : Law R) (ρ : Law (Fin M)) (A : T →ₗ[F2] R) (z : R) :=
  p.mean fun a => (Law.uniform (V →ₗ[F2] R)).mean fun L =>
    (Law.uniform V).mean fun ξ => κ.mean fun v =>
      let B := recode P (U a) (L,A)
      let t := spliceAt ρ (realRows p U observe ν C B) (idealRows p observe) (g B)
        (observe a ξ (U a (L ξ+(z+v))))
      if S.k v < 0 then 1-t else t

omit [Fintype T] in
theorem shifted_valid (hg : ∀ B, Test (g B)) (κ : Law R) (ρ : Law (Fin M))
    (A : T →ₗ[F2] R) : Test (shifted S p U observe P C g κ ρ A) := by
  intro z
  apply Law.test_mean
  intro a
  apply Law.test_mean
  intro L
  apply Law.test_mean
  intro ξ
  apply Law.test_mean
  intro v
  dsimp only
  have h := spliceAt_test ρ
    (realRows p U observe ν C (recode P (U a) (L,A))) (idealRows p observe)
    (hg (recode P (U a) (L,A))) (observe a ξ (U a (L ξ+(z+v))))
  split
  · exact ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
  exact h

omit [Fintype T] in
theorem shifted_exact [Nonempty (Fin M)] :
    shifted S p U observe P C g S.sample (Law.uniform _) = branchSplice S p U observe P C g := by
  funext A z
  simp only [shifted,branchSplice,splice,Signed.adjust,spliceAt,oneRow,Law.mean_uniform]

variable {p} {δ ε ι : ℝ} {p' : Law X} {κ : Law R} {ρ : Law (Fin M)}

omit [Fintype T] in
theorem shifted_near [Nonempty (Fin M)]
    (hp : Close δ p p') (hk : Close ε S.sample κ) (hi : Close ι (Law.uniform _) ρ)
    (hg : ∀ B, Test (g B)) (A : T →ₗ[F2] R) (z : R) :
    |branchSplice S p U observe P C g A z - shifted S p' U observe P C g κ ρ A z| ≤
      δ + (ε + (ι + M*δ)) := by
  rw [← shifted_exact]
  apply hp.means
  · intro a
    apply Law.test_mean
    intro L
    apply Law.test_mean
    intro ξ
    apply Law.test_mean
    intro v
    dsimp only
    have h := spliceAt_test (Law.uniform _)
      (realRows p U observe ν C (recode P (U a) (L,A))) (idealRows p observe)
      (hg (recode P (U a) (L,A))) (observe a ξ (U a (L ξ+(z+v))))
    split
    · exact ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
    exact h
  intro a
  apply Law.mean_abs_diff
  intro L
  apply Law.mean_abs_diff
  intro ξ
  apply hk.means
  · intro v
    dsimp only
    have h := spliceAt_test (Law.uniform _)
      (realRows p U observe ν C (recode P (U a) (L,A))) (idealRows p observe)
      (hg (recode P (U a) (L,A))) (observe a ξ (U a (L ξ+(z+v))))
    split
    · exact ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
    exact h
  intro v
  dsimp only
  apply test_toggle
  apply splice_two _ hi _ _ (hg _)
  · exact hp.bind _
  exact hp.bind _

end Juntas.Decoding
