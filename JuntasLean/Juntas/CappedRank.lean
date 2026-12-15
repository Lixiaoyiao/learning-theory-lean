import Juntas.Shifted
import Juntas.Pivot

/-! A test of the actual challenge with an explicit loss for the
three perturbed samplers. The rank check occurs outside the hybrid. -/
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

variable (g : (E →ₗ[F2] V) → (E →ₗ[F2] R) → (Fin M → Y) → ℝ)
    (hd : finrank F2 E = finrank F2 V + finrank F2 T)

def cappedRank (κ : Law R) (ρ : Law (Fin M)) :=
  byRank hd (fun P C => shifted S p U observe P C (g C) κ ρ)

theorem rank_valid (hg : ∀ C B, Test (g C B)) (κ : Law R) (ρ : Law (Fin M))
    (A : T →ₗ[F2] R) : Test (cappedRank S p U observe g hd κ ρ A) := by
  intro z
  apply Law.test_mean
  intro C
  dsimp only
  split
  · exact shifted_valid _ _ _ _ _ _ _ (hg C) _ _ _ _
  exact ⟨le_rfl,zero_le_one⟩

variable {p} {p' : Law X} {κ : Law R} {ρ : Law (Fin M)} {δ ε ι : ℝ}

theorem ranked_near [Nonempty (Fin M)] (hp : Close δ p p')
    (hk : Close ε S.sample κ) (hi : Close ι (Law.uniform _) ρ)
    (hg : ∀ C B, Test (g C B)) (A : T →ₗ[F2] R) (z : R) :
    |rankTest S p U observe g hd A z - cappedRank S p' U observe g hd κ ρ A z| ≤
      δ + (ε + (ι + M*δ)) := by
  apply Law.mean_abs_diff
  intro C
  dsimp only
  split
  · exact shifted_near _ _ _ _ _ _ hp hk hi (hg C) A z
  have h₀ : 0 ≤ δ := (abs_nonneg _).trans (hp _ (fun _ => ⟨le_rfl,zero_le_one⟩))
  have h₁ : 0 ≤ ε := (abs_nonneg _).trans (hk _ (fun _ => ⟨le_rfl,zero_le_one⟩))
  have h₂ : 0 ≤ ι := (abs_nonneg _).trans (hi _ (fun _ => ⟨le_rfl,zero_le_one⟩))
  rw [sub_zero,abs_zero]
  positivity

theorem lpn_perturb (μ : Law R) {f f' : (T →ₗ[F2] R) → R → ℝ}
    (hf : ∀ A z, |f A z - f' A z| ≤ ε) :
    |lpnGap μ f - lpnGap μ f'| ≤ 2*ε := by
  unfold lpnGap
  simp_rw [← Law.mean_uniform]
  apply Law.mean_abs_diff
  intro A
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans ?_
  rw [two_mul]
  exact add_le_add (Law.mean_abs_diff _ (hf A)) (Law.mean_abs_diff _ (hf A))

def hybridPenalty (M : ℕ) (δ ε ι : ℝ) := 2*(δ+(ε+(ι+M*δ)))

theorem capped_gap [Nonempty (Fin M)] (hp : Close δ p p')
    (hk : Close ε S.sample κ) (hi : Close ι (Law.uniform _) ρ)
    (hg : ∀ C B, Test (g C B)) (hM : 0 < M) :
    |selectedGap p U observe ν g - lpnGap μ (cappedRank S p' U observe g hd κ ρ) *
      (M * absMass S.k)| ≤ 1/(2:ℝ)^finrank F2 T +
        hybridPenalty M δ ε ι * (M * absMass S.k) := by
  refine le_trans (abs_sub_le _ (lpnGap μ (rankTest S p U observe g hd) *
    (M * absMass S.k)) _) (add_le_add (rank_gap S p U observe hd g hg hM) ?_)
  rw [← sub_mul,abs_mul,abs_of_pos (mul_pos (Nat.cast_pos.mpr hM) S.mass_pos)]
  exact mul_le_mul_of_nonneg_right
    (lpn_perturb μ (ranked_near S U observe g hd hp hk hi hg))
    (mul_nonneg (Nat.cast_nonneg _) S.mass_pos.le)

end Juntas.Decoding
