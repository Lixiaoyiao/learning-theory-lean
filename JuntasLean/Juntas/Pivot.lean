import Juntas.Replacement

/-! A single named test in Lemma 24. The only linear-algebra
choice is a systematic form for full-rank selected columns. -/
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

def splitAt (hd : finrank F2 E = finrank F2 V + finrank F2 T)
    (C : E →ₗ[F2] V) (hc : Function.Surjective C) :=
  (systematic_form C hc hd).choose

variable (hd : finrank F2 E = finrank F2 V + finrank F2 T)

omit [Fintype V] in
theorem projects (C : E →ₗ[F2] V) (hc : Function.Surjective C) (x : V) (t : T) :
    C (splitAt hd C hc (x,t)) = x := (systematic_form C hc hd).choose_spec x t

def byRank (hd : finrank F2 E = finrank F2 V + finrank F2 T)
    (f : ((V × T) ≃ₗ[F2] E) → (E →ₗ[F2] V) → (T →ₗ[F2] R) → R → ℝ)
    (A : T →ₗ[F2] R) (z : R) :=
  (Law.uniform (E →ₗ[F2] V)).mean fun C =>
    if hc : Function.Surjective C then f (splitAt hd C hc) C A z else 0

variable (g : (E →ₗ[F2] V) → (E →ₗ[F2] R) → (Fin M → Y) → ℝ)

def rankTest (hd : finrank F2 E = finrank F2 V + finrank F2 T) :=
  byRank hd (fun P C => branchSplice S p U observe P C (g C))

theorem rank_gap (hg : ∀ C B, Test (g C B)) (hM : 0 < M) :
    |selectedGap p U observe ν g - lpnGap μ (rankTest S p U observe g hd) *
      (M * absMass S.k)| ≤ 1/(2:ℝ)^finrank F2 T := by
  let ρ := Law.uniform (E →ₗ[F2] V)
  let H (C : E →ₗ[F2] V) := endpointGap p U observe ν C (g C)
  let D (C : E →ₗ[F2] V) : (T →ₗ[F2] R) → R → ℝ :=
    if hc : Function.Surjective C then branchSplice S p U observe (splitAt hd C hc) C (g C)
    else fun _ _ => 0
  have he (C) : lpnGap μ (D C) * (M * absMass S.k) =
      @ite ℝ (Function.Surjective C) (Classical.propDecidable _) (H C) 0 := by
    unfold D
    by_cases hc : Function.Surjective C
    · rw [dif_pos hc,if_pos hc,branchSplice_gap _ _ _ _ _ C (projects hd C hc) _ hM,
        div_mul_cancel₀ _ (mul_ne_zero (by positivity) S.mass_pos.ne')]
    rw [dif_neg hc,if_neg hc]
    simp [lpnGap,avg_const]
  have hh : rankTest S p U observe g hd = fun A z => ρ.mean fun C => D C A z := by
    funext A z
    unfold rankTest byRank
    apply congrArg ρ.mean
    funext C
    unfold D
    split <;> rfl
  rw [hh,gap_mix _ ρ D,← Law.mean_mul]
  simp_rw [he]
  have hb (C) : |H C| ≤ 1 :=
    mean_bound_abs fun B => law_difference_le _ _ (hg C B)
  have hu := (ρ.drop_bad (fun C => Function.Surjective C) H hb).trans (binary_rank hd)
  rw [Law.mean_uniform] at hu
  exact hu

end Juntas.Decoding
