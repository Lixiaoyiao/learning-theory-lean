import Juntas.RowTest
import Juntas.Exceptional

/-! Lemma 24. In the bound below, multiplying the actual LPN gap
by M times the signed mass recovers the endpoint difference to within
the rank failure probability. In particular the price of discarding
rank failures is paid only once. -/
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

def selectedGap (ν : Law R)
    (g : (E →ₗ[F2] V) → (E →ₗ[F2] R) → (Fin M → Y) → ℝ) :=
  avg fun C => endpointGap p U observe ν C (g C)

include S in
theorem row_replacement (T : Type) [AddCommGroup T] [Module F2 T] [Fintype T]
    (hd : finrank F2 E = finrank F2 V + finrank F2 T)
    {g : (E →ₗ[F2] V) → (E →ₗ[F2] R) → (Fin M → Y) → ℝ}
    (hg : ∀ C B, Test (g C B)) (hM : 0 < M) :
    ∃ D : (T →ₗ[F2] R) → R → ℝ, (∀ A, Test (D A)) ∧
      |selectedGap p U observe ν g - lpnGap μ D * (M * absMass S.k)|
        ≤ 1/(2:ℝ)^finrank F2 T := by
  let P (C : E →ₗ[F2] V) := Function.Surjective C
  let H (C : E →ₗ[F2] V) := endpointGap p U observe ν C (g C)
  have h (C : E →ₗ[F2] V) :
      ∃ f : (T →ₗ[F2] R) → R → ℝ, (∀ A, Test (f A)) ∧
        lpnGap μ f * (M*absMass S.k) = (@ite ℝ (P C) (Classical.propDecidable _) (H C) 0) := by
    by_cases hc : P C
    · obtain ⟨L,hL⟩ := systematic_form C hc hd
      refine ⟨branchSplice S p U observe L C (g C),
        branchSplice_test S p U observe L C (hg C) hM,?_⟩
      rw [branchSplice_gap S p U observe L C hL _ hM,if_pos hc,div_mul_cancel₀]
      exact mul_ne_zero (by positivity) S.mass_pos.ne'
    refine ⟨fun _ _ => 0,fun _ _ => ⟨le_rfl,zero_le_one⟩,?_⟩
    simp [lpnGap,avg_const,hc]
  choose D hd₁ hd₂ using h
  let ρ := Law.uniform (E →ₗ[F2] V)
  refine ⟨fun A z => ρ.mean (fun C => D C A z),
    fun A z => Law.test_mean _ fun C => hd₁ C A z,?_⟩
  rw [gap_mix _ ρ D,← Law.mean_mul]
  simp_rw [hd₂]
  have hb (C : E →ₗ[F2] V) : |H C| ≤ 1 :=
    mean_bound_abs fun B => law_difference_le _ _ (hg C B)
  have hh := (ρ.drop_bad P H hb).trans (binary_rank hd)
  rw [Law.mean_uniform] at hh
  exact hh

theorem transfer_absolute {δ γ a L : ℝ} (ha : |δ-γ*L| ≤ a) (hl : 0 < L) :
    (|δ|-a)/L ≤ |γ| := by
  rw [div_le_iff₀ hl]
  have hh := abs_add_le (δ-γ*L) (γ*L)
  rw [sub_add_cancel,abs_mul,abs_of_pos hl] at hh
  linarith

end Juntas.Decoding
