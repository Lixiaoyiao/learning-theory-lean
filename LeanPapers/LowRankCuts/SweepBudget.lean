import LeanPapers.LowRankCuts.CutLoss

/-! Quantitative loss and terminal reconstruction of a successful sweep. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix

noncomputable section

theorem l2Norm_add_le {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    l2Norm (fun x => f x + g x) ≤ l2Norm f + l2Norm g := by
  have h₀ (v : Ω → ℝ) : 0 ≤ l2Norm v := Real.sqrt_nonneg _
  apply (sq_le_sq₀ (h₀ _) (add_nonneg (h₀ _) (h₀ _))).mp
  rw [l2Norm_sq, add_pow_two, l2Norm_sq, l2Norm_sq]
  have he : (fun z => (f z + g z) ^ 2) =
      fun z => f z ^ 2 + 2 * (f z * g z) + g z ^ 2 := by
    funext z
    ring
  have h := (le_abs_self (correlation f g)).trans (abs_correlation_le f g)
  unfold l2Sq correlation at *
  rw [he, average_add, average_add, average_const_mul]
  linarith

theorem l2Norm_sub_comm {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    l2Norm (fun x => f x - g x) = l2Norm (fun x => g x - f x) := by
  unfold l2Norm l2Sq
  congr 2
  funext z
  ring

theorem l2Norm_of_proximate {Ω : Type*} [Fintype Ω] {f a : Ω → ℝ} {B ζ : ℝ}
    (hf : l2Norm f ≤ B) (hd : l2Norm (fun z => f z - a z) ≤ ζ) : l2Norm a ≤ B + ζ := by
  have he : (fun z => f z + (a z - f z)) = a := by
    funext z
    ring
  have h := l2Norm_add_le f (fun z => a z - f z)
  rw [he, l2Norm_sub_comm a f] at h
  exact h.trans (add_le_add hf hd)

theorem sweep_numerical_loss {n K R r : ℕ} {γ B' approximationNorm : ℝ}
    (hn : 0 < n) (hK : 0 < K) (hγ : 0 < γ) (hr : r ≤ R)
    (hnorm : 0 ≤ approximationNorm) (hB' : approximationNorm ≤ B')
    (hsize : 256 * (n : ℝ) ^ 2 * (R : ℝ) * B' ^ 2 ≤ (K : ℝ) * γ ^ 2) :
    Real.sqrt (1 / ((K : ℝ) + 1) + 2 * (1 / (100 * (K : ℝ))) + 1 / (100 * (K : ℝ))) *
      Real.sqrt (r : ℝ) * approximationNorm ≤ γ / (8 * (n : ℝ)) := by
  let D : ℝ := 1 / ((K : ℝ) + 1) + 2 * (1 / (100 * (K : ℝ))) + 1 / (100 * (K : ℝ))
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hr' : (r : ℝ) ≤ R := by exact_mod_cast hr
  have hD' : D ≤ 4 / (K : ℝ) := by
    have h1 : (1 : ℝ) / ((K : ℝ) + 1) ≤ 1 / (K : ℝ) :=
      one_div_le_one_div_of_le hK' (by linarith)
    have h2 : (1 : ℝ) / (100 * (K : ℝ)) = 1 / (K : ℝ) / 100 := by
      rw [div_div]
      ring
    have h3 : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
    dsimp [D]
    rw [h2, show (4 : ℝ) / (K : ℝ) = 4 * (1 / (K : ℝ)) by ring]
    linarith
  have hpos : 0 ≤ Real.sqrt D * Real.sqrt (r : ℝ) * approximationNorm := by positivity
  have hpos' : 0 ≤ γ / (8 * (n : ℝ)) := by positivity
  change Real.sqrt D * Real.sqrt (r : ℝ) * approximationNorm ≤ _
  apply (sq_le_sq₀ hpos hpos').mp
  rw [mul_pow, mul_pow, Real.sq_sqrt hD, Real.sq_sqrt (Nat.cast_nonneg r)]
  have hBns : approximationNorm ^ 2 ≤ B' ^ 2 :=
    (sq_le_sq₀ hnorm (hnorm.trans hB')).mpr hB'
  calc
    _ ≤ (4 / (K : ℝ)) * (R : ℝ) * B' ^ 2 :=
      mul_le_mul (mul_le_mul hD' hr' (Nat.cast_nonneg _) (by positivity)) hBns
        (sq_nonneg _) (by positivity)
    _ = (256 * (n : ℝ) ^ 2 * (R : ℝ) * B' ^ 2) / ((K : ℝ) * (8 * (n : ℝ)) ^ 2) := by
      field_simp
      ring
    _ ≤ ((K : ℝ) * γ ^ 2) / ((K : ℝ) * (8 * (n : ℝ)) ^ 2) :=
      div_le_div_of_nonneg_right hsize (by positivity)
    _ = _ := by
      field_simp

theorem one_cut_quantitative {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I]
    [Nonempty X] [Nonempty Y] (g v : X × Y → ℝ) (hg : IsBounded g) (A : Matrix X Y ℝ)
    (φ : I → X → ℝ) (hφ : UniformON φ) (retain : Finset I) (Ĉ : Matrix I I ℝ)
    {n R : ℕ} {γ B' : ℝ} (hn : 0 < n) (hK : 0 < retain.card) (hγ : 0 < γ)
    (hsize : 256 * (n : ℝ) ^ 2 * (R : ℝ) * B' ^ 2 ≤ (retain.card : ℝ) * γ ^ 2)
    (hrank : cutRank A ≤ R) (hnorm : l2Norm v + γ / (16 * (n : ℝ)) ≤ B')
    (hclose : frobenius (covarianceMatrix g φ - Ĉ) ≤ 1 / (100 * (retain.card : ℝ)))
    (hoff : frobenius (Ĉ - Matrix.diagonal (fun i => Ĉ i i)) ≤ 1 / (100 * (retain.card : ℝ)))
    (htop : ∀ i ∉ retain, ∀ j ∈ retain, Ĉ i i ≤ Ĉ j j)
    (happrox : l2Norm (fun p => v p - A p.1 p.2) ≤ γ / (16 * (n : ℝ))) :
    |correlation (discardedComponent g φ retain) v| ≤ γ / (4 * (n : ℝ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hA : cutL2 A ≤ B' :=
    (l2Norm_of_proximate (le_refl _) happrox).trans hnorm
  have hspec := one_cut_loss g v hg A φ hφ retain Ĉ hclose hoff htop happrox
  have hAn : 0 ≤ cutL2 A := Real.sqrt_nonneg _
  have hnum := sweep_numerical_loss hn hK hγ hrank hAn hA hsize
  have hδ : γ / (16 * (n : ℝ)) = (γ / (8 * (n : ℝ))) / 2 := by
    rw [div_div]
    congr 1
    ring
  have hbound : γ / (4 * (n : ℝ)) = 2 * (γ / (8 * (n : ℝ))) := by
    field_simp
    ring
  rw [hδ] at hspec
  rw [hbound]
  linarith [show 0 ≤ γ / (8 * (n : ℝ)) by positivity]

end

end LeanPapers.LowRankCuts
