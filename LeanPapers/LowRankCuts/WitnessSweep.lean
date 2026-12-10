import LeanPapers.LowRankCuts.GridExtraction
import LeanPapers.LowRankCuts.RationalWeak

/-! Normalizing a real witness for the executable rational weak learner. -/

namespace LeanPapers.LowRankCuts

noncomputable section

theorem hasLowRankCuts_scale {n R : ℕ} {order : Equiv.Perm (Fin n)}
    {v : Cube (Fin n) → ℝ} {ζ : ℝ} (hcuts : HasLowRankCuts order v R ζ)
    {a : ℝ} (ha : 0 ≤ a) : HasLowRankCuts order (fun x => a * v x) R (a * ζ) := by
  intro j hj hjn
  obtain ⟨M, hrank, herr⟩ := hcuts j hj hjn
  let N : Matrix (Cube (Fin j)) (Cube (Fin (n - j))) ℝ := fun x y => a * M x y
  refine ⟨N, ?_, ?_⟩
  · have h := rank_pointwise_separated_mul_le M (fun _ => a) (fun _ => 1)
    have hN : (fun x y => a * 1 * M x y : Matrix (Cube (Fin j)) (Cube (Fin (n - j))) ℝ) = N := by
      ext x y
      simp [N]
    rw [hN] at h
    exact h.trans hrank
  · let f (z : Cube (Fin j) × Cube (Fin (n - j))) :=
      (unfoldCut (prefixLayout hjn.le order) v - M) z.1 z.2
    have heq : (fun z : Cube (Fin j) × Cube (Fin (n - j)) =>
        (unfoldCut (prefixLayout hjn.le order) (fun x => a * v x) - N) z.1 z.2) =
        (fun z => a * f z) := by
      funext z
      simp [unfoldCut, N, f, mul_sub]
    unfold cutL2
    rw [heq, real_l2Norm_scale a ha]
    exact mul_le_mul_of_nonneg_left herr ha

/-- A real low-rank witness with norm budget `B` and correlation at least
`γ` yields correlation at least `(γ/B)^2/64` with probability at least 3/4.
The trained prediction and the tape schedule use rational arithmetic. -/
theorem rationalSpectralWeak_of_realWitness {n R : ℕ} (γ B : ℚ)
    (hγ : 0 < (γ : ℝ)) (hγB : (γ : ℝ) ≤ (B : ℝ))
    (order : Equiv.Perm (Fin (n + 1))) (g : Cube (Fin (n + 1)) → ℚ)
    (v : Cube (Fin (n + 1)) → ℝ) (hg : IsBounded (realCast g))
    (hv : l2Norm v ≤ (B : ℝ)) (hedge : (γ : ℝ) ≤ correlation (realCast g) v)
    (hcuts : HasLowRankCuts order v R ((γ : ℝ) / (16 * ((n + 1 : ℕ) : ℝ)))) :
    eventMass (fun seed => correlation (realCast g)
      (realCast (rationalSpectralWeak n R (8 * (γ / B)) order g seed)) <
        ((γ : ℝ) / (B : ℝ)) ^ 2 / 64) ≤ 1 / 4 := by
  let ε : ℚ := 8 * (γ / B)
  let a : ℝ := (B : ℝ)⁻¹
  have hB : 0 < (B : ℝ) := hγ.trans_le hγB
  have ha : 0 ≤ a := (inv_pos.mpr hB).le
  have hε : (ε : ℝ) = 8 * ((γ : ℝ) / (B : ℝ)) := by simp [ε]
  have hε₀ : 0 < (ε : ℝ) := by rw [hε]; positivity
  have hε₁ : (ε : ℝ) ≤ 8 := by
    have h := (div_le_one₀ hB).mpr hγB
    linarith only [hε, h]
  have hratio : (ε : ℝ) / 8 = (γ : ℝ) / (B : ℝ) := by rw [hε]; ring
  change eventMass (fun seed => correlation (realCast g)
    (realCast (rationalSpectralWeak n R ε order g seed)) <
      ((γ : ℝ) / (B : ℝ)) ^ 2 / 64) ≤ 1 / 4
  rw [← hratio]
  apply rationalSpectralWeak_unitNorm_failure hε₀ hε₁ order g (fun x => a * v x) hg
  · rw [real_l2Norm_scale a ha]
    calc
      a * l2Norm v ≤ a * (B : ℝ) := mul_le_mul_of_nonneg_left hv ha
      _ = 1 := inv_mul_cancel₀ hB.ne'
  · have h := hasLowRankCuts_scale hcuts ha
    have htol : a * ((γ : ℝ) / (16 * ((n + 1 : ℕ) : ℝ))) =
        (ε : ℝ) / (128 * ((n + 1 : ℕ) : ℝ)) := by
      rw [hε]
      simp only [a, div_eq_mul_inv]
      field_simp
      ring
    rwa [← htol]
  · have hcorr : correlation (realCast g) (fun x => a * v x) =
        a * correlation (realCast g) v := by
      unfold correlation
      rw [← average_const_mul]
      congr 1
      funext x
      ring
    rw [hcorr, hratio, div_eq_mul_inv, mul_comm (γ : ℝ) a]
    exact mul_le_mul_of_nonneg_left hedge ha

/-- Balance the exponential cut error against the tolerance of the actual
rational sweep. The input rank function can depend on the cutoff parameter. -/
theorem rationalSpectralWeak_of_exponentialCutError {n : ℕ} (γ B : ℚ)
    (hγ : 0 < (γ : ℝ)) (hγB : (γ : ℝ) ≤ (B : ℝ))
    (order : Equiv.Perm (Fin (n + 1))) (g : Cube (Fin (n + 1)) → ℚ)
    (v : Cube (Fin (n + 1)) → ℝ) (hg : IsBounded (realCast g))
    (hv : l2Norm v ≤ (B : ℝ)) (hedge : (γ : ℝ) ≤ correlation (realCast g) v)
    (rank : ℝ → ℕ) (C u k : ℝ) (hC : 0 < C) (hk : 0 < k)
    (hcuts : ∀ T : ℝ, HasLowRankCuts order v (rank T) (C * Real.exp (-k * T + u))) :
    let T := (u + Real.log (C / ((γ : ℝ) / (16 * ((n + 1 : ℕ) : ℝ))))) / k
    eventMass (fun seed => correlation (realCast g)
      (realCast (rationalSpectralWeak n (rank T) (8 * (γ / B)) order g seed)) <
        ((γ : ℝ) / (B : ℝ)) ^ 2 / 64) ≤ 1 / 4 := by
  let ζ := (γ : ℝ) / (16 * ((n + 1 : ℕ) : ℝ))
  let T := (u + Real.log (C / ζ)) / k
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  have he : -k * T + u = -Real.log (C / ζ) := by
    dsimp [T]
    field_simp
    ring
  have ht : C * Real.exp (-k * T + u) = ζ := by
    rw [he, Real.exp_neg, Real.exp_log (div_pos hC hζ)]
    field_simp
  apply rationalSpectralWeak_of_realWitness γ B hγ hγB order g v hg hv hedge
  have h := hcuts T
  rwa [ht] at h

end
end LeanPapers.LowRankCuts
