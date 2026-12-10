import LeanPapers.LowRankCuts.CutEnvelopeBudget

/-! The total-width tail for the actual cut factors of the marked witness. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical

noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J]

def regularCutTilt (r : ℕ) : ℝ := Real.log 2 / ((4*r:ℕ):ℝ)

theorem regularCutTilt_nonneg (r : ℕ) : 0 ≤ regularCutTilt r :=
  div_nonneg (Real.log_nonneg (by norm_num)) (Nat.cast_nonneg _)

/-- Fourth-moment bound (27) for the regular-cluster product itself. The
read bound and the envelope size bounds are the structural assumptions.
There is no additional hypothesis on the local tilted moments. -/
theorem regularCut_width_tail_fourthMoment {n r N : ℕ} (hr : 0 < r)
    {K : J → Type*} [∀ i, Fintype (K i)] (L : Finset (Fin n))
    (a : J → Cube (Fin n) → ℂ) (B : ∀ i, K i → Finset (Fin n)) (c : ∀ i, K i → ℝ)
    {C massBudget K₀ : ℝ} (hC : 0 ≤ C) (hc : ∀ i k, 0 ≤ c i k) (hcap : ∀ i k, c i k ≤ C)
    (ha : ∀ i s, ‖a i s‖ ≤ ∑ k, c i k*envelopeCoeff (B i k) s)
    (S : J → Finset (Fin n)) (hsub : ∀ i k, B i k ⊆ S i)
    (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ S i)).card ≤ r)
    (w : J → ℕ) (hw : ∀ i k, w i ≤ (B i k).card)
    (hN : ∀ i, Fintype.card (TiltEnvelopeIndex (K i)) ≤ N)
    (hmass : (∑ i, dyadicMass (w i)) ≤ massBudget) (hK : (∑ i, crossingCharge L (a i)) ≤ K₀)
    (T : ℝ) :
    average (fun x => ‖widthCutTail (fun i => regularCutSeparated L (a i))
      (fun i => regularCutCorrection L (a i)) (fun i => (w i:ℝ)) T x‖^4) ≤
      Real.exp (-4*regularCutTilt r*T + localCutMomentConstant (4*r) N C * (massBudget+K₀)/(r:ℝ)) := by
  let b := regularCutTilt r
  let q := fun i => regularCutSeparated L (a i)
  let d := fun i => regularCutCorrection L (a i)
  let Q := fun i => separatedEnvelope L (B i) (c i)
  let D := fun i => correctionEnvelope L (a i) (B i) (c i)
  let M := localCutMomentConstant (4*r) N C
  let μ (i : J) := M * (dyadicMass (w i) + crossingCharge L (a i))
  have hmaj (i : J) := regularCut_majorized L (B i) (c i) (hc i) (a i) (ha i)
  have hpos (i : J) (U : Finset (Fin n)) (x : Cube (Fin n)) : 0 ≤ cutSideEnvelope U (B i) (c i) x :=
    positiveEnvelope_nonneg _ _ (fun k => mul_nonneg (hc i k) (dyadicMass_pos _).le) x
  have hQ (i : J) (x : Cube (Fin n)) : 0 ≤ Q i x := by
    unfold Q separatedEnvelope
    exact mul_nonneg (by linarith [hpos i L x]) (by linarith [hpos i Lᶜ x])
  have hD (i : J) (x : Cube (Fin n)) : 0 ≤ D i x := by
    unfold D correctionEnvelope cutCrossEnvelope
    apply add_nonneg _ (mul_nonneg (hpos i L x) (hpos i Lᶜ x))
    apply positiveEnvelope_nonneg
    intro k
    unfold cutCrossWeight
    split
    · exact hc i k
    · exact le_rfl
  have hside (i : J) (U : Finset (Fin n)) : CubeDependsOn (S i) (cutSideEnvelope U (B i) (c i)) :=
    fun _ _ hxy => positiveEnvelope_depends _ _ (S i) (fun k _ hk => hsub i k (Finset.mem_inter.mp hk).1) hxy
  have hcross (i : J) : CubeDependsOn (S i) (cutCrossEnvelope L (a i) (B i) (c i)) :=
    fun _ _ hxy => positiveEnvelope_depends _ _ (S i) (hsub i) hxy
  have hQdep (i : J) : CubeDependsOn (S i) (Q i) := by
    intro x y hxy
    simp only [Q, separatedEnvelope, hside i L x y hxy, hside i Lᶜ x y hxy]
  have hDdep (i : J) : CubeDependsOn (S i) (D i) := by
    intro x y hxy
    simp only [D, correctionEnvelope, hside i L x y hxy, hside i Lᶜ x y hxy, hcross i x y hxy]
  have hlocal (i : J) : average (fun x => (Q i x+Real.exp (b*w i)*D i x)^(4*r)) ≤ 1+μ i := by
    have hb : 1 ≤ Real.exp (b*w i) := Real.one_le_exp_iff.mpr
      (mul_nonneg (regularCutTilt_nonneg r) (Nat.cast_nonneg _))
    have hpow : Real.exp (b*w i)^(4*r) ≤ (2:ℝ)^w i := (widthMomentTilt_pow (w i) (4*r) (by omega)).le
    refine (regularCut_localMoment_le L (a i) (B i) (c i) hC (hc i) (hcap i)
      (by omega) (hw i) hb hpow).trans ?_
    apply add_le_add_right
    exact mul_le_mul_of_nonneg_right (localCutMomentConstant_mono _ (hN i) hC)
      (add_nonneg (dyadicMass_pos _).le (crossingCharge_nonneg _ _))
  have hh := widthCutTail_fourthMoment_le hr q d Q D (fun i => (hmaj i).1) (fun i => (hmaj i).2)
    hQ hD S hQdep hDdep hread (fun i => (w i:ℝ)) μ T (regularCutTilt_nonneg r) hlocal
  refine hh.trans ?_
  apply Real.exp_le_exp.mpr
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp only [μ, ← Finset.mul_sum, Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add hmass hK) (localCutMomentConstant_nonneg _ _ hC)

end
end LeanPapers.LowRankCuts
