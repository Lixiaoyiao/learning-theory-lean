import LeanPapers.LowRankCuts.RegularCutTail

/-! A real approximate low-rank matrix for the regular product at a cut. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical Matrix

noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def joinCutSides (L : Finset I) (x : Cube ↥L) (y : Cube ↥(Lᶜ)) : Cube I :=
  fun i => if hi : i ∈ L then x ⟨i, hi⟩ else y ⟨i, Finset.mem_compl.mpr hi⟩

def restrictCutSides (L : Finset I) (z : Cube I) : Cube ↥L × Cube ↥(Lᶜ) :=
  (fun i => z i.1, fun i => z i.1)

@[simp] theorem joinCutSides_restrict (L : Finset I) (z : Cube I) :
    joinCutSides L (restrictCutSides L z).1 (restrictCutSides L z).2 = z := by
  funext i
  by_cases h : i ∈ L <;> simp [joinCutSides, restrictCutSides, h]

def separatedLeftFactor (L : Finset I) (a : Cube I → ℂ) (x : Cube ↥L) : ℂ :=
  1+cutLeftPiece L a (joinCutSides L x (fun _ => false))

def separatedRightFactor (L : Finset I) (a : Cube I → ℂ) (y : Cube ↥(Lᶜ)) : ℂ :=
  1+cutRightPiece L a (joinCutSides L (fun _ => false) y)

def correctionCutMatrix (L : Finset I) (a : Cube I → ℂ) : Matrix (Cube ↥L) (Cube ↥(Lᶜ)) ℂ :=
  fun x y => regularCutCorrection L a (joinCutSides L x y)

theorem separatedCut_uses_side_factors (L : Finset I) (a : Cube I → ℂ) (z : Cube I) :
    regularCutSeparated L a z =
      separatedLeftFactor L a (restrictCutSides L z).1 * separatedRightFactor L a (restrictCutSides L z).2 := by
  have hL : cutLeftPiece L a z = cutLeftPiece L a (joinCutSides L (restrictCutSides L z).1 (fun _ => false)) :=
    cutLeft_depends L a (fun _ hi => by simp [joinCutSides, restrictCutSides, hi])
  have hR : cutRightPiece L a z = cutRightPiece L a (joinCutSides L (fun _ => false) (restrictCutSides L z).2) :=
    cutRight_depends L a (fun _ hi => by simp [joinCutSides, restrictCutSides, Finset.mem_compl.mp hi])
  unfold regularCutSeparated separatedLeftFactor separatedRightFactor
  rw [hL, hR]

private theorem masked_depends_of_coeff_support (S : Finset I) (P : Cube I → Prop)
    (a : Cube I → ℂ) (h : ∀ s, ¬modeWithin S s → a s = 0) {x y : Cube I}
    (hxy : ∀ v ∈ S, x v = y v) :
    complexWalshExpansion (selectModes P a) x = complexWalshExpansion (selectModes P a) y := by
  have he : selectModes P a = selectModes (modeWithin S) (selectModes P a) := by
    funext s
    by_cases hs : modeWithin S s
    · simp [selectModes, hs]
    · simp [selectModes, hs, h s hs]
  rw [he]
  exact maskedWalsh_depends (fun _ h => h) _ hxy

omit [Fintype I] [DecidableEq I] in
theorem envelopeCoefficients_supported {K : Type*} [Fintype K] (a : Cube I → ℂ)
    (B : K → Finset I) (c : K → ℝ) (S : Finset I) (hB : ∀ k, B k ⊆ S)
    (ha : ∀ s, ‖a s‖ ≤ ∑ k, c k * envelopeCoeff (B k) s)
    (s : Cube I) (hs : ¬modeWithin S s) : a s = 0 := by
  have hz (k) : envelopeCoeff (B k) s = 0 := by
    unfold envelopeCoeff
    rw [if_neg (fun h => hs (fun v hv => hB k (h v hv)))]
  have h := ha s
  simp only [hz, mul_zero, Finset.sum_const_zero] at h
  exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))

/-- A correction factor has rank at most the number of assignments on
the cluster support, even if the latter meets both sides. -/
theorem correctionCutMatrix_rank_le (L S : Finset I) (a : Cube I → ℂ)
    (h : ∀ s, ¬modeWithin S s → a s = 0) :
    (correctionCutMatrix L a).rank ≤ 2^S.card := by
  let U : Finset ↥L := Finset.univ.filter (fun v => v.1 ∈ S)
  have hu : U.card ≤ S.card := Finset.card_le_card_of_injOn Subtype.val
    (fun v hv => (Finset.mem_filter.mp hv).2) Subtype.val_injective.injOn
  have he (x x' : Cube ↥L) (hh : ∀ v ∈ U, x v = x' v) (y : Cube ↥(Lᶜ)) :
      correctionCutMatrix L a x y = correctionCutMatrix L a x' y := by
    have hxy (v : I) (hv : v ∈ S) : joinCutSides L x y v = joinCutSides L x' y v := by
      by_cases hL : v ∈ L
      · simp only [joinCutSides, dif_pos hL]
        exact hh ⟨v,hL⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
      · simp only [joinCutSides, dif_neg hL]
    unfold correctionCutMatrix regularCutCorrection cutCrossPiece cutLeftPiece cutRightPiece
    simp only [masked_depends_of_coeff_support S (crossingModes L) a h hxy,
      masked_depends_of_coeff_support S (leftModes L) a h hxy,
      masked_depends_of_coeff_support S (rightModes L) a h hxy]
  exact (complex_rank_le_left_support (correctionCutMatrix L a) U he).trans (Nat.pow_le_pow_right (by decide) hu)

theorem exp_log_two_width (w : ℕ) : Real.exp ((w:ℝ)*Real.log 2) = (2:ℝ)^w := by
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]

private theorem weighted_correction_rank_le {K : Type*} [Fintype K]
    (L S : Finset I) (a : Cube I → ℂ) (B : K → Finset I) (c : K → ℝ)
    (hsub : ∀ k, B k ⊆ S) (ha : ∀ s, ‖a s‖ ≤ ∑ k, c k*envelopeCoeff (B k) s)
    (b w : ℕ) (hw : S.card ≤ b*w) :
    Real.exp (-((b:ℝ)+1)*Real.log 2*w) * ((correctionCutMatrix L a).rank : ℝ) ≤ dyadicMass w := by
  have h := (correctionCutMatrix_rank_le L S a (envelopeCoefficients_supported a B c S hsub ha)).trans
    (Nat.pow_le_pow_right (by decide) hw)
  have hc : ((correctionCutMatrix L a).rank:ℝ) ≤ (2:ℝ)^(b*w) := by exact_mod_cast h
  calc
    _ ≤ Real.exp (-((b:ℝ)+1)*Real.log 2*w) * (2:ℝ)^(b*w) :=
      mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
    _ = dyadicMass w := by
      rw [← exp_log_two_width, ← Real.exp_add, dyadicMass, ← exp_log_two_width, ← Real.exp_neg]
      push_cast
      congr 1
      ring

/-- A concrete complex matrix for the width-truncated regular product at a
fixed cut. The local moments and the rank budget are both derived from
the original envelopes. Thus the only combinatorial input involving the
order is the number of clusters with a crossing mode. -/
theorem regularProduct_cut_approximation {n r N b : ℕ} (hr : 0 < r)
    {K : J → Type*} [∀ i, Fintype (K i)] (L : Finset (Fin n))
    (a : J → Cube (Fin n) → ℂ) (B : ∀ i, K i → Finset (Fin n)) (c : ∀ i, K i → ℝ)
    {C massBudget K₀ : ℝ} (hC : 0 ≤ C) (hc : ∀ i k, 0 ≤ c i k) (hcap : ∀ i k, c i k ≤ C)
    (ha : ∀ i s, ‖a i s‖ ≤ ∑ k, c i k * envelopeCoeff (B i k) s)
    (S : J → Finset (Fin n)) (hsub : ∀ i k, B i k ⊆ S i)
    (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ S i)).card ≤ r)
    (w : J → ℕ) (hw : ∀ i k, w i ≤ (B i k).card) (hwidth : ∀ i, (S i).card ≤ b*w i)
    (hN : ∀ i, Fintype.card (TiltEnvelopeIndex (K i)) ≤ N)
    (hmass : (∑ i, dyadicMass (w i)) ≤ massBudget) (hK : (∑ i, crossingCharge L (a i)) ≤ K₀) (T : ℝ) :
    ∃ M : Matrix (Cube ↥L) (Cube ↥(Lᶜ)) ℂ,
      (M.rank:ℝ) ≤ Real.exp (((b:ℝ)+1)*Real.log 2*T + massBudget) ∧
      average (fun x => ‖(∏ i, (1+complexWalshExpansion (a i) x)) -
        M (restrictCutSides L x).1 (restrictCutSides L x).2‖^4) ≤
      Real.exp (-4*regularCutTilt r*T + localCutMomentConstant (4*r) N C * (massBudget+K₀)/(r:ℝ)) := by
  let d := fun i => correctionCutMatrix L (a i)
  let qL := fun i => separatedLeftFactor L (a i)
  let qR := fun i => separatedRightFactor L (a i)
  let b' := ((b:ℝ)+1)*Real.log 2
  let δ := Real.exp (-(regularCutTilt r)*T + localCutMomentConstant (4*r) N C * (massBudget+K₀)/(4*(r:ℝ)))
  let view := restrictCutSides L
  have hb' : 0 ≤ b' := mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
  have hbudget : (∑ i, Real.exp (-b'*(w i:ℝ))*((d i).rank:ℝ)) ≤ massBudget := by
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      weighted_correction_rank_le L (S i) (a i) (B i) (c i) (hsub i) (ha i) b (w i) (hwidth i))
    simpa only [b', d, neg_mul] using hh.trans hmass
  have hq (i : J) (x : Cube (Fin n)) : qL i (view x).1 * qR i (view x).2 = regularCutSeparated L (a i) x :=
    (separatedCut_uses_side_factors L (a i) x).symm
  have hd (i : J) (x : Cube (Fin n)) : d i (view x).1 (view x).2 = regularCutCorrection L (a i) x := by
    simp [d, view, correctionCutMatrix]
  have hδ : δ^4 = Real.exp (-4*regularCutTilt r*T + localCutMomentConstant (4*r) N C * (massBudget+K₀)/(r:ℝ)) := by
    unfold δ
    rw [← Real.exp_nat_mul]
    push_cast
    congr 1
    ring
  have htail : average (fun x => ‖widthCutTail (fun i z => qL i (view z).1 * qR i (view z).2)
    (fun i z => d i (view z).1 (view z).2) (fun i => (w i:ℝ)) T x‖^4) ≤ δ^4 := by
    simp only [hq, hd, hδ]
    exact regularCut_width_tail_fourthMoment hr L a B c hC hc hcap ha S hsub hread w hw hN hmass hK T
  refine ⟨widthCutTruncation d qL qR (fun i => (w i:ℝ)) T, ?_⟩
  have h := widthCut_complex_certificate view d qL qR (fun i => (w i:ℝ)) T hb' hbudget htail
  dsimp only at h
  simpa only [hq, hd, ← regularCut_decomposition, hδ] using h

end
end LeanPapers.LowRankCuts
