import LeanPapers.LowRankCuts.Halfspaces
import LeanPapers.LowRankCuts.SpectralSerialInput

/-! Remark 3.2. Simultaneous acceptance bins give a signed approximation
of any Boolean combination of a fixed number of halfspaces. -/

namespace LeanPapers.LowRankCuts

noncomputable section

open scoped Matrix

private def acceptanceBin (N : ℕ) (p : ℝ) (hp : p ≤ 1) : Fin (N + 1) :=
  ⟨⌊(N : ℝ) * p⌋₊, Nat.lt_succ_of_le
    ((Nat.floor_le_floor (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg N))).trans_eq (by simp))⟩

private theorem acceptanceBin_close (N : ℕ) {p q : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (h : acceptanceBin N p hp₁ = acceptanceBin N q hq₁) :
    |p - q| * (N : ℝ) ≤ 1 := by
  have he : ⌊(N : ℝ) * p⌋₊ = ⌊(N : ℝ) * q⌋₊ := congrArg Fin.val h
  have hpLo := Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) hp₀)
  have hqLo := Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) hq₀)
  have hpHi := Nat.lt_floor_add_one ((N : ℝ) * p)
  have hqHi := Nat.lt_floor_add_one ((N : ℝ) * q)
  rw [he] at hpLo hpHi
  have hAbs : |(N : ℝ)| = N := abs_of_nonneg (Nat.cast_nonneg N)
  rw [← hAbs, ← abs_mul]
  refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith only [hpLo, hqLo, hpHi, hqHi]

private theorem squared_booleanCombination_difference {b : ℕ}
    (F : Cube (Fin b) → Bool) (u v : Fin b → ℝ)
    (hu : ∀ i, u i = 1 ∨ u i = -1) (hv : ∀ i, v i = 1 ∨ v i = -1) :
    (bitValue (F (fun i => decide (0 ≤ u i))) - bitValue (F (fun i => decide (0 ≤ v i)))) ^ 2 ≤
      ∑ i, (u i - v i) ^ 2 := by
  by_cases h : u = v
  · subst v
    simp
  have hne : ∃ i, u i ≠ v i := by
    by_contra! h'
    exact h (funext h')
  obtain ⟨i, hi⟩ := hne
  have hi' : (u i - v i) ^ 2 = 4 := by
    rcases hu i with h₁ | h₁
    · rcases hv i with h₂ | h₂
      · exact (hi (h₁.trans h₂.symm)).elim
      · norm_num [h₁,h₂]
    · rcases hv i with h₂ | h₂
      · norm_num [h₁,h₂]
      · exact (hi (h₁.trans h₂.symm)).elim
  have hsum : (u i - v i)^2 ≤ ∑ j, (u j - v j)^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (u j - v j)) (Finset.mem_univ i)
  rw [hi'] at hsum
  refine le_trans ?_ hsum
  generalize F (fun j => decide (0 ≤ u j)) = a
  generalize F (fun j => decide (0 ≤ v j)) = c
  cases a <;> cases c <;> norm_num [bitValue]

private def thresholdCombinationMatrix {b : ℕ} {X Y : Type*}
    (F : Cube (Fin b) → Bool) (a : Fin b → X → ℝ) (c : Fin b → Y → ℝ)
    (t : Fin b → ℝ) : Matrix X Y ℝ :=
  fun x y => bitValue (F (fun i => decide (0 ≤ thresholdMatrix (a i) (c i) (t i) x y)))

set_option maxHeartbeats 550000 in
/-- One vector of acceptance bins suffices for the entire composition,
and only component signs which change can cause an error. -/
theorem thresholdCombination_lowRank {b : ℕ} {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty Y] (F : Cube (Fin b) → Bool) (a : Fin b → X → ℝ) (c : Fin b → Y → ℝ)
    (t : Fin b → ℝ) (N : ℕ) (ζ : ℝ) (hζ : 0 ≤ ζ) (hN : 0 < N)
    (hbudget : 4 * (b : ℝ) ≤ N * ζ ^ 2) :
    ∃ M : Matrix X Y ℝ, cutRank M ≤ (N+1)^b ∧
      cutL2 (thresholdCombinationMatrix F a c t - M) ≤ ζ := by
  let bin (x : X) (i : Fin b) :=
    acceptanceBin N (acceptance (a i) (c i) (t i) x) (acceptance_le_one _ _ _ _)
  let rows (p : Fin b → Fin (N+1)) (y : Y) : ℝ :=
    if h : ∃ x, bin x = p then
      bitValue (F (fun i => decide (0 ≤ thresholdMatrix (a i) (c i) (t i) h.choose y)))
    else 1
  let M : Matrix X Y ℝ := fun x y => rows (bin x) y
  refine ⟨M, ?_, ?_⟩
  · simpa only [M, Fintype.card_fun, Fintype.card_fin] using
      (cutRank_lookup bin (rows : Matrix (Fin b → Fin (N+1)) Y ℝ))
  have hrow (x : X) :
      average (fun y => (bitValue (F (fun i => decide (0 ≤ thresholdMatrix (a i) (c i) (t i) x y))) -
        M x y) ^ 2) ≤ ζ ^ 2 := by
    have hex : ∃ x', bin x' = bin x := ⟨x, rfl⟩
    have hm (y : Y) : M x y =
        bitValue (F (fun i => decide (0 ≤ thresholdMatrix (a i) (c i) (t i) hex.choose y))) :=
      dif_pos hex
    let u (i : Fin b) (y : Y) := thresholdMatrix (a i) (c i) (t i) x y
    let v (i : Fin b) (y : Y) := thresholdMatrix (a i) (c i) (t i) hex.choose y
    have hsign (i : Fin b) (x' : X) (y : Y) :
        thresholdMatrix (a i) (c i) (t i) x' y = 1 ∨
        thresholdMatrix (a i) (c i) (t i) x' y = -1 :=
      signed_isSigned (fun y => a i x' + c i y - t i) y
    have hcomponent (i : Fin b) :
        average (fun y => (u i y - v i y)^2) ≤ 4 / (N : ℝ) := by
      change l2Sq (fun y => u i y - v i y) ≤ _
      dsimp [u, v]
      rw [threshold_row_distance]
      have hb := acceptanceBin_close N (acceptance_nonneg (a i) (c i) (t i) x)
        (acceptance_le_one _ _ _ _) (acceptance_nonneg (a i) (c i) (t i) hex.choose)
        (acceptance_le_one _ _ _ _) (congrFun hex.choose_spec.symm i)
      apply (le_div_iff₀ (Nat.cast_pos.mpr hN : (0 : ℝ) < N)).mpr
      nlinarith only [hb]
    calc
      _ ≤ average (fun y => ∑ i, (u i y - v i y)^2) := average_mono (fun y => by
        rw [hm y]
        exact squared_booleanCombination_difference F (fun i => u i y) (fun i => v i y)
          (fun i => hsign i x y) (fun i => hsign i hex.choose y))
      _ = ∑ i, average (fun y => (u i y - v i y)^2) := by
        unfold average
        rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ _ : Fin b, 4 / (N : ℝ) := Finset.sum_le_sum (fun i _ => hcomponent i)
      _ = 4 * (b : ℝ) / N := by simp; ring
      _ ≤ ζ ^ 2 := (div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr (by simpa only [mul_comm] using hbudget)
  unfold cutL2 l2Norm l2Sq
  refine (Real.sqrt_le_iff).mpr ⟨hζ, ?_⟩
  simp only [Matrix.sub_apply, thresholdCombinationMatrix]
  rw [average_prod]
  by_cases hX : Nonempty X
  · letI := hX
    rw [← average_const (Ω := X) (ζ^2)]
    exact average_mono hrow
  · letI : IsEmpty X := ⟨fun x => hX ⟨x⟩⟩
    simpa [average] using sq_nonneg ζ

def halfspaceBooleanCombination {n b : ℕ} (F : Cube (Fin b) → Bool)
    (weights : Fin b → Fin n → ℝ) (thresholds : Fin b → ℝ) (x : Cube (Fin n)) : ℝ :=
  bitValue (F (fun i => decide (0 ≤ halfspace (weights i) (thresholds i) x)))

theorem halfspaceBooleanCombination_lowRankCuts {n b : ℕ} (order : Equiv.Perm (Fin n))
    (F : Cube (Fin b) → Bool) (weights : Fin b → Fin n → ℝ) (thresholds : Fin b → ℝ)
    {N : ℕ} {ζ : ℝ} (hζ : 0 ≤ ζ) (hN : 0 < N) (hbudget : 4 * (b : ℝ) ≤ N * ζ ^ 2) :
    HasLowRankCuts order (halfspaceBooleanCombination F weights thresholds) ((N+1)^b) ζ := by
  intro j _ hj
  let layout := prefixLayout hj.le order
  let a (i : Fin b) (x : Cube (Fin j)) := ∑ d, weights i (layout (.inl d)) * bitValue (x d)
  let c (i : Fin b) (y : Cube (Fin (n-j))) := ∑ d, weights i (layout (.inr d)) * bitValue (y d)
  have h : unfoldCut layout (halfspaceBooleanCombination F weights thresholds) =
      thresholdCombinationMatrix F a c thresholds := by
    funext x y
    unfold unfoldCut halfspaceBooleanCombination thresholdCombinationMatrix
    refine congrArg (fun v => bitValue (F v)) (funext (fun i => ?_))
    change decide (0 ≤ unfoldCut layout (halfspace (weights i) (thresholds i)) x y) = _
    rw [unfoldCut_halfspace]
    rfl
  rw [h]
  exact thresholdCombination_lowRank F a c thresholds N ζ hζ hN hbudget

def halfspaceCombinationClass (n b : ℕ) : Set (Cube (Fin n) → ℝ) :=
  {h | ∃ (F : Cube (Fin b) → Bool) (w : Fin b → Fin n → ℝ) (t : Fin b → ℝ),
    h = halfspaceBooleanCombination F w t}

/-- For fixed b this rank is polynomial in the dimension and inverse accuracy. -/
def halfspaceCombinationRank (n b L : ℕ) : ℕ := (4*b*(128*(n+1)*L)^2 + 2)^b

/-- The actual serial learner agnostically learns arbitrary Boolean combinations
of b halfspaces, with polynomial costs for each fixed b. -/
theorem exists_halfspaceCombination_serialLearner {n b : ℕ} {ε : ℚ}
    (hε : 0 < ε) (hε' : ε < 1/2) (order : Equiv.Perm (Fin (n+1)))
    (f : Cube (Fin (n+1)) → Bool) :
    let L := inverseAccuracy ε
    let R := halfspaceCombinationRank n b L
    let den := rationalInputDenBits ε
    let labels := rationalBit ∘ f
    ∃ e : RationalTrainingTape n R ε ≃ Cube (Fin (rationalTrainingTapeBitCount n R ε)),
      (2/3 : ℝ) ≤ eventMass (fun bits =>
        let out := binarySpectralFromSerialTape(n,R,ε,order,f,e,bits)
        signedError (realCast labels) (realCast (fun x => (out.value x).value.interpret)) ≤
          sInf (signedError (realCast labels) '' halfspaceCombinationClass (n+1) b) + (ε : ℝ) ∧
        out.gates ≤ polynomialSpectralSerialInputSteps n R L den ∧
        ∀ x, (out.value x).value.Valid ∧
          (out.value x).gates ≤ polynomialSpectralBoostEvalGates n R L den) := by
  let L := inverseAccuracy ε
  let N := 4*b*(128*(n+1)*L)^2 + 1
  let ζ := (ε : ℝ)/(128*((n+1 : ℕ) : ℝ))
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  have hprod : 1 ≤ (128*((n+1 : ℕ) : ℝ)*L)*ζ := by
    have hL : (ε : ℝ)⁻¹ ≤ (L : ℝ) := by exact_mod_cast inverseAccuracy_le ε
    dsimp [ζ]
    calc
      (1 : ℝ) = (ε : ℝ)⁻¹ * ε := (inv_mul_cancel₀ (by exact_mod_cast hε.ne' : (ε : ℝ) ≠ 0)).symm
      _ ≤ (L : ℝ) * ε := mul_le_mul_of_nonneg_right hL (by exact_mod_cast hε.le)
      _ = _ := by field_simp
  have hbudget : 4 * (b : ℝ) ≤ N * ζ^2 := by
    have hsq := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) hprod
    have hb := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (4:ℝ) * b by positivity)
    dsimp [N]
    push_cast
    simp only [Nat.cast_add, Nat.cast_one] at hb
    nlinarith only [hb, sq_nonneg ζ]
  have hNE : (halfspaceCombinationClass (n+1) b).Nonempty :=
    ⟨halfspaceBooleanCombination (fun _ => false) (fun _ _ => 0) (fun _ => 0), _, _, _, rfl⟩
  exact exists_binarySpectralFromFairSerialTape hε hε' order _ hNE f (by
    rintro _ ⟨F,w,t,rfl⟩
    exact ⟨fun z => by
      unfold halfspaceBooleanCombination
      generalize F (fun i => decide (0 ≤ halfspace (w i) (t i) z)) = o
      cases o <;> simp [bitValue],
      halfspaceBooleanCombination_lowRankCuts order F w t hζ.le (by omega) hbudget⟩)

set_option maxHeartbeats 950000 in
/-- The reciprocal-integer accuracy interface makes the fixed-b polynomial
bound explicit in the dimension and reciprocal accuracy. -/
theorem exists_halfspaceCombination_serialLearner_reciprocal {n b q : ℕ} (hq : 3 ≤ q)
    (order : Equiv.Perm (Fin (n+1))) (f : Cube (Fin (n+1)) → Bool) :
    let ε := (q : ℚ)⁻¹
    let R := halfspaceCombinationRank n b q
    let labels := rationalBit ∘ f
    ∃ e : RationalTrainingTape n R ε ≃ Cube (Fin (rationalTrainingTapeBitCount n R ε)),
      (2/3 : ℝ) ≤ eventMass (fun bits =>
        let out := binarySpectralFromSerialTape(n,R,ε,order,f,e,bits)
        signedError (realCast labels) (realCast (fun x => (out.value x).value.interpret)) ≤
          sInf (signedError (realCast labels) '' halfspaceCombinationClass (n+1) b) + (ε : ℝ) ∧
        out.gates ≤ polynomialSpectralSerialInputSteps n R q (Nat.log 2 q+1) ∧
        ∀ x, (out.value x).value.Valid ∧
          (out.value x).gates ≤ polynomialSpectralBoostEvalGates n R q (Nat.log 2 q+1)) := by
  let ε := (q : ℚ)⁻¹
  have hq₁ : 0 < (q : ℚ) := by exact_mod_cast (show 0 < q by omega)
  have hε : 0 < ε := inv_pos.mpr hq₁
  have hε' : ε < 1/2 := by
    unfold ε
    rw [← one_div]
    apply (div_lt_iff₀ hq₁).mpr
    have hq₂ : (3 : ℚ) ≤ q := by exact_mod_cast hq
    linarith
  have hL : inverseAccuracy ε = q := by
    unfold inverseAccuracy ε
    rw [inv_inv, Nat.ceil_natCast]
  have hd : rationalInputDenBits ε = Nat.log 2 q+1 := by
    unfold rationalInputDenBits ε
    rw [Rat.inv_natCast_den_of_pos (show 0 < q by omega)]
  have h := exists_halfspaceCombination_serialLearner (b := b) hε hε' order f
  dsimp only at h
  rw [hL,hd] at h
  exact h

end

end LeanPapers.LowRankCuts

