import LeanPapers.LowRankCuts.Basic

/-! Lemma 3.1: bin nested rows by their acceptance probabilities. -/

namespace LeanPapers.LowRankCuts

noncomputable section

open scoped BigOperators Matrix

variable {X Y : Type*} [Fintype Y]

def thresholdMatrix (a : X → ℝ) (b : Y → ℝ) (θ : ℝ) : Matrix X Y ℝ :=
  fun x y => signed (a x + b y - θ)

def acceptance (a : X → ℝ) (b : Y → ℝ) (θ : ℝ) (x : X) : ℝ :=
  average (fun y => if θ ≤ a x + b y then (1 : ℝ) else 0)

theorem acceptance_nonneg (a : X → ℝ) (b : Y → ℝ) (θ : ℝ) (x : X) :
    0 ≤ acceptance a b θ x :=
  average_nonneg (fun _ => by split_ifs <;> norm_num)

theorem acceptance_le_one [Nonempty Y] (a : X → ℝ) (b : Y → ℝ) (θ : ℝ) (x : X) :
    acceptance a b θ x ≤ 1 := by
  rw [← average_const (Ω := Y) (1 : ℝ)]
  exact average_mono fun _ => by split_ifs <;> norm_num

theorem threshold_row_distance_ordered (a : X → ℝ) (b : Y → ℝ) (θ : ℝ)
    {x x' : X} (h : a x ≤ a x') :
    l2Sq (fun y => thresholdMatrix a b θ x y - thresholdMatrix a b θ x' y) =
      4 * (acceptance a b θ x' - acceptance a b θ x) := by
  have hp : ∀ y : Y,
      (thresholdMatrix a b θ x y - thresholdMatrix a b θ x' y) ^ 2 =
      4 * ((if θ ≤ a x' + b y then (1 : ℝ) else 0) -
           (if θ ≤ a x + b y then (1 : ℝ) else 0)) := by
    intro y
    have hxy : θ ≤ a x + b y → θ ≤ a x' + b y := fun hy =>
      hy.trans (add_le_add_left h _)
    simp only [thresholdMatrix, signed, sub_nonneg]
    by_cases hx : θ ≤ a x + b y
    · norm_num [hx, hxy hx]
    · by_cases hx' : θ ≤ a x' + b y <;> norm_num [hx, hx']
  unfold l2Sq acceptance
  simp_rw [hp]
  rw [average_const_mul, average_sub]

theorem threshold_row_distance (a : X → ℝ) (b : Y → ℝ) (θ : ℝ) (x x' : X) :
    l2Sq (fun y => thresholdMatrix a b θ x y - thresholdMatrix a b θ x' y) =
      4 * |acceptance a b θ x - acceptance a b θ x'| := by
  rcases le_total (a x) (a x') with h | h
  · have hdist := threshold_row_distance_ordered a b θ h
    have hn := l2Sq_nonneg
      (fun y => thresholdMatrix a b θ x y - thresholdMatrix a b θ x' y)
    rw [hdist] at hn
    rw [hdist, abs_of_nonpos (by linarith)]
    ring
  · have hdist := threshold_row_distance_ordered a b θ h
    have hn := l2Sq_nonneg
      (fun y => thresholdMatrix a b θ x' y - thresholdMatrix a b θ x y)
    rw [hdist] at hn
    have heq : (fun y => (thresholdMatrix a b θ x y - thresholdMatrix a b θ x' y) ^ 2) =
        (fun y => (thresholdMatrix a b θ x' y - thresholdMatrix a b θ x y) ^ 2) := by
      funext y
      ring
    unfold l2Sq
    rw [heq]
    change l2Sq (fun y => thresholdMatrix a b θ x' y - thresholdMatrix a b θ x y) = _
    rw [hdist, abs_of_nonneg (by linarith)]

/-- Rows from a finite table of representatives have rank bounded by its size. -/
theorem cutRank_lookup [Fintype X] {B : Type*} [Fintype B] (bin : X → B)
    (rows : Matrix B Y ℝ) : cutRank (fun x y => rows (bin x) y) ≤ Fintype.card B := by
  classical
  let select : Matrix X B ℝ := fun x k => if k = bin x then 1 else 0
  have heq : (fun x y => rows (bin x) y) = select * rows := by
    ext x y
    simp [select, Matrix.mul_apply, ite_mul]
  rw [heq]
  unfold cutRank
  exact (Matrix.rank_mul_le_left select rows).trans (Matrix.rank_le_card_width select)

private def probabilityBin (N : ℕ) (p : ℝ) (hp' : p ≤ 1) : Fin (N + 1) :=
  ⟨⌊(N : ℝ) * p⌋₊, by
    apply Nat.lt_succ_of_le
    exact (Nat.floor_le_floor (show (N : ℝ) * p ≤ (N : ℝ) by nlinarith)).trans_eq
      (Nat.floor_natCast N)⟩

private theorem probabilityBin_close (N : ℕ) {p q : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (heq : probabilityBin N p hp' = probabilityBin N q hq') :
    |p - q| * (N : ℝ) ≤ 1 := by
  have he : ⌊(N : ℝ) * p⌋₊ = ⌊(N : ℝ) * q⌋₊ := congrArg Fin.val heq
  have hp₀ := Nat.floor_le (show 0 ≤ (N : ℝ) * p by positivity)
  have hq₀ := Nat.floor_le (show 0 ≤ (N : ℝ) * q by positivity)
  have hp₁ := Nat.lt_floor_add_one ((N : ℝ) * p)
  have hq₁ := Nat.lt_floor_add_one ((N : ℝ) * q)
  rw [he] at hp₀ hp₁
  calc
    |p - q| * (N : ℝ) = |(p - q) * (N : ℝ)| := by
      rw [abs_mul, show |(N : ℝ)| = N from abs_of_nonneg (Nat.cast_nonneg N)]
    _ ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩

/-- The rank bound is the paper's `⌈4 / ζ²⌉ + 1`, including the bin at one. -/
theorem thresholdMatrix_lowRank [Fintype X] [Nonempty Y] (a : X → ℝ) (b : Y → ℝ) (θ ζ : ℝ)
    (hζ : 0 < ζ) :
    ∃ M : Matrix X Y ℝ, cutRank M ≤ ⌈4 / ζ ^ 2⌉₊ + 1 ∧
      cutL2 (thresholdMatrix a b θ - M) ≤ ζ := by
  classical
  let N : ℕ := ⌈4 / ζ ^ 2⌉₊
  let bin (x : X) : Fin (N + 1) :=
    probabilityBin N (acceptance a b θ x) (acceptance_le_one a b θ x)
  let rows : Matrix (Fin (N + 1)) Y ℝ := fun k y =>
    if h : ∃ x, bin x = k then thresholdMatrix a b θ h.choose y else 0
  let M : Matrix X Y ℝ := fun x y => rows (bin x) y
  have hN : 4 / ζ ^ 2 ≤ (N : ℝ) := Nat.le_ceil _
  have hs : 0 < ζ ^ 2 := by positivity
  have hNZ : 4 ≤ (N : ℝ) * ζ ^ 2 := (div_le_iff₀ hs).mp hN
  have hn : 0 < (N : ℝ) := by nlinarith
  refine ⟨M, ?_, ?_⟩
  · simpa [M] using (cutRank_lookup bin rows)
  · have hrow : ∀ x : X, l2Sq (fun y => thresholdMatrix a b θ x y - M x y) ≤ ζ ^ 2 := by
      intro x
      have hx : ∃ x', bin x' = bin x := ⟨x, rfl⟩
      have heq : bin x = bin hx.choose := hx.choose_spec.symm
      have hc := probabilityBin_close N
        (acceptance_nonneg a b θ x) (acceptance_le_one a b θ x)
        (acceptance_nonneg a b θ hx.choose) (acceptance_le_one a b θ hx.choose)
        heq
      have hm : ∀ y, M x y = thresholdMatrix a b θ hx.choose y := by
        intro y
        exact dif_pos hx
      simp_rw [hm]
      rw [threshold_row_distance]
      apply (mul_le_mul_iff_right₀ hn).mp
      nlinarith
    have hav : l2Sq (fun p : X × Y => (thresholdMatrix a b θ - M) p.1 p.2) ≤ ζ ^ 2 := by
      by_cases hX : Nonempty X
      · letI := hX
        unfold l2Sq
        rw [average_prod, ← average_const (Ω := X) (ζ ^ 2)]
        exact average_mono hrow
      · letI : IsEmpty X := ⟨fun x => hX ⟨x⟩⟩
        simp [l2Sq, average, sq_nonneg]
    unfold cutL2 l2Norm
    exact (Real.sqrt_le_iff).2 ⟨le_of_lt hζ, hav⟩

theorem halfspace_lowRankCuts {n : ℕ} (order : Equiv.Perm (Fin n))
    (w : Fin n → ℝ) (θ ζ : ℝ) (hζ : 0 < ζ) :
    HasLowRankCuts order (halfspace w θ) (⌈4 / ζ ^ 2⌉₊ + 1) ζ := by
  intro j _ hj
  let layout := prefixLayout hj.le order
  have hm : unfoldCut layout (halfspace w θ) =
      thresholdMatrix
        (fun x => ∑ i, w (layout (.inl i)) * bitValue (x i))
        (fun y => ∑ k, w (layout (.inr k)) * bitValue (y k)) θ := by
    ext x y
    exact unfoldCut_halfspace layout w θ x y
  change ∃ M, cutRank M ≤ _ ∧ cutL2 (unfoldCut layout (halfspace w θ) - M) ≤ _
  rw [hm]
  exact thresholdMatrix_lowRank _ _ _ _ hζ

end

end LeanPapers.LowRankCuts
