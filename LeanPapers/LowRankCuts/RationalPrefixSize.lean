import LeanPapers.LowRankCuts.JacobiDenominator
import LeanPapers.LowRankCuts.RationalPrefix
import LeanPapers.LowRankCuts.RationalWeak
import LeanPapers.LowRankCuts.RationalBoosting

/-! Common-denominator propagation through the actual retained feature maps. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix

/-- Multiplying a rational by the indicated denominator gives an integer. -/
def ClearsDenominator (d : ℤ) (x : ℚ) : Prop := ∃ z : ℤ, x * (d : ℚ) = (z : ℚ)

namespace ClearsDenominator

theorem zero (d : ℤ) : ClearsDenominator d 0 := ⟨0, by simp⟩

theorem one (d : ℤ) : ClearsDenominator d 1 := ⟨d, by simp⟩

theorem neg {d : ℤ} {x : ℚ} (h : ClearsDenominator d x) : ClearsDenominator d (-x) := by
  obtain ⟨i, hi⟩ := h
  exact ⟨-i, by simp only [neg_mul, hi, Int.cast_neg]⟩

theorem mul {d e : ℤ} {x y : ℚ} (hx : ClearsDenominator d x) (hy : ClearsDenominator e y) :
    ClearsDenominator (d*e) (x*y) := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  refine ⟨i*j, ?_⟩
  push_cast
  rw [mul_mul_mul_comm, hi, hj]

theorem add {d : ℤ} {x y : ℚ} (hx : ClearsDenominator d x) (hy : ClearsDenominator d y) :
    ClearsDenominator d (x+y) := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  exact ⟨i+j, by rw [add_mul, hi, hj, Int.cast_add]⟩

theorem div_int {d : ℤ} (e : ℤ) {x : ℚ} (h : ClearsDenominator d x) :
    ClearsDenominator (d*e) (x / (e:ℚ)) := by
  by_cases he : e = 0
  · subst e
    simpa using zero 0
  · obtain ⟨i, hi⟩ := h
    refine ⟨i, ?_⟩
    have heq : (e:ℚ) ≠ 0 := by exact_mod_cast he
    calc
      _ = x * (d:ℚ) := by push_cast; field_simp
      _ = _ := hi

theorem clip {d : ℤ} {x : ℚ} (h : ClearsDenominator d x) :
    ClearsDenominator d (rationalClip x) := by
  have hmin : ClearsDenominator d (min 1 x) := by
    rcases min_choice (1:ℚ) x with he | he <;> rw [he] <;> first | exact one d | exact h
  unfold rationalClip
  rcases max_choice (-1:ℚ) (min 1 x) with he | he <;> rw [he] <;> first | exact (one d).neg | exact hmin

theorem scale {d : ℤ} (e : ℤ) {x : ℚ} (h : ClearsDenominator d x) :
    ClearsDenominator (d*e) x := by
  simpa only [mul_one] using h.mul (one e)

theorem sum {I : Type*} (S : Finset I) {d : ℤ} (f : I → ℚ)
    (h : ∀ i, ClearsDenominator d (f i)) : ClearsDenominator d (∑ i ∈ S, f i) := by
  choose num hnum using h
  exact ⟨∑ i ∈ S, num i, by rw [Finset.sum_mul]; simp [hnum]⟩

theorem of_div {d num : ℤ} {x : ℚ} (hd : d ≠ 0) (h : x = (num:ℚ)/(d:ℚ)) :
    ClearsDenominator d x := by
  refine ⟨num, ?_⟩
  rw [h, div_mul_cancel₀]
  exact_mod_cast hd

end ClearsDenominator

private def rotationDenBound (depth : ℕ) : ℤ := 2 * (2 : ℤ)^(2*(depth+1))

private theorem matrix_rotation_common_den {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ)
    (depth : ℕ) {p q : Fin m} (hpq : p ≠ q) :
    ∃ d : ℤ, 0 < d ∧ d ≤ rotationDenBound depth ∧
      ∀ i j, ClearsDenominator d (matrixPivotRotation A depth hpq i j) := by
  let t := jacobiParameter (A p q) (A p p - A q q) depth
  obtain ⟨d, nc, ns, hd, hbound, hc, hs⟩ :=
    jacobiParameter_rotation_denominator (A p q) (A p p - A q q) depth
  have hc' : ClearsDenominator d (rationalCos t) := ClearsDenominator.of_div hd.ne' hc
  have hs' : ClearsDenominator d (rationalSin t) := ClearsDenominator.of_div hd.ne' hs
  have hrot (i j : Bool ⊕ PivotRest p q) : ClearsDenominator d (rationalPivotRotation t i j) := by
    cases i with
    | inl a =>
      cases j with
      | inl b => cases a <;> cases b <;> first | exact hc' | exact hs' | exact hs'.neg
      | inr j => cases a <;> exact ClearsDenominator.zero d
    | inr i =>
      cases j with
      | inl b => cases b <;> exact ClearsDenominator.zero d
      | inr j =>
        change ClearsDenominator d (if i = j then (1:ℚ) else 0)
        split
        · exact ClearsDenominator.one d
        · exact ClearsDenominator.zero d
  exact ⟨d, hd, hbound, fun i j => hrot ((pivotEquiv p q hpq).symm i) ((pivotEquiv p q hpq).symm j)⟩

private theorem round_common_den {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (τ : ℚ) (depth : ℕ) :
    ∃ d : ℤ, 0 < d ∧ d ≤ rotationDenBound depth ∧
      ∀ i j, ClearsDenominator d (rationalJacobiRound A τ depth i j) := by
  have hone : ∃ d : ℤ, 0 < d ∧ d ≤ rotationDenBound depth ∧
      ∀ i j, ClearsDenominator d ((1 : Matrix (Fin m) (Fin m) ℚ) i j) := by
    refine ⟨1, by decide, ?_, ?_⟩
    · unfold rotationDenBound
      have h : 1 ≤ (2:ℤ)^(2*(depth+1)) := one_le_pow₀ (by decide)
      linarith
    · intro i j
      rw [Matrix.one_apply]
      split
      · exact ClearsDenominator.one 1
      · exact ClearsDenominator.zero 1
  let P (Q : Matrix (Fin m) (Fin m) ℚ) := ∃ d : ℤ, 0 < d ∧ d ≤ rotationDenBound depth ∧
    ∀ i j, ClearsDenominator d (Q i j)
  change P (rationalJacobiRound A τ depth)
  unfold rationalJacobiRound
  split
  · exact hone
  · split
    · exact hone
    · exact matrix_rotation_common_den A depth _

/-- The accumulated Jacobi map has a common denominator whose logarithm
is linear in the number of rotations, independently of the input's denominator. -/
theorem rationalJacobi_map_common_den {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ)
    (τ : ℚ) (depth rounds : ℕ) :
    ∃ d : ℤ, 0 < d ∧ d ≤ (rotationDenBound depth)^rounds ∧
      ∀ i j, ClearsDenominator d ((rationalJacobi A τ depth rounds).2 i j) := by
  induction rounds with
  | zero =>
    refine ⟨1, by decide, by simp, ?_⟩
    intro i j
    change ClearsDenominator 1 ((1 : Matrix (Fin m) (Fin m) ℚ) i j)
    rw [Matrix.one_apply]
    split
    · exact ClearsDenominator.one 1
    · exact ClearsDenominator.zero 1
  | succ k ih =>
    let P := rationalJacobi A τ depth k
    obtain ⟨d, hd, hdb, hPd⟩ := ih
    obtain ⟨e, he, heb, hQe⟩ := round_common_den P.1 τ depth
    refine ⟨d*e, mul_pos hd he, ?_, ?_⟩
    · rw [pow_succ]
      exact mul_le_mul hdb heb he.le (by unfold rotationDenBound; positivity)
    · intro i j
      change ClearsDenominator (d*e) ((P.2 * rationalJacobiRound P.1 τ depth) i j)
      rw [Matrix.mul_apply]
      exact ClearsDenominator.sum Finset.univ _ (fun l => (hPd i l).mul (hQe l j))

theorem rationalJacobi_common_den {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ)
    (τ : ℚ) (depth rounds : ℕ) (e : ℤ) (hA : ∀ i j, ClearsDenominator e (A i j)) :
    ∃ d : ℤ, 0 < d ∧ d ≤ (rotationDenBound depth)^rounds ∧
      (∀ i j, ClearsDenominator d ((rationalJacobi A τ depth rounds).2 i j)) ∧
      (∀ i j, ClearsDenominator (e*d^2) ((rationalJacobi A τ depth rounds).1 i j)) := by
  obtain ⟨d, hd, hbound, hU⟩ := rationalJacobi_map_common_den A τ depth rounds
  refine ⟨d, hd, hbound, hU, ?_⟩
  let P := rationalJacobi A τ depth rounds
  intro i j
  change ClearsDenominator (e*d^2) (P.1 i j)
  have hspec : P.1 = P.2ᵀ * A * P.2 := (rationalJacobi_spec A τ depth rounds).2.2
  rw [hspec, show e*d^2 = (d*e)*d by ring, Matrix.mul_apply]
  apply ClearsDenominator.sum
  intro k
  apply ClearsDenominator.mul _ (hU k j)
  rw [Matrix.mul_apply]
  exact ClearsDenominator.sum Finset.univ _ (fun l => (hU l i).mul (hA l k))

def retainedColumnDenBound (m K : ℕ) : ℤ :=
  let τ : ℚ := 1 / (100 * (K : ℚ))
  if m ≤ K then 1 else
    rotationDenBound (dyadicCount (64 * (m : ℚ) / τ)) ^
      (m^2 * dyadicCount (4 / τ^2))

theorem rationalRetainedColumns_common_den {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (K : ℕ) :
    ∃ d : ℤ, 0 < d ∧ d ≤ retainedColumnDenBound m K ∧
      ∀ i j, ClearsDenominator d (rationalRetainedColumns A K i j) := by
  let τ : ℚ := 1 / (100 * (K : ℚ))
  by_cases h : m ≤ K
  · refine ⟨1, by decide, by simp [retainedColumnDenBound, h], ?_⟩
    intro i j
    simp only [rationalRetainedColumns, dif_pos h]
    split
    · exact ClearsDenominator.one 1
    · exact ClearsDenominator.zero 1
  · obtain ⟨d, hd, hbound, hU⟩ := rationalJacobi_map_common_den A τ
      (dyadicCount (64 * (m : ℚ) / τ)) (m^2 * dyadicCount (4 / τ^2))
    refine ⟨d, hd, ?_, ?_⟩
    · simpa only [retainedColumnDenBound, if_neg h, τ] using hbound
    · intro i j
      simp only [rationalRetainedColumns, dif_neg h, rationalDiagonalizeEager_eq]
      exact hU i _

private theorem rationalCandidate_cleared {j d : ℕ} (p : PrefixChain j d) (D : ℤ)
    (h : ∀ i x, ClearsDenominator D (p.basis i x)) (i : Fin (2*d)) (x : Cube (Fin (j+1))) :
    ClearsDenominator D (rationalCandidate p i x) := by
  let k := rationalExtensionIndex d i
  have h₀ : ClearsDenominator 1 (if k.2 then rationalBit (x (Fin.last j)) else 1) := by
    split
    · cases hx : x (Fin.last j)
      · simpa [rationalBit, hx] using (ClearsDenominator.one 1).neg
      · simpa [rationalBit, hx] using ClearsDenominator.one 1
    · exact ClearsDenominator.one 1
  simpa only [rationalCandidate, mul_one, k] using (h k.1 (fun j => x j.castSucc)).mul h₀

/-- Denominator cap for the exact rational prefix features, as a product
of the bounds for the successive rotation maps. -/
def rationalPrefixDenBound (K : ℕ) : ℕ → ℤ
  | 0 => 1
  | j+1 => rationalPrefixDenBound K j * retainedColumnDenBound (2*retainedDimension K j) K

theorem sampleRationalPrefix_common_den (n K m b : ℕ) (order : Equiv.Perm (Fin n))
    (g : Cube (Fin n) → ℚ) (j : ℕ) (hj : j ≤ n) (z : PrefixTape n m b j) :
    ∃ D : ℤ, 0 < D ∧ D ≤ rationalPrefixDenBound K j ∧
      ∀ i x, ClearsDenominator D ((sampleRationalPrefix n K m b order g j hj z).basis i x) := by
  induction j with
  | zero =>
    refine ⟨1, by decide, by rfl, ?_⟩
    intro i x
    have hv : (Vector.ofFn (fun _ : Fin 1 => (1:ℚ))).get i = 1 := Vector.getElem_ofFn i.isLt
    change ClearsDenominator 1 ((Vector.ofFn (fun _ : Fin 1 => (1:ℚ))).get i)
    rw [hv]
    exact ClearsDenominator.one 1
  | succ j ih =>
    have hj₀ : j ≤ n := by omega
    let p := sampleRationalPrefix n K m b order g j hj₀ z.1
    let A := rationalStageCovariance order hj g p z.2
    obtain ⟨D, hD, hDb, hDp⟩ := ih hj₀ z.1
    obtain ⟨e, he, heb, hU⟩ := rationalRetainedColumns_common_den A K
    refine ⟨D*e, mul_pos hD he, ?_, ?_⟩
    · exact mul_le_mul hDb heb he.le (hD.le.trans hDb)
    · intro i x
      change ClearsDenominator (D*e) ((rationalRetainedBasis p A K).basis i x)
      unfold rationalRetainedBasis
      rw [rationalExtend_basis, materializeMatrix_eq]
      exact ClearsDenominator.sum Finset.univ _ (fun j =>
        (rationalCandidate_cleared p D hDp j x).mul (hU j i))

private theorem rationalSampleMean_common_den {Ω : Type*} (f : Ω → ℚ) (m : ℕ)
    (z : Samples Ω m) (d : ℤ) (h : ∀ x, ClearsDenominator d (f x)) :
    ClearsDenominator (d*m) (rationalSampleMean f m z) := by
  have hs : ClearsDenominator d (rationalSampleSum f m z) := by
    induction m with
    | zero => exact ClearsDenominator.zero d
    | succ m ih => exact (h z.1).add (ih z.2)
  simpa only [rationalSampleMean, Int.cast_natCast] using hs.div_int (m:ℤ)

/-- Rational medians choose an existing block mean, so they preserve a
common denominator for those means regardless of the number of blocks. -/
theorem rationalMedianOfMeans_common_den {Ω : Type*} (f : Ω → ℚ) (m b : ℕ)
    (z : Samples (Samples Ω m) b) (d : ℤ) (h : ∀ x, ClearsDenominator d (f x)) :
    ClearsDenominator (d*m) (rationalMedianOfMeans f m b z) := by
  let xs := sampleValues (rationalSampleMean f m) b z
  have hxs : ∀ x ∈ xs, ClearsDenominator (d*m) x := by
    induction b with
    | zero => simp [xs, sampleValues]
    | succ b ih =>
      change ∀ x ∈ rationalSampleMean f m z.1 :: sampleValues (rationalSampleMean f m) b z.2, _
      intro x hx
      rcases List.mem_cons.mp hx with he | ht
      · rw [he]
        exact rationalSampleMean_common_den f m z.1 d h
      · exact ih z.2 x ht
  let ys := xs.mergeSort (fun a b => decide (a ≤ b))
  change ClearsDenominator (d*m) (ys.getD (xs.length / 2) 0)
  unfold List.getD
  cases he : ys[xs.length / 2]? with
  | none => exact ClearsDenominator.zero _
  | some x => exact hxs x (List.mem_mergeSort.mp (List.mem_of_getElem? he))

/-- One full weak predictor uses the residual denominator only once.
The two factors of the feature denominator come from forming each fitted
coefficient and applying the fitted linear combination. -/
theorem rationalTerminalFinalize_common_den {n K m b t s : ℕ}
    (order : Equiv.Perm (Fin (n+1))) (g : Cube (Fin (n+1)) → ℚ)
    (z : PrefixTape (n+1) m b n × Samples (Samples (Cube (Fin (n+1))) t) s)
    (e : ℤ) (he : ∀ x, ClearsDenominator e (g x)) :
    ∃ d : ℤ, 0 < d ∧ d ≤ rationalPrefixDenBound K n ∧
      ∀ x, ClearsDenominator (e*d^2*t*2) (rationalTerminalFinalize (K := K) order g z x) := by
  let p := sampleRationalPrefix (n+1) K m b order g n (Nat.le_succ n) z.1
  let φ := rationalTerminalBasis order p
  obtain ⟨d, hd, hcap, hφ⟩ := sampleRationalPrefix_common_den (n+1) K m b order g n
    (Nat.le_succ n) z.1
  have hφd (i) (x) : ClearsDenominator d (φ i x) :=
    rationalCandidate_cleared p d hφ i ((fullPrefixEquiv order).symm x)
  have hco (i) : ClearsDenominator (e*d*t)
      (rationalMedianOfMeans (fun x => g x * φ i x) t s z.2) :=
    rationalMedianOfMeans_common_den _ t s z.2 (e*d) (fun x => (he x).mul (hφd i x))
  refine ⟨d, hd, hcap, ?_⟩
  intro x
  unfold rationalTerminalFinalize
  have hv (f : Fin (2*retainedDimension K n) → ℚ) (i : Fin (2*retainedDimension K n)) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt
  simp only [hv]
  apply ClearsDenominator.clip
  rw [show e*d^2*t*2 = ((e*d*t)*d)*2 by ring]
  have hsum : ClearsDenominator ((e*d*t)*d)
    (∑ i, rationalMedianOfMeans (fun x => g x * φ i x) t s z.2 * φ i x) :=
    ClearsDenominator.sum Finset.univ _ (fun i => (hco i).mul (hφd i x))
  exact hsum.div_int 2

/-- One accepted boosting step multiplies the old score denominator by
fresh factors. The old denominator is shared by both terms in the update. -/
theorem rationalBoostStep_score_common_den {Ω Seed : Type*}
    (cfg : RationalBoostParameters) (weak : RationalWeakSearch Ω Seed) (f : Ω → ℚ)
    (s : RationalBoostState Ω) (draw : RationalBoostRound Ω Seed cfg)
    {e sden W : ℤ} (he : 0 < e) (hsden : 0 < sden) (hW : 0 < W)
    (hstep : ClearsDenominator sden cfg.step)
    (hf : ∀ x, f x = 1 ∨ f x = -1)
    (hold : ∀ x, ClearsDenominator e (evaluateRationalScore cfg.step s.program x))
    (hweak : ∀ g, (∀ x, ClearsDenominator (e*2) (g x)) → ∀ seed,
      ∃ w : ℤ, 0 < w ∧ w ≤ W ∧ ∀ x, ClearsDenominator (e*w) (weak g seed x)) :
    ∃ d : ℤ, 0 < d ∧ d ≤ e*(sden*W) ∧ ∀ x,
      ClearsDenominator d (evaluateRationalScore cfg.step (rationalBoostStep cfg weak f s draw).program x) := by
  let a := evaluateRationalScore cfg.step s.program
  let g := rationalResidual f a
  have hfg (x : Ω) : ClearsDenominator e (f x) := by
    rcases hf x with hh | hh
    · rw [hh]; exact ClearsDenominator.one e
    · rw [hh]; exact (ClearsDenominator.one e).neg
  have hg (x : Ω) : ClearsDenominator (e*2) (g x) := by
    unfold g rationalResidual
    rw [sub_eq_add_neg]
    exact ((hfg x).add (hold x).neg).div_int 2
  have hwOne : (1:ℤ) ≤ W := by omega
  have hssOne : (1:ℤ) ≤ sden*W := by have h := mul_pos hsden hW; omega
  have oldbound : e ≤ e*(sden*W) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hssOne he.le
  unfold rationalBoostStep
  split
  · exact ⟨e, he, oldbound, hold⟩
  · split
    · exact ⟨e, he, oldbound, hold⟩
    next move hfound =>
      have hmem : move ∈ rationalBoostCandidates cfg weak g draw.1 := by
        unfold rationalBoostSelection at hfound
        exact List.mem_of_find?_eq_some hfound
      obtain ⟨w, hw, hwb, hdir⟩ : ∃ w : ℤ, 0 < w ∧ w ≤ W ∧ ∀ x,
          ClearsDenominator (e*w) (move.direction a x) := by
        unfold rationalBoostCandidates at hmem
        rcases List.mem_cons.mp hmem with hsign | hweakMem
        · subst move
          refine ⟨1, by decide, hwOne, ?_⟩
          intro x
          change ClearsDenominator (e*1) (-(if 0 ≤ a x then (1:ℚ) else -1))
          split
          · exact (ClearsDenominator.one (e*1)).neg
          · simpa only [neg_neg] using ClearsDenominator.one (e*1)
        · obtain ⟨A, hA, heq⟩ := List.mem_map.mp hweakMem
          have hsample (n : ℕ) (z : Samples Seed n) (hA : A ∈ sampleValues (weak g) n z) :
              ∃ seed, weak g seed = A := by
            induction n with
            | zero => simp [sampleValues] at hA
            | succ n ih =>
              change A ∈ weak g z.1 :: sampleValues (weak g) n z.2 at hA
              rcases List.mem_cons.mp hA with hh | hh
              · exact ⟨z.1, hh.symm⟩
              · exact ih z.2 hh
          obtain ⟨seed, rfl⟩ := hsample cfg.weakCalls draw.1 hA
          subst move
          exact hweak g hg seed
      refine ⟨e*(sden*w), mul_pos he (mul_pos hsden hw), ?_, ?_⟩
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwb hsden.le) he.le
      · intro x
        have hlocal : move.direction (fun _ => a x) x = move.direction a x := by cases move <;> rfl
        change ClearsDenominator (e*(sden*w))
          (rationalClip (a x + cfg.step * move.direction (fun _ => a x) x))
        rw [hlocal]
        apply ClearsDenominator.clip
        have hadded := hstep.mul (hdir x)
        rw [show sden*(e*w) = e*(sden*w) by ring] at hadded
        exact ((hold x).scale (sden*w)).add hadded

private theorem rationalBoostRun_score_common_den {Ω Seed : Type*}
    (cfg : RationalBoostParameters) (weak : RationalWeakSearch Ω Seed) (f : Ω → ℚ)
    {sden W : ℤ} (hsden : 0 < sden) (hW : 0 < W)
    (hstep : ClearsDenominator sden cfg.step) (hf : ∀ x, f x = 1 ∨ f x = -1)
    (hweak : ∀ e g, (∀ x, ClearsDenominator (e*2) (g x)) → ∀ seed,
      ∃ w : ℤ, 0 < w ∧ w ≤ W ∧ ∀ x, ClearsDenominator (e*w) (weak g seed x))
    (rounds : ℕ) (draws : Samples (RationalBoostRound Ω Seed cfg) rounds)
    (s : RationalBoostState Ω) {e : ℤ} (he : 0 < e)
    (hold : ∀ x, ClearsDenominator e (evaluateRationalScore cfg.step s.program x)) :
    ∃ d : ℤ, 0 < d ∧ d ≤ e*(sden*W)^rounds ∧ ∀ x,
      ClearsDenominator d (evaluateRationalScore cfg.step
        (runAdaptive (rationalBoostStep cfg weak f) rounds s draws).program x) := by
  induction rounds generalizing e s with
  | zero => exact ⟨e, he, by simp, hold⟩
  | succ n ih =>
    obtain ⟨d, hd, hab, hnext⟩ := rationalBoostStep_score_common_den cfg weak f s draws.1 he hsden hW
      hstep hf hold (hweak e)
    obtain ⟨u, hu, hub, hend⟩ := ih draws.2 _ hd hnext
    refine ⟨u, hu, hub.trans ?_, hend⟩
    rw [pow_succ, ← mul_assoc, mul_right_comm e]
    exact mul_le_mul_of_nonneg_right hab (pow_nonneg (mul_nonneg hsden.le hW.le) _)

def rationalWeakDenFactorBound (n R : ℕ) (ε : ℚ) : ℤ :=
  4 * (rationalPrefixDenBound (rationalSweepWidth (n+1) R ε) n)^2 *
    (rationalBlockSamples (rationalTerminalTolerance (rationalSweepTerminalDim n R ε) ε) : ℤ)

private theorem rationalPrefixDenBound_pos (K j : ℕ) : 0 < rationalPrefixDenBound K j := by
  induction j with
  | zero => change (0:ℤ) < 1; decide
  | succ j ih =>
    apply mul_pos ih
    unfold retainedColumnDenBound
    split
    · decide
    · unfold rotationDenBound
      positivity

/-- The score of the full rational spectral learner has a common
denominator bounded by a product of fresh factors, one per boosting round. -/
theorem rationalSpectralScore_common_den (n R : ℕ) (ε : ℚ) (order : Equiv.Perm (Fin (n+1)))
    (cfg : RationalBoostParameters) (f : Cube (Fin (n+1)) → ℚ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) (rounds : ℕ)
    (draws : Samples (RationalBoostRound (Cube (Fin (n+1))) (RationalSweepSeed n R ε) cfg) rounds) :
    ∃ d : ℤ, 0 < d ∧ d ≤ ((cfg.step.den:ℤ)*rationalWeakDenFactorBound n R ε)^rounds ∧ ∀ x,
      ClearsDenominator d (evaluateRationalScore cfg.step
        (runAdaptive (rationalBoostStep cfg (rationalSpectralWeak n R ε order) f)
          rounds ⟨[], false⟩ draws).program x) := by
  let K := rationalSweepWidth (n+1) R ε
  let t := rationalBlockSamples (rationalTerminalTolerance (rationalSweepTerminalDim n R ε) ε)
  have ht : 0 < (t:ℤ) := by exact_mod_cast rationalBlockSamples_pos _
  have hw : 0 < rationalWeakDenFactorBound n R ε :=
    mul_pos (mul_pos (by decide) (pow_pos (rationalPrefixDenBound_pos K n) 2)) ht
  have hsden : 0 < (cfg.step.den:ℤ) := by exact_mod_cast cfg.step.den_pos
  have hstep : ClearsDenominator cfg.step.den cfg.step := by
    apply ClearsDenominator.of_div (num := cfg.step.num) hsden.ne'
    simpa using (Rat.num_div_den cfg.step).symm
  have hweak (e : ℤ) (g : Cube (Fin (n+1)) → ℚ) (hg : ∀ x, ClearsDenominator (e*2) (g x))
      (seed : RationalSweepSeed n R ε) : ∃ w : ℤ, 0 < w ∧ w ≤ rationalWeakDenFactorBound n R ε ∧
        ∀ x, ClearsDenominator (e*w) (rationalSpectralWeak n R ε order g seed x) := by
    obtain ⟨d, hd, hcap, hpred⟩ := rationalTerminalFinalize_common_den (K := K) order g seed (e*2) hg
    refine ⟨4*d^2*t, mul_pos (mul_pos (by decide) (pow_pos hd 2)) ht, ?_, ?_⟩
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hcap 2)
        (by decide : (0:ℤ) ≤ 4)) ht.le
    · intro x
      rw [show e*(4*d^2*t) = (e*2)*d^2*t*2 by ring]
      exact hpred x
  simpa only [one_mul] using rationalBoostRun_score_common_den cfg (rationalSpectralWeak n R ε order)
    f hsden hw hstep hf hweak rounds draws ⟨[], false⟩ (e := 1) (by decide)
    (fun _ => ClearsDenominator.zero 1)

end LeanPapers.LowRankCuts
