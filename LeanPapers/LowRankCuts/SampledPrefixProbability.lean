import LeanPapers.LowRankCuts.SampledPrefix

/-! Uniform probability control of the actual recursive prefix tape. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix

noncomputable section

theorem stageSample_failure_bound {n K j m b : ℕ} (hK : 0 < K)
    (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → ℝ) (hg : IsBounded g) (s : PrefixState n K j)
    (hm : 0 < m) (hb : 0 < b) {t : ℝ} (ht : 0 < t)
    (hsize : 64 / t ^ 2 ≤ (m : ℝ)) (htolerance : t ≤ 1 / (100 * (K : ℝ) ^ 2)) :
    eventMass (fun pool : CutPool n (j + 1) m b => ¬stageSampleOkay order hj g s pool) ≤
      (2 * (K : ℝ)) ^ 2 * (19 / 32 : ℝ) ^ b := by
  let e := cutView order (j + 1) hj
  let φ := candidateBasis s.basis
  have hd : ((2 * retainedDimension K j : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left 2 (retainedDimension_bound hK j)
  have hK' : 0 < (K : ℝ) := by exact_mod_cast hK
  have ht' : ((2 * retainedDimension K j : ℕ) : ℝ) * (t / 2) ≤ 1 / (100 * (K : ℝ)) := by
    calc
      _ ≤ (2 * (K : ℝ)) * (t / 2) := mul_le_mul_of_nonneg_right hd (by positivity)
      _ ≤ (2 * (K : ℝ)) * ((1 / (100 * (K : ℝ) ^ 2)) / 2) := by
        apply mul_le_mul_of_nonneg_left (by linarith [htolerance]) (by positivity)
      _ = _ := by
        field_simp
  have hfail := covarianceMedian_frobenius_confidence (g ∘ e) (fun z => hg (e z)) φ
    (candidateBasis_ON s.basis s.ortho) hm hb ht hsize
  simp only [Fintype.card_fin] at hfail
  have hsub : eventMass (fun pool : CutPool n (j + 1) m b => ¬stageSampleOkay order hj g s pool) ≤
      eventMass (fun pool => ((2 * retainedDimension K j : ℕ) : ℝ) * (t / 2) <
        frobenius (covarianceMedian (g ∘ e) φ m b pool - covarianceMatrix (g ∘ e) φ)) := by
    apply eventMass_mono
    intro pool hp
    exact lt_of_le_of_lt ht' (lt_of_not_ge hp)
  refine hsub.trans (hfail.trans ?_)
  exact mul_le_mul_of_nonneg_right
    ((sq_le_sq₀ (Nat.cast_nonneg _) (by positivity)).mpr hd) (by positivity)

theorem prefixSample_failure_bound {n K m b : ℕ} (hK : 0 < K)
    (order : Equiv.Perm (Fin n)) (g : Cube (Fin n) → ℝ) (hg : IsBounded g)
    (hm : 0 < m) (hb : 0 < b) {t : ℝ} (ht : 0 < t)
    (hsize : 64 / t ^ 2 ≤ (m : ℝ)) (htolerance : t ≤ 1 / (100 * (K : ℝ) ^ 2))
    (j : ℕ) (hj : j ≤ n) :
    eventMass (fun z : PrefixTape n m b j => ¬prefixSampleOkay n K m b order g j hj z) ≤
      (j : ℝ) * ((2 * (K : ℝ)) ^ 2 * (19 / 32 : ℝ) ^ b) := by
  classical
  let δ := (2 * (K : ℝ)) ^ 2 * (19 / 32 : ℝ) ^ b
  induction j with
  | zero =>
    have he : indicator (fun z : PrefixTape n m b 0 =>
        ¬prefixSampleOkay n K m b order g 0 hj z) = fun _ => 0 := by
      funext z
      simp [prefixSampleOkay, indicator]
    unfold eventMass
    rw [he, average_const]
    norm_num
  | succ j ih =>
    have hj' : j ≤ n := by omega
    have hjs : j < n := by omega
    let P : PrefixTape n m b j → Prop := fun p => ¬prefixSampleOkay n K m b order g j hj' p
    let T : PrefixTape n m b j × CutPool n (j + 1) m b → Prop :=
      fun z => ¬stageSampleOkay order hjs g (samplePrefix n K m b order g j hj' z.1) z.2
    have hsub : eventMass (fun z : PrefixTape n m b j × CutPool n (j + 1) m b =>
        ¬prefixSampleOkay n K m b order g (j + 1) hj z) ≤
        eventMass (fun z => P z.1 ∨ T z) := by
      apply eventMass_mono
      intro z hz
      exact not_and_or.mp hz
    have h₁ : eventMass (fun z : PrefixTape n m b j × CutPool n (j + 1) m b => P z.1) ≤
        (j : ℝ) * δ := by
      rw [eventMass_prod_condition]
      have h : (fun x => eventMass (fun _ : CutPool n (j + 1) m b => P x)) = indicator P := by
        funext x
        exact average_const (Ω := CutPool n (j + 1) m b) _
      rw [h]
      exact ih hj'
    have h₂ : eventMass T ≤ δ := by
      rw [eventMass_prod_condition, ← average_const (Ω := PrefixTape n m b j) δ]
      apply average_mono
      intro p
      exact stageSample_failure_bound hK order hjs g hg (samplePrefix n K m b order g j hj' p)
        hm hb ht hsize htolerance
    have h := hsub.trans ((eventMass_or_le _ _).trans (add_le_add h₁ h₂))
    change _ ≤ (↑(j + 1) : ℝ) * δ
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact h

/-- A generated prefix run on the `(n+1)`-dimensional cube, using `n` proper cuts. -/
def generatedPrefixRun (n K m b : ℕ) (order : Equiv.Perm (Fin (n + 1)))
    (g : Cube (Fin (n + 1)) → ℝ) (z : PrefixTape (n + 1) m b n) :
    PrefixSweepRun (n + 1) (2 * retainedDimension K n) :=
  let s := samplePrefix (n + 1) K m b order g n (Nat.le_succ n) z
  ⟨s.trace, fun i => candidateBasis s.basis i ∘ (fullPrefixEquiv order).symm⟩

theorem generatedPrefixRun_valid (n K m b : ℕ) (order : Equiv.Perm (Fin (n + 1)))
    (g : Cube (Fin (n + 1)) → ℝ) (z : PrefixTape (n + 1) m b n)
    (h : prefixSampleOkay (n + 1) K m b order g n (Nat.le_succ n) z) :
    (generatedPrefixRun n K m b order g z).Valid order K g := by
  let s := samplePrefix (n + 1) K m b order g n (Nat.le_succ n) z
  have hs := samplePrefix_trace_valid order g n (Nat.le_succ n) z h
  have hon : UniformON (candidateBasis s.basis) := candidateBasis_ON s.basis s.ortho
  refine ⟨hs.1, ?_, ?_, ?_⟩
  · intro j hj
    exact hs.2 j (by omega)
  · intro i j
    change correlation (candidateBasis s.basis i ∘ (fullPrefixEquiv order).symm)
      (candidateBasis s.basis j ∘ (fullPrefixEquiv order).symm) = _
    rw [correlation_equiv]
    exact hon i j
  · change s.trace (n + 1 - 1) =
      orthogonalExpansion g (fun i => candidateBasis s.basis i ∘ (fullPrefixEquiv order).symm)
    rw [Nat.add_sub_cancel]
    rw [samplePrefix_trace_current order g n (Nat.le_succ n) z]
    rw [← projectAt_candidate order (Nat.lt_succ_self n) g s.basis]
    exact projectAt_full order g (candidateBasis s.basis)

theorem generatedPrefixRun_failure_bound (n K m b : ℕ) (hK : 0 < K)
    (order : Equiv.Perm (Fin (n + 1))) (g : Cube (Fin (n + 1)) → ℝ) (hg : IsBounded g)
    (hm : 0 < m) (hb : 0 < b) {t : ℝ} (ht : 0 < t)
    (hsize : 64 / t ^ 2 ≤ (m : ℝ)) (htolerance : t ≤ 1 / (100 * (K : ℝ) ^ 2)) :
    eventMass (fun z => ¬(generatedPrefixRun n K m b order g z).Valid order K g) ≤
      (n : ℝ) * ((2 * (K : ℝ)) ^ 2 * (19 / 32 : ℝ) ^ b) := by
  refine (eventMass_mono (fun z hz hgood => hz (generatedPrefixRun_valid n K m b order g z hgood))).trans ?_
  exact prefixSample_failure_bound hK order g hg hm hb ht hsize htolerance n (Nat.le_succ n)

end

end LeanPapers.LowRankCuts
