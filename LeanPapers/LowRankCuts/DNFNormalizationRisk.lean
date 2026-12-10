import LeanPapers.LowRankCuts.DNFEqualWidthPadding

/-! Risk transfer for equal-width bounded-occupancy DNF normalization. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical

noncomputable section

abbrev paddedInputEquiv (I : Type*) (w k : ℕ) :
    (Cube I × Cube (Fin w)) × Cube (Fin k) ≃ Cube (PaddedVariable I w k) where
  toFun t := padInput t.1.1 t.1.2 t.2
  invFun u := ((fun i => u (.inl i), fun j => u (.inr (.inl j))), fun j => u (.inr (.inr j)))
  left_inv _ := rfl
  right_inv u := by
    funext i
    rcases i with i | (j | j) <;> rfl

/-- A simulated label query inspects the common gate and only queries the
original label when the gate is active. -/
def paddedLabel {I : Type*} {w k : ℕ} (f : Cube I → ℝ) (u : Cube (PaddedVariable I w k)) : ℝ :=
  if allGate (fun j => u (.inr (.inr j))) then f (fun i => u (.inl i)) else -1

theorem paddedLabel_eval {I : Type*} {w k : ℕ} (f : Cube I → ℝ)
    (x : Cube I) (y : Cube (Fin w)) (z : Cube (Fin k)) :
    paddedLabel f (padInput x y z) = if allGate z then f x else -1 := rfl

theorem allGate_mass (k : ℕ) : average (indicator (allGate (k := k))) = ((2:ℝ)^k)⁻¹ := by
  let c : Conjunction (Fin k) := ⟨Finset.univ,fun _ => true⟩
  have h : c.holds = allGate := by funext z; simp [c,Conjunction.holds,allGate]
  rw [← h,conjunction_mass]
  simp [c]

private theorem disagreement_triangle {Ω : Type*} [Fintype Ω] (f g h : Ω → ℝ) :
    disagreement f h ≤ disagreement f g + disagreement g h := by
  rw [disagreement,disagreement,disagreement,← average_add]
  exact average_mono (fun z => by
    by_cases hfg : f z = g z <;> by_cases hgh : g z = h z <;>
      by_cases hfh : f z = h z <;> simp_all)

private theorem dnfSign_isSigned {Ω J : Type*} (terms : Finset J) (holds : J → Ω → Prop) :
    IsSigned (dnfSign terms holds) := fun z => by unfold dnfSign; split_ifs <;> simp

/-- Trimming wide terms increases the risk against any label function by at
most the sum of the discarded terms' masses. -/
theorem trimmedDNF_disagreement_le {I J : Type*} [Fintype I] [DecidableEq I] [DecidableEq J]
    (T : Finset J) (terms : J → Conjunction I) (w : ℕ) (f : Cube I → ℝ) :
    disagreement f (dnfSign (T.filter fun j => (terms j).support.card ≤ w) (fun j => (terms j).holds)) ≤
      disagreement f (dnfSign T (fun j => (terms j).holds)) + T.card * ((2:ℝ)^w)⁻¹ := by
  let c := dnfSign T (fun j => (terms j).holds)
  let c' := dnfSign (T.filter fun j => (terms j).support.card ≤ w) (fun j => (terms j).holds)
  have hs : (fun z => 4*(if c z = c' z then (0:ℝ) else 1)) = fun z => (c z-c' z)^2 := by
    funext z
    rcases dnfSign_isSigned T (fun j => (terms j).holds) z with h | h <;>
      rcases dnfSign_isSigned (T.filter fun j => (terms j).support.card ≤ w) (fun j => (terms j).holds) z
        with h' | h' <;> norm_num [show c z = _ from h,show c' z = _ from h']
  have he : 4*disagreement c c' = l2Sq (fun z => c z-c' z) := by
    rw [disagreement,← average_const_mul,hs,l2Sq]
  have h := width_trimming T terms w
  change l2Sq (fun z => c z-c' z) ≤ _ at h
  rw [← he] at h
  exact (disagreement_triangle f c c').trans (by linarith)

/-- The padded comparator has exactly the original error multiplied by the
probability of the common gate. -/
theorem paddedDNF_disagreement {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] (terms : J → Conjunction I)
    (w k : ℕ) (f : Cube I → ℝ) :
    disagreement (paddedLabel f) (dnfSign Finset.univ (fun t => (paddedDNF terms w k t).holds)) =
      ((2:ℝ)^k)⁻¹ * disagreement f (dnfSign Finset.univ (fun t => (terms t).holds)) := by
  rw [disagreement,← average_equiv (paddedInputEquiv I w k),average_prod]
  have h (p : Cube I × Cube (Fin w)) :
      (fun z : Cube (Fin k) => if paddedLabel f (padInput p.1 p.2 z) =
        dnfSign Finset.univ (fun t => (paddedDNF terms w k t).holds) (padInput p.1 p.2 z)
        then (0:ℝ) else 1) = fun z => indicator allGate z *
          (if f p.1 = dnfSign Finset.univ (fun j => (terms j).holds) p.1 then 0 else 1) := by
    funext z
    rw [paddedLabel_eval,paddedDNF_eval]
    by_cases hz : allGate z <;> simp [indicator,hz]
  change (average fun p : Cube I × Cube (Fin w) => average (fun z : Cube (Fin k) =>
    if paddedLabel f (padInput p.1 p.2 z) =
      dnfSign Finset.univ (fun t => (paddedDNF terms w k t).holds) (padInput p.1 p.2 z) then 0 else 1)) = _
  simp_rw [h,average_mul_const,allGate_mass]
  rw [average_const_mul,average_prod]
  apply congrArg (fun a => ((2:ℝ)^k)⁻¹ * a)
  apply congrArg (average (Ω := Cube I))
  funext x
  exact average_const (Ω := Cube (Fin w))
    (if f x = dnfSign Finset.univ (fun j => (terms j).holds) x then 0 else 1)

/-- On the true gate the mean risk over fixed auxiliary assignments is
bounded by the padded risk divided by the probability of the gate. -/
theorem average_slice_disagreement_le {I : Type*} [Fintype I] [DecidableEq I] {w k : ℕ}
    (f : Cube I → ℝ) (h : Cube (PaddedVariable I w k) → ℝ) :
    ((2:ℝ)^k)⁻¹ * average (fun y : Cube (Fin w) =>
      disagreement f (fun x => h (padInput x y (fun _ => true)))) ≤ disagreement (paddedLabel f) h := by
  let loss (x : Cube I) (y : Cube (Fin w)) :=
    if f x = h (padInput x y (fun _ => true)) then (0:ℝ) else 1
  have hAvg : (average (fun y : Cube (Fin w) => average (fun x => loss x y))) =
      average (fun p : Cube I × Cube (Fin w) => loss p.1 p.2) := by
    rw [← average_equiv (Equiv.prodComm (Cube (Fin w)) (Cube I)),average_prod]
    rfl
  change ((2:ℝ)^k)⁻¹ * average (fun y => average (fun x => loss x y)) ≤ _
  rw [hAvg,← average_const_mul,disagreement,← average_equiv (paddedInputEquiv I w k)]
  conv_rhs => rw [average_prod]
  apply average_mono
  intro p
  rw [← allGate_mass,← average_mul_const]
  apply average_mono
  intro (z : Cube (Fin k))
  change indicator allGate z * loss p.1 p.2 ≤
    if paddedLabel f (padInput p.1 p.2 z) = h (padInput p.1 p.2 z) then 0 else 1
  by_cases hz : allGate z
  · have he : z = fun _ => true := funext hz
    rw [paddedLabel_eval,if_pos hz,he]
    simp [loss,indicator,allGate]
  · simp only [indicator,if_neg hz,zero_mul]
    split_ifs <;> norm_num

/-- A mean loss of at most `e+ε/4` supplies an Ω(ε) fraction of auxiliary
assignments with loss at most `e+ε/2`. -/
theorem good_slice_mass {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (loss : Ω → ℝ) (hNonneg : ∀ x, 0 ≤ loss x) {e ε : ℝ} (he₁ : e ≤ 1)
    (hε₁ : ε ≤ 1) (hMean : average loss ≤ e+ε/4) :
    ε/6 ≤ average (indicator (fun x => loss x ≤ e+ε/2)) := by
  let G := indicator (fun x => loss x ≤ e+ε/2)
  have hLow : average (fun x => (e+ε/2)*(1-G x)) ≤ average loss := by
    apply average_mono
    intro x
    by_cases hx : loss x ≤ e+ε/2
    · simpa [G,indicator,hx] using hNonneg x
    · simpa [G,indicator,hx] using (le_of_not_ge hx)
  rw [average_const_mul,average_sub,average_const] at hLow
  have hg : 0 ≤ average G := average_nonneg (fun x => by dsimp [G,indicator]; split_ifs <;> norm_num)
  have hMul : (e+ε/2)*average G ≤ (3/2)*average G := mul_le_mul_of_nonneg_right (by linarith) hg
  nlinarith

end

end LeanPapers.LowRankCuts
