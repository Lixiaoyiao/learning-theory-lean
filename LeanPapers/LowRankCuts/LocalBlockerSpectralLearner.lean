import LeanPapers.LowRankCuts.LocalBlockerSquare
import LeanPapers.LowRankCuts.WalshSparseCutRank
import LeanPapers.LowRankCuts.SpectralSerialInput
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Rat.Floor

/-! Proposition E.2 via the certified spectral learner. A sparse Walsh
approximation supplies one rank bound for every variable order. -/

namespace LeanPapers.LowRankCuts

open scoped Classical

def localBlockerRationalWalshBudget (s a b : ℕ) (τ : ℚ) : ℚ :=
  let N := 3*((s:ℚ)+1)^a
  let Z := max 1 ((2+2*N)^2*(s:ℚ)/τ^2)
  1+2*N*(2*Z)^((2:ℕ)^b*b*a)

def localBlockerSliceTolerance (n : ℕ) (ε : ℚ) : ℚ := ε/(256*((n+1:ℕ):ℚ))

def localBlockerLearnerRank (n s a b : ℕ) (ε : ℚ) : ℕ :=
  let τ := localBlockerSliceTolerance n ε
  let B := localBlockerRationalWalshBudget s a b τ
  ⌈(B+1)^2/τ^2⌉₊

noncomputable section

private theorem real_walshBudget_le_rational (s a b : ℕ) (τ : ℚ) :
    localBlockerWalshBudget s a b (τ:ℝ) ≤ (localBlockerRationalWalshBudget s a b τ:ℝ) := by
  let N := Real.exp 1*((s:ℝ)+1)^a
  let M := 3*((s:ℝ)+1)^a
  have hN₀ : 0 ≤ N := by dsimp [N]; positivity
  have hNM : N ≤ M := mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (by positivity)
  let Z := max 1 ((2+2*N)^2*(s:ℝ)/(τ:ℝ)^2)
  let W := max 1 ((2+2*M)^2*(s:ℝ)/(τ:ℝ)^2)
  have hZ : 0 ≤ Z := zero_le_one.trans (le_max_left _ _)
  have hZW : Z ≤ W := by
    apply max_le_max_left
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by positivity)
  have hZPow : (2*Z)^((2:ℕ)^b*b*a) ≤ (2*W)^((2:ℕ)^b*b*a) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [localBlockerWalshBudget_algebraic]
  simp only [localBlockerRationalWalshBudget,Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,
    Rat.cast_max,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one]
  change 1+2*N*(2*Z)^((2:ℕ)^b*b*a) ≤ 1+2*M*(2*W)^((2:ℕ)^b*b*a)
  exact add_le_add_right (mul_le_mul (by linarith : 2*N ≤ 2*M) hZPow (by positivity)
    (by positivity)) 1

theorem localBlockerClass_hasLowRankCuts {n s a b : ℕ} {ε : ℚ} (hε : 0 < ε)
    (order : Equiv.Perm (Fin (n+1))) {c : Cube (Fin (n+1)) → ℝ}
    (hc : c ∈ localBlockerClass (n+1) s a b) :
    IsSigned c ∧ HasLowRankCuts order c (localBlockerLearnerRank n s a b ε)
      ((ε:ℝ)/(128*((n+1:ℕ):ℝ))) := by
  rcases hc with ⟨m,hm,terms,hBudget,rfl⟩
  let τ := localBlockerSliceTolerance n ε
  have hτ : 0 < (τ:ℝ) := by
    have h : 0 < τ := by dsimp [τ,localBlockerSliceTolerance]; positivity
    exact_mod_cast h
  let B := localBlockerRationalWalshBudget s a b τ
  obtain ⟨P,hP,hWalsh⟩ := localBlocker_comparator_square_of_size terms hBudget hm hτ
  have hW : walshL1 P ≤ (B:ℝ) := hWalsh.trans (real_walshBudget_le_rational s a b τ)
  have hB : 0 ≤ (B:ℝ) := (Finset.sum_nonneg (fun _ _ => abs_nonneg _) : 0 ≤ walshL1 P).trans hW
  have hRank := lowRankCuts_of_l2Sq_walshL1 order _ P hB hτ hW hP
  have hBudgetEq : walshApproxRank (B:ℝ) (τ:ℝ) = localBlockerLearnerRank n s a b ε := by
    change ⌈((B:ℝ)+1)^2/(τ:ℝ)^2⌉₊ = ⌈(B+1)^2/τ^2⌉₊
    have he := congrArg Int.toNat (Rat.ceil_cast (α := ℝ) ((B+1)^2/τ^2))
    simpa only [Int.ceil_toNat,Rat.cast_add,Rat.cast_pow,Rat.cast_div,Rat.cast_one] using he
  have hTol : (τ:ℝ)+(τ:ℝ) = (ε:ℝ)/(128*((n+1:ℕ):ℝ)) := by
    dsimp only [τ,localBlockerSliceTolerance]
    push_cast
    have hDim : ((n:ℝ)+1) ≠ 0 := by positivity
    field_simp
    ring
  rw [hBudgetEq,hTol] at hRank
  exact ⟨fun x => by unfold dnfSign; split_ifs <;> simp,hRank⟩

/-- The same executable serial program as Theorem 2.2, at the explicit
rank bound for the E.2 class. Only the size and local blocker parameters are
provided; the comparator and its term representation are not inputs. -/
theorem exists_localBlocker_learner {n s a b : ℕ} {ε : ℚ} (hε : 0 < ε) (hε' : ε < 1/2)
    (order : Equiv.Perm (Fin (n+1))) (f : Cube (Fin (n+1)) → Bool) :
    let R := localBlockerLearnerRank n s a b ε
    let labels := rationalBit ∘ f
    let L := inverseAccuracy ε
    let den := rationalInputDenBits ε
    ∃ e : RationalTrainingTape n R ε ≃ Cube (Fin (rationalTrainingTapeBitCount n R ε)),
      (2/3:ℝ) ≤ eventMass (fun bits =>
        let out := binarySpectralFromSerialTape(n,R,ε,order,f,e,bits)
        signedError (realCast labels) (realCast (fun x => (out.value x).value.interpret)) ≤
          sInf (signedError (realCast labels) '' localBlockerClass (n+1) s a b) + (ε:ℝ) ∧
        out.gates ≤ polynomialSpectralSerialInputSteps n R L den ∧
        ∀ x, (out.value x).value.Valid ∧ (out.value x).gates ≤ polynomialSpectralBoostEvalGates n R L den) := by
  have hNE : (localBlockerClass (n+1) s a b).Nonempty := by
    refine ⟨_,0,Nat.zero_le _,Fin.elim0,?_,rfl⟩
    refine ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun _ => ?_⟩
    simp
  exact exists_binarySpectralFromFairSerialTape hε hε' order _ hNE f
    (fun _ hc => localBlockerClass_hasLowRankCuts hε order hc)

end

end LeanPapers.LowRankCuts
