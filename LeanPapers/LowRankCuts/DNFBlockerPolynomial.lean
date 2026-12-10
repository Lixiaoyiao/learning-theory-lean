import LeanPapers.LowRankCuts.DNFBlockerInclusion
import LeanPapers.LowRankCuts.DNFFactorBudget
import LeanPapers.LowRankCuts.WalshMajorant

/-! The exact inclusion–exclusion and Walsh norm steps for E.2. -/

namespace LeanPapers.LowRankCuts

open scoped Classical BigOperators

noncomputable section

/-- Signed degree-truncated inclusion–exclusion applied to Boolean-valued factors. -/
def blockerOccurrencePolynomial {A Ω : Type*} [Fintype A] (k : ℕ)
    (f : A → Ω → ℝ) (z : Ω) : ℝ :=
  1 - 2 * degreeTruncatedProduct (fun i => -f i z) k

theorem exists_blockerSurvives_iff {n m : ℕ} (terms : Fin m → Conjunction (Fin n))
    (blockers : Fin m → Finset (Fin m)) (he : ∀ i j, j ∈ blockers i → j < i) (z : Cube (Fin n)) :
    (∃ i, blockerSurvives terms blockers i z) ↔ ∃ i, (terms i).holds z := by
  classical
  constructor
  · rintro ⟨i,hi,_⟩
    exact ⟨i,hi⟩
  · intro ht
    let S := Finset.univ.filter (fun i => (terms i).holds z)
    have hS : S.Nonempty := by
      obtain ⟨i,hi⟩ := ht
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    let i := S.min' hS
    refine ⟨i,(Finset.mem_filter.mp (S.min'_mem hS)).2,?_⟩
    intro j hj hj'
    have hm : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj'⟩
    exact (not_lt_of_ge (S.min'_le j hm)) (he i j hj)

private theorem truncated_and_full_of_firing_bound {A : Type*} [Fintype A]
    (p : A → Prop) (t : ℕ) (h : (Finset.univ.filter p).card ≤ t) :
    degreeTruncatedProduct (fun i => -indicator p i) t = ∏ i, (1 - indicator p i) := by
  classical
  unfold degreeTruncatedProduct
  simp only [sub_eq_add_neg,Finset.prod_one_add]
  apply Finset.sum_filter_of_ne
  intro S _ hne
  have hSub : S ⊆ Finset.univ.filter p := by
    intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    by_contra hn
    have hZero : -indicator p i = 0 := by simp [indicator,hn]
    exact hne (Finset.prod_eq_zero hi hZero)
  exact (Finset.card_le_card hSub).trans h

/-- If the local blocker condition holds, the degree-a truncated polynomial
of the surviving terms computes the original signed DNF exactly. -/
theorem localBlocker_exact_truncated_polynomial {n m a b : ℕ}
    (terms : Fin m → Conjunction (Fin n)) (h : LocalBlockerBudget terms a b) :
    ∃ blockers : Fin m → Finset (Fin m),
      (∀ i j, j ∈ blockers i → j < i) ∧
      (∀ i j, j ∈ blockers i → (terms i).Compatible (terms j) →
        ((terms j).remaining (terms i).support).support.card ≤ b) ∧
      dnfSign Finset.univ (fun i => (terms i).holds) =
        blockerOccurrencePolynomial a (fun i => indicator (blockerSurvives terms blockers i)) := by
  classical
  obtain ⟨blockers,he,hw,hc⟩ := h
  refine ⟨blockers,he,hw,?_⟩
  funext z
  unfold dnfSign blockerOccurrencePolynomial
  let p (i : Fin m) := blockerSurvives terms blockers i z
  have hp (i) : indicator (blockerSurvives terms blockers i) z = indicator p i := rfl
  simp_rw [hp]
  rw [truncated_and_full_of_firing_bound p a (hc z)]
  have hEq := exists_blockerSurvives_iff terms blockers he z
  by_cases hSat : ∃ i, p i
  · have hTrue : ∃ i ∈ (Finset.univ : Finset (Fin m)), (terms i).holds z := by
      simpa only [Finset.mem_univ,true_and] using hEq.mp hSat
    obtain ⟨i,hi⟩ := hSat
    rw [if_pos hTrue,Finset.prod_eq_zero (Finset.mem_univ i) (by simp [indicator,hi])]
    norm_num
  · have hFalse : ¬ ∃ i ∈ (Finset.univ : Finset (Fin m)), (terms i).holds z := by
      simpa only [Finset.mem_univ,true_and] using fun hf => hSat (hEq.mpr hf)
    have hNone (i) : ¬p i := fun hi => hSat ⟨i,hi⟩
    rw [if_neg hFalse]
    norm_num [indicator,hNone]

def walshL1 {I : Type*} [Fintype I] [DecidableEq I] (f : Cube I → ℝ) : ℝ :=
  ∑ s, |walshCoeff f s|

private theorem walshCoeff_eq_re_of_expansion {I : Type*} [Fintype I] [DecidableEq I]
    (f : Cube I → ℝ) (a : Cube I → ℂ) (h : ∀ x, (f x : ℂ) = complexWalshExpansion a x)
    (s : Cube I) : walshCoeff f s = (a s).re := by
  have he : f = fun x => ∑ u, (a u).re * walsh u x := by
    funext x
    have hh := congrArg Complex.re (h x)
    simpa only [complexWalshExpansion,Complex.ofReal_re,Complex.re_sum,Complex.mul_re,
      Complex.ofReal_im,mul_zero,sub_zero] using hh
  rw [he]
  simp only [walshCoeff,correlation,Finset.sum_mul,average_finset_sum,mul_assoc,average_const_mul]
  change (∑ u, (a u).re * correlation (walsh u) (walsh s)) = _
  simp [walsh_orthonormal, mul_ite]

private theorem majorant_bounds_walshL1 {I : Type*} [Fintype I] [DecidableEq I]
    {f g : Cube I → ℝ} (h : WalshMajorized (fun x => (f x : ℂ)) g) :
    walshL1 f ≤ g (fun _ => true) := by
  obtain ⟨a,c,ha,hc,hac⟩ := h
  have hz (s : Cube I) : walsh s (fun _ => true) = 1 := by
    simp [walsh,walshBit,bitValue]
  rw [hc]
  simp only [hz,mul_one,walshL1]
  exact Finset.sum_le_sum (fun s _ => by
    rw [walshCoeff_eq_re_of_expansion f a ha s]
    exact (Complex.abs_re_le_norm _).trans (hac s))

private theorem self_walsh_majorant {I : Type*} [Fintype I] [DecidableEq I] (f : Cube I → ℝ) :
    WalshMajorized (fun x => (f x : ℂ)) (fun x => ∑ s, |walshCoeff f s| * walsh s x) := by
  refine ⟨fun s => (walshCoeff f s : ℂ),fun s => |walshCoeff f s|,fun x => ?_,fun _ => rfl,fun s => ?_⟩
  · unfold complexWalshExpansion
    simpa only [Complex.ofReal_sum,Complex.ofReal_mul] using
      congrArg Complex.ofReal (walsh_inversion f x)
  · simp


private theorem occurrence_terms_card_bound {A : Type*} [Fintype A] (k : ℕ) :
    ((((Finset.univ : Finset A).powerset.filter (fun U => U.card ≤ k)).card):ℝ) ≤
      Real.exp (Real.log ((Fintype.card A:ℝ)+1)*k+1) := by
  let N : ℝ := Fintype.card A
  have hN : 0 < N+1 := by dsimp [N]; positivity
  have hlog : 0 ≤ Real.log (N+1) := Real.log_nonneg
    (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) (Fintype.card A)))
  have hMid : N*Real.exp (-Real.log (N+1)) ≤ 1 := by
    rw [Real.exp_neg,Real.exp_log hN,← div_eq_mul_inv]
    exact (div_le_one hN).mpr (by linarith)
  exact (degreeTruncation_count_bound (A := A) k hlog).trans
    (Real.exp_le_exp.mpr (add_le_add le_rfl hMid))

/-- Degree-truncated inclusion–exclusion composes bounded Walsh norms
polynomially for each fixed degree. The factors need not be Boolean. -/
theorem blockerOccurrencePolynomial_walshL1 {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (k : ℕ) (f : A → Cube I → ℝ) {B : ℝ} (hB : 1 ≤ B) (hf : ∀ i, walshL1 (f i) ≤ B) :
    walshL1 (blockerOccurrencePolynomial k f) ≤
      1 + 2*Real.exp (Real.log ((Fintype.card A:ℝ)+1)*k+1)*B^k := by
  classical
  let S := ((Finset.univ : Finset A).powerset).filter (fun U => U.card ≤ k)
  let g (i : A) (x : Cube I) := ∑ s, |walshCoeff (f i) s| * walsh s x
  let G (x : Cube I) := ∑ U ∈ S, ∏ i ∈ U, g i x
  let P (x : Cube I) : ℂ := ∑ U ∈ S, ∏ i ∈ U, -(f i x : ℂ)
  have hMaj : WalshMajorized P G :=
    WalshMajorized.sum S _ _ (fun U _ =>
      WalshMajorized.prod U _ _ (fun i _ => (self_walsh_majorant (f i)).neg))
  have hMaj' : WalshMajorized (fun x => (blockerOccurrencePolynomial k f x : ℂ)) (fun x => 1+G x+G x) := by
    have hM := ((WalshMajorized.one (I := I)).add hMaj.neg).add hMaj.neg
    convert hM using 1
    funext x
    simp only [blockerOccurrencePolynomial,degreeTruncatedProduct,P,S,
      Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_ofNat,
      Complex.ofReal_sum,Complex.ofReal_prod,Complex.ofReal_neg]
    ring
  have hWalsh (s : Cube I) : walsh s (fun _ => true) = 1 := by simp [walsh,walshBit,bitValue]
  have hg (i : A) : g i (fun _ => true) = walshL1 (f i) := by simp only [g,hWalsh,mul_one,walshL1]
  have hG : G (fun _ => true) ≤ (S.card:ℝ)*B^k := by
    unfold G
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro U hU
    calc
      _ ≤ ∏ _i ∈ U, B := Finset.prod_le_prod (fun i _ => by
        rw [hg,walshL1]; exact Finset.sum_nonneg (fun _ _ => abs_nonneg _))
        (fun i _ => (hg i).trans_le (hf i))
      _ = B^U.card := Finset.prod_const _
      _ ≤ _ := pow_le_pow_right₀ hB (Finset.mem_filter.mp hU).2
  have hCount : (S.card:ℝ) ≤ Real.exp (Real.log ((Fintype.card A:ℝ)+1)*k+1) :=
    occurrence_terms_card_bound (A := A) k
  have hFinal := hG.trans (mul_le_mul_of_nonneg_right hCount (by positivity : 0 ≤ B^k))
  exact (majorant_bounds_walshL1 hMaj').trans (by linarith)

theorem occurrencePolynomial_abs_bound {A Ω : Type*} [Fintype A]
    (k : ℕ) (g : A → Ω → ℝ) (hg : ∀ i z, 0 ≤ g i z ∧ g i z ≤ 1) (z : Ω) :
    |blockerOccurrencePolynomial k g z| ≤ 1+2*Real.exp (Real.log ((Fintype.card A:ℝ)+1)*k+1) := by
  classical
  let S := ((Finset.univ : Finset A).powerset).filter (fun U => U.card ≤ k)
  let v (U : Finset A) : ℝ := ∏ i ∈ U, -g i z
  have hNorm (U : Finset A) : |v U| ≤ 1 := by
    change |∏ i ∈ U, -g i z| ≤ 1
    rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => by
      rw [abs_neg,abs_of_nonneg (hg i z).1]
      exact (hg i z).2)
  have hSum : |∑ U ∈ S, v U| ≤ (S.card:ℝ) := calc
    _ ≤ ∑ U ∈ S, |v U| := by simpa only [Real.norm_eq_abs] using norm_sum_le S v
    _ ≤ ∑ _U ∈ S, (1:ℝ) := Finset.sum_le_sum (fun U _ => hNorm U)
    _ = _ := by simp
  have hCount : (S.card:ℝ) ≤ Real.exp (Real.log ((Fintype.card A:ℝ)+1)*k+1) :=
    occurrence_terms_card_bound (A := A) k
  change |1-2*(∑ U ∈ S, v U)| ≤ _
  have hb := abs_sub_le (1:ℝ) 0 (2*(∑ U ∈ S, v U))
  simp only [sub_zero,zero_sub,abs_neg,abs_one,abs_mul,abs_of_nonneg (show (0:ℝ)≤2 by norm_num)] at hb
  linarith [hSum.trans hCount]

/-- Replacing the surviving terms by approximants changes the signed
polynomial only where some factor changes. This is the L1 transfer in E.2. -/
theorem blockerOccurrencePolynomial_l1_transfer {A Ω : Type*} [Fintype A] [Fintype Ω]
    (k : ℕ) (f g : A → Ω → ℝ) {δ : ℝ}
    (hSigned : ∀ z, |blockerOccurrencePolynomial k f z| ≤ 1)
    (hg : ∀ i z, 0 ≤ g i z ∧ g i z ≤ 1)
    (he : ∀ i, average (indicator (fun z => f i z ≠ g i z)) ≤ δ) :
    average (fun z => |blockerOccurrencePolynomial k f z - blockerOccurrencePolynomial k g z|) ≤
      (2+2*Real.exp (Real.log ((Fintype.card A:ℝ)+1)*k+1))*((Fintype.card A:ℝ)*δ) := by
  classical
  let Q := 2+2*Real.exp (Real.log ((Fintype.card A:ℝ)+1)*k+1)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  let bad (i : A) := indicator (fun z => f i z ≠ g i z)
  have hpoint (z) : |blockerOccurrencePolynomial k f z - blockerOccurrencePolynomial k g z| ≤
      Q*(∑ i, bad i z) := by
    by_cases hb : ∃ i, f i z ≠ g i z
    · obtain ⟨i,hi⟩ := hb
      have hS : 1 ≤ ∑ i, bad i z := by
        have hv := Finset.single_le_sum (fun j _ => show 0 ≤ bad j z by
          unfold bad indicator; split <;> norm_num) (Finset.mem_univ i)
        simpa only [bad,indicator,if_pos hi] using hv
      calc
        _ ≤ |blockerOccurrencePolynomial k f z| + |blockerOccurrencePolynomial k g z| := by
          simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (blockerOccurrencePolynomial k f z)
            0 (blockerOccurrencePolynomial k g z)
        _ ≤ Q := by
          unfold Q
          linarith [hSigned z,occurrencePolynomial_abs_bound k g hg z]
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hS hQ
    · push Not at hb
      have hSame : blockerOccurrencePolynomial k f z = blockerOccurrencePolynomial k g z := by
        unfold blockerOccurrencePolynomial
        rw [show (fun i => -f i z) = (fun i => -g i z) from funext (fun i => congrArg Neg.neg (hb i))]
      rw [hSame,sub_self,abs_zero]
      exact mul_nonneg hQ (Finset.sum_nonneg (fun j _ => by unfold bad indicator; split <;> norm_num))
  calc
    _ ≤ average (fun z => Q * ∑ i, bad i z) := average_mono hpoint
    _ = Q * ∑ i, average (bad i) := by rw [average_const_mul,average_finset_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum (fun i _ => he i)).trans_eq (by simp)) hQ

end

end LeanPapers.LowRankCuts


