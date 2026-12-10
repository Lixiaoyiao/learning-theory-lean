import LeanPapers.DirectSums.TotalVCCompressionReduction
import LeanPapers.DirectSums.Risk.ApproxPartialCompression
import Mathlib.Analysis.SpecificLimits.Normed

/-! High-margin finite voting and the bounded graph dimension of its dual class. -/

namespace LeanPapers.DirectSums.Lists

open scoped BigOperators Topology
open Risk Filter

noncomputable section

private def weightLaw {I : Type} [Fintype I] [Nonempty I] (w : I → ℝ)
    (hw : ∀ i, 0 < w i) : Law I := by
  have hW : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  refine ⟨fun i => w i / ∑ j, w j, fun i => div_nonneg (hw i).le hW.le, ?_⟩
  simp only [div_eq_mul_inv, ← Finset.sum_mul, mul_inv_cancel₀ hW.ne']

private def boostWeight {I E : Type} {t : ℕ} (predict : E → I → Bool) (target : I → Bool)
    (v : Fin t → E) (i : I) : ℝ :=
  2 ^ accumulatedErrors predict target v i

private theorem exists_boostWeight_small {I E : Type} [Fintype I] [Nonempty I]
    (predict : E → I → Bool) (target : I → Bool)
    (hweak : ∀ p : Law I, ∃ a : E, p.expect (fun i => error (predict a i) (target i)) ≤ 1/8)
    (t : ℕ) : ∃ votes : Fin t → E, (∑ i, boostWeight predict target votes i) ≤
      (Fintype.card I : ℝ) * (9/8 : ℝ)^t := by
  induction t with
  | zero => exact ⟨Fin.elim0,by simp [boostWeight,accumulatedErrors]⟩
  | succ t ih =>
    obtain ⟨votes,hvotes⟩ := ih
    let w := boostWeight predict target votes
    let W := ∑ i, w i
    have hw (i : I) : 0 < w i := by unfold w boostWeight; positivity
    have hW : 0 < W := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
    obtain ⟨a,ha⟩ := hweak (weightLaw w hw)
    refine ⟨Fin.snoc votes a,?_⟩
    have hstep (i : I) : boostWeight predict target (Fin.snoc votes a) i =
        w i*(1+error (predict a i) (target i)) := by
      unfold w boostWeight accumulatedErrors
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc,Fin.snoc_last]
      by_cases h : predict a i = target i <;> norm_num [error,h,pow_succ]
    have hsum : (∑ i, w i*error (predict a i) (target i)) ≤ W/8 := by
      have heq : (weightLaw w hw).expect (fun i => error (predict a i) (target i)) =
          (∑ i, w i*error (predict a i) (target i))/W := by
        unfold Law.expect
        change (∑ i, (w i / W) * error (predict a i) (target i)) = _
        simp only [div_eq_mul_inv, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      rw [heq,div_le_iff₀ hW] at ha
      linarith
    calc
      _ = W + ∑ i, w i * error (predict a i) (target i) := by
        simp only [hstep,mul_add,mul_one,Finset.sum_add_distrib,W]
      _ ≤ (9/8 : ℝ)*W := by linarith
      _ ≤ (9/8 : ℝ)*((Fintype.card I : ℝ)*(9/8 : ℝ)^t) :=
        mul_le_mul_of_nonneg_left hvotes (by norm_num)
      _ = _ := by rw [pow_succ]; ring

private def uniformLaw (U : Type) [Fintype U] [Nonempty U] : Law U where
  mass _ := (Fintype.card U : ℝ)⁻¹
  mass_nonneg _ := inv_nonneg.mpr (by positivity)
  sum_mass := by simp [Finset.sum_const,nsmul_eq_mul,ne_of_gt (Fintype.card_pos : 0 < Fintype.card U)]

/-- Weighting the mistakes produces a finite law on the weak predictors
with at most one quarter of its mass wrong at each training coordinate. -/
theorem exists_strong_vote_law {I E : Type} [Fintype I] [Nonempty I] [Fintype E]
    (predict : E → I → Bool) (target : I → Bool)
    (hweak : ∀ p : Law I, ∃ a : E, p.expect (fun i => error (predict a i) (target i)) ≤ 1/8) :
    ∃ μ : Law E, ∀ i, μ.expect (fun a => error (predict a i) (target i)) ≤ 1/4 := by
  let q : ℝ := (9/8 : ℝ)^4 / 2
  have hq : |q| < 1 := by norm_num [q,abs_of_nonneg (by positivity : 0 ≤ (9/8 : ℝ)^4/2)]
  have ht : Tendsto (fun n : ℕ => (Fintype.card I : ℝ)*q^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq).const_mul (Fintype.card I : ℝ)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1)))
  let m := max 1 N
  have hm : 0 < m := Nat.zero_lt_one.trans_le (le_max_left _ _)
  have hSmall := hN m (le_max_right _ _)
  have hBig : (Fintype.card I : ℝ)*(9/8 : ℝ)^(4*m) < (2 : ℝ)^m := by
    dsimp only [q] at hSmall
    rw [div_pow,← mul_div_assoc,div_lt_iff₀ (by positivity)] at hSmall
    simpa only [← pow_mul,one_mul] using hSmall
  obtain ⟨votes,hv⟩ := exists_boostWeight_small predict target hweak (4*m)
  have hpoint (i : I) : accumulatedErrors predict target votes i < m := by
    by_contra! hi
    have hThis : (2 : ℝ)^m ≤ boostWeight predict target votes i :=
      pow_le_pow_right₀ (by norm_num) hi
    have hSum : boostWeight predict target votes i ≤ ∑ j, boostWeight predict target votes j :=
      Finset.single_le_sum (fun j _ => by unfold boostWeight; positivity) (Finset.mem_univ _)
    exact (not_lt_of_ge (hThis.trans (hSum.trans hv))) hBig
  letI : Nonempty (Fin (4*m)) := ⟨⟨0,Nat.mul_pos (by decide) hm⟩⟩
  let μ := (uniformLaw (Fin (4*m))).map votes
  refine ⟨μ,fun i => ?_⟩
  rw [show μ.expect (fun a => error (predict a i) (target i)) =
      ((accumulatedErrors predict target votes i : ℕ) : ℝ) / (((4*m : ℕ)) : ℝ) by
    unfold μ
    rw [Law.expect_map]
    unfold Law.expect uniformLaw
    simp only [Function.comp_apply,← Finset.mul_sum,Fintype.card_fin,accumulatedErrors,
      Nat.cast_sum,error,div_eq_inv_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp]
  apply (div_le_iff₀ (by positivity : 0 < ((4*m : ℕ) : ℝ))).mpr
  push_cast
  have hh : (accumulatedErrors predict target votes i : ℝ) ≤ (m : ℝ) := by exact_mod_cast (hpoint i).le
  linarith

/-- Transposing an evaluation table increases the binary graph
dimension by at most an exponential in the original bound. -/
theorem graphDim_dual_bound {X I E : Type} {F : Set (X → Bool)} {d : ℕ}
    (hd : ∀ (n : ℕ) (x : Fin n → X), GraphShatters F x → n ≤ d)
    (predict : E → X → Bool) (hPredict : ∀ e, predict e ∈ F) (x : I → X)
    (n : ℕ) (z : Fin n → E)
    (h : GraphShatters (Set.range (fun i : I => fun a : E => predict a (x i))) z) :
    n ≤ 2^(d+1) := by
  classical
  by_contra! hn
  let letters := Fin (d+1) → Bool
  let enum : letters ≃ Fin (2^(d+1)) := Fintype.equivFinOfCardEq (by simp [letters])
  let j : letters ↪ Fin n := enum.toEmbedding.trans ⟨Fin.castLE hn.le,Fin.castLE_injective _⟩
  obtain ⟨y,hy⟩ := h
  have actual (target : Fin n → Bool) : ∃ i : I, ∀ k, predict (z k) (x i) = target k := by
    obtain ⟨_,⟨i,rfl⟩,hFit⟩ := hy (fun k => decide (target k = y k))
    refine ⟨i,fun k => ?_⟩
    have h := hFit k
    cases h₁ : predict (z k) (x i) <;> cases h₂ : target k <;> cases h₃ : y k <;> simp_all
  have hcol (i : Fin (d+1)) : ∃ a : I, ∀ word, predict (z (j word)) (x a) = word i := by
    let chosen (k : Fin n) := if he : ∃ word, j word = k then (Classical.choose he) i else false
    obtain ⟨a,ha⟩ := actual chosen
    refine ⟨a,fun word => (ha (j word)).trans ?_⟩
    have he : ∃ w, j w = j word := ⟨word,rfl⟩
    unfold chosen
    rw [dif_pos he,j.injective (Classical.choose_spec he)]
  choose coord hcoord using hcol
  have hSh : GraphShatters F (fun i => x (coord i)) := by
    refine ⟨fun _ => true,fun word => ⟨predict (z (j word)),hPredict _,fun i => ?_⟩⟩
    rw [hcoord]
  exact (Nat.not_succ_le_self _) (hd _ _ hSh)

end

end LeanPapers.DirectSums.Lists
