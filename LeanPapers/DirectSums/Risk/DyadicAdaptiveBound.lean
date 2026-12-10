import LeanPapers.DirectSums.Risk.DyadicEntropySum
import LeanPapers.DirectSums.Risk.GameConcentration

/-! Summation of the optimized adaptive estimates, including cutoff and penalty. -/

open scoped BigOperators

noncomputable section
namespace LeanPapers.DirectSums.Risk

/-- The first dyadic scale above `m/v` overshoots by a factor of at most two. -/
theorem exists_dyadic_cutoff {m v : ℝ} (hv : 0 < v) (hvm : v < m) :
    ∃ J : ℕ, m ≤ v*(2 : ℝ)^J ∧ v*(2 : ℝ)^J ≤ 2*m := by
  have h : ∃ n : ℕ, m ≤ v*(2 : ℝ)^n := by
    obtain ⟨n, hn⟩ := exists_nat_gt (m/v)
    have hpow : (n : ℝ) < (2 : ℝ)^n := by exact_mod_cast n.lt_two_pow_self
    exact ⟨n, (div_le_iff₀ hv).mp (hn.trans hpow).le |>.trans_eq (mul_comm _ _)⟩
  let J := Nat.find h
  have hJ : m ≤ v*(2 : ℝ)^J := Nat.find_spec h
  have hJ₀ : J ≠ 0 := by
    intro hz
    rw [hz, pow_zero, mul_one] at hJ
    exact (not_le_of_gt hvm) hJ
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hJ₀
  have hprev : ¬ m ≤ v*(2 : ℝ)^n := Nat.find_min h (by change n < J; rw [hn]; exact Nat.lt_succ_self _)
  refine ⟨J,hJ,?_⟩
  rw [hn, pow_succ]
  linarith only [lt_of_not_ge hprev]

def dyadicAdaptiveConstant (E V R : ℝ) : ℝ :=
  2*Real.sqrt (E*V) * ((6*32^3*Real.exp (1/16))/(1-Real.exp (-(1/16)))) +
    8*E*(720*8^6*Real.exp (1/8)) + R

theorem dyadicAdaptiveConstant_nonneg {E V R : ℝ} (hE : 0 ≤ E) (hR : 0 ≤ R) :
    0 ≤ dyadicAdaptiveConstant E V R := by
  unfold dyadicAdaptiveConstant
  have h : 0 < 1 - Real.exp (-(1/16 : ℝ)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  positivity

/-- After stopping at a dyadic cutoff, the terminal residual and all adaptive layers
have a common square-root bound without a logarithmic factor in `m/v`. -/
theorem dyadicAdaptive_sum_le {E V R v m M : ℝ} (hE : 0 ≤ E) (hV : 0 ≤ V) (hR : 0 ≤ R)
    (hv : 0 < v) (hm : 0 < m) (hM : 0 ≤ M) (J : ℕ)
    (hlo : m ≤ v*(2 : ℝ)^J) (hhi : v*(2 : ℝ)^J ≤ 2*m) :
    R*m*Real.sqrt ((1+M)*(1/2 : ℝ)^J) +
      (∑ j ∈ Finset.range J, (2*Real.sqrt ((E*v*((j : ℝ)+2)^5)*(V*m*Real.sqrt (1+M)*Real.sqrt ((1/2 : ℝ)^j))) +
        4*(E*v*((j : ℝ)+2)^5))) ≤
      dyadicAdaptiveConstant E V R * Real.sqrt (v*m) * Real.sqrt (1+M) := by
  let L := Real.sqrt (v*m)
  let U := Real.sqrt (1+M)
  let G := (6*32^3*Real.exp (1/16))/(1-Real.exp (-(1/16 : ℝ)))
  let P := 720*8^6*Real.exp (1/8 : ℝ)
  let Q (j : ℕ) := Real.sqrt (((j : ℝ)+2)^5 * Real.sqrt ((1/2 : ℝ)^j))
  have hG : 0 ≤ G := by
    have h : 0 < 1 - Real.exp (-(1/16 : ℝ)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    unfold G
    positivity
  have hU : 1 ≤ U := by
    unfold U
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    linarith
  have hU' : Real.sqrt U ≤ U := Real.sqrt_le_iff.mpr ⟨by positivity, by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hU) (show 0 ≤ U by positivity)]⟩
  have hQ : (∑ j ∈ Finset.range J, Q j) ≤ G := dyadicEntropy_sqrt_sum_le J
  have hroot (j : ℕ) :
      Real.sqrt ((E*v*((j : ℝ)+2)^5)*(V*m*U*Real.sqrt ((1/2 : ℝ)^j))) =
        Real.sqrt (E*V)*L*Real.sqrt U*Q j := by
    calc
      _ = Real.sqrt (((E*V)*(v*m))*U*(((j : ℝ)+2)^5 * Real.sqrt ((1/2 : ℝ)^j))) := by congr 1; ring
      _ = _ := by
        rw [Real.sqrt_mul (show 0 ≤ (E*V)*(v*m)*U by positivity), Real.sqrt_mul (show 0 ≤ (E*V)*(v*m) by positivity),
          Real.sqrt_mul (show 0 ≤ E*V by positivity)]
  have hsumRoot : (∑ j ∈ Finset.range J, 2*Real.sqrt ((E*v*((j : ℝ)+2)^5)*(V*m*U*Real.sqrt ((1/2 : ℝ)^j)))) ≤
      (2*Real.sqrt (E*V)*G)*L*U := by
    calc
      _ = (2*Real.sqrt (E*V)*L*Real.sqrt U) * (∑ j ∈ Finset.range J, Q j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [hroot]
        ring
      _ ≤ (2*Real.sqrt (E*V)*L*Real.sqrt U)*G := mul_le_mul_of_nonneg_left hQ (by positivity)
      _ ≤ (2*Real.sqrt (E*V)*L*U)*G := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU' (by positivity)) hG
      _ = _ := by ring
  have hPsum : (∑ j ∈ Finset.range J, ((j : ℝ)+2)^5) ≤ ((J : ℝ)+1)^6 := by
    calc
      _ ≤ ∑ _j ∈ Finset.range J, ((J : ℝ)+1)^5 := by
        apply Finset.sum_le_sum
        intro j hj
        have h : (j : ℝ)+1 ≤ J := by exact_mod_cast (Finset.mem_range.mp hj)
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = (J : ℝ)*((J : ℝ)+1)^5 := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((J : ℝ)+1)*((J : ℝ)+1)^5 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  have hupperSqrt : v*Real.sqrt ((2 : ℝ)^J) ≤ 2*L := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    unfold L
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hhi hv.le, mul_nonneg hv.le hm.le]
  have hsumLinear : (∑ j ∈ Finset.range J, 4*(E*v*((j : ℝ)+2)^5)) ≤ (8*E*P)*L*U := by
    calc
      _ = (4*E*v)*(∑ j ∈ Finset.range J, ((j : ℝ)+2)^5) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ ≤ (4*E*v)*(P*Real.sqrt ((2 : ℝ)^J)) :=
        mul_le_mul_of_nonneg_left (hPsum.trans (dyadicEntropy_cutoff_pow_le J)) (by positivity)
      _ = (4*E*P)*(v*Real.sqrt ((2 : ℝ)^J)) := by ring
      _ ≤ (4*E*P)*(2*L) := mul_le_mul_of_nonneg_left hupperSqrt (by positivity)
      _ ≤ (8*E*P)*L*U := by
        have h := mul_le_mul_of_nonneg_left hU (show 0 ≤ (8*E*P)*L by positivity)
        nlinarith only [h]
  have hlowerSqrt : m*Real.sqrt ((1/2 : ℝ)^J) ≤ L := by
    have he : (1/2 : ℝ)^J = ((2 : ℝ)^J)⁻¹ := by rw [one_div, inv_pow]
    have hlo' : m*((1/2 : ℝ)^J) ≤ v := by
      rw [he, ← div_eq_mul_inv]
      exact (div_le_iff₀ (by positivity)).mpr hlo
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    unfold L
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hlo' hm.le]
  have hTerm : R*m*Real.sqrt ((1+M)*(1/2 : ℝ)^J) ≤ R*L*U := by
    rw [Real.sqrt_mul (show 0 ≤ 1+M by positivity)]
    have he := mul_le_mul_of_nonneg_left hlowerSqrt (show 0 ≤ R*U by positivity)
    unfold U at he ⊢
    nlinarith only [he]
  change R*m*Real.sqrt ((1+M)*(1/2 : ℝ)^J) +
      (∑ j ∈ Finset.range J, (2*Real.sqrt ((E*v*((j : ℝ)+2)^5)*(V*m*U*Real.sqrt ((1/2 : ℝ)^j))) +
        4*(E*v*((j : ℝ)+2)^5))) ≤ dyadicAdaptiveConstant E V R * L * U
  rw [Finset.sum_add_distrib]
  unfold dyadicAdaptiveConstant
  change _ ≤ (2*Real.sqrt (E*V)*G + 8*E*P + R)*L*U
  linarith only [hTerm, hsumRoot, hsumLinear]

end LeanPapers.DirectSums.Risk

namespace LeanPapers.DirectSums.Risk.SequentialGame

universe u

/-- The dyadic entropy and variance estimates of the stopping argument give the
no-logarithm game value once the stopped score decomposition is instantiated. -/
theorem value_le_dyadic_layers {J : ℕ} {G : Fin J → Type*}
    [∀ j, Fintype (G j)] [∀ j, Nonempty (G j)] (g : SequentialGame.{u}) (q : g.Adversary)
    (hdual : g.dualValue q = g.value) (start : g.IncrementTree)
    (Δ : ∀ j, G j → g.IncrementTree) (hΔ : ∀ j k, g.incrementsBounded (Δ j k)) (selected : ∀ j, g.Path → G j)
    {E V R v m M : ℝ} (hE : 0 < E) (hV : 0 < V) (hR : 0 ≤ R) (hv : 0 < v) (hm : 0 < m) (hM : 0 ≤ M)
    (hlo : m ≤ v*(2 : ℝ)^J) (hhi : v*(2 : ℝ)^J ≤ 2*m)
    (hcount : ∀ j, Real.log (Fintype.card (G j) : ℝ) ≤ E*v*((j.val : ℝ)+2)^5)
    (hvar : ∀ j, (g.pathLaw q).expect (fun a => g.incrementVariance q (Δ j (selected j a)) a) ≤
      V*m*Real.sqrt (1+M)*Real.sqrt ((1/2 : ℝ)^j.val))
    (residual : g.Path → ℝ)
    (hres : (g.pathLaw q).expect residual ≤ R*m*Real.sqrt ((1+M)*(1/2 : ℝ)^J) - Real.sqrt (v*m)*M)
    (hdecomp : ∀ a, g.terminalScore a - g.pathBaseline q a ≤
      residual a + g.incrementScore q start a + ∑ j, g.incrementScore q (Δ j (selected j a)) a) :
    g.value ≤ Real.sqrt (v*m) * (dyadicAdaptiveConstant E V R + (dyadicAdaptiveConstant E V R)^2/4) := by
  let E' (j : Fin J) := E*v*((j.val : ℝ)+2)^5
  let V' (j : Fin J) := V*m*Real.sqrt (1+M)*Real.sqrt ((1/2 : ℝ)^j.val)
  have h := g.value_le_optimized_layers q hdual start Δ hΔ selected E' V'
    (fun j => by unfold E'; positivity) (fun j => by unfold V'; positivity) hcount hvar residual hdecomp
  let layer (j : ℕ) := 2*Real.sqrt ((E*v*((j : ℝ)+2)^5)*(V*m*Real.sqrt (1+M)*Real.sqrt ((1/2 : ℝ)^j))) +
    4*(E*v*((j : ℝ)+2)^5)
  change g.value ≤ (g.pathLaw q).expect residual + ∑ j : Fin J, layer j.val at h
  rw [Fin.sum_univ_eq_sum_range layer] at h
  unfold layer at h
  have hs := dyadicAdaptive_sum_le hE.le hV.le hR hv hm hM J hlo hhi
  apply regret_absorb_weight_moment (Real.sqrt_nonneg _) (dyadicAdaptiveConstant_nonneg hE.le hR) hM
  linarith only [h, hres, hs]

end LeanPapers.DirectSums.Risk.SequentialGame
