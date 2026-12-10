import LeanPapers.DirectSums.Risk.RademacherMax
import LeanPapers.DirectSums.Risk.MulticlassCoverReduction
import LeanPapers.DirectSums.Risk.DyadicEntropySum

/-! Chaining Boolean empirical covers in the square-root metric. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

def bitReal (b : Bool) : ℝ := if b then 1 else 0

def signedBinaryWord {n : ℕ} (b : Bool) (a : Fin n → Bool) (i : Fin n) : ℝ := rademacherSign b * bitReal (a i)

private theorem signedBinaryWord_square_le {n : ℕ} (b : Bool) (a : Fin n → Bool) :
    (∑ i, (signedBinaryWord b a i)^2) ≤ (n : ℝ) := by
  calc
    _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum (fun i _ => by
      cases b <;> cases ha : a i <;> norm_num [signedBinaryWord,bitReal,rademacherSign,ha])
    _ = _ := by simp [nsmul_eq_mul]

private theorem signedBinaryWord_sqDist {n : ℕ} (b : Bool) (a c : Fin n → Bool) :
    (∑ i, (signedBinaryWord b a i-signedBinaryWord b c i)^2) = traceWordDistance a c := by
  unfold traceWordDistance
  apply Finset.sum_congr rfl
  intro i _
  cases b <;> cases ha : a i <;> cases hc : c i <;>
    norm_num [signedBinaryWord,bitReal,rademacherSign,ha,hc,error]

private theorem signedBinaryWord_scoreDiff_le {n : ℕ} (b : Bool) (a c s : Fin n → Bool) :
    signedSum (signedBinaryWord b a) s - signedSum (signedBinaryWord b c) s ≤ traceWordDistance a c := by
  rw [← signedSum_sub]
  unfold signedSum traceWordDistance
  apply Finset.sum_le_sum
  intro i _
  cases hs : s i <;> cases b <;> cases ha : a i <;> cases hc : c i <;>
    norm_num [signedBinaryWord,bitReal,rademacherSign,ha,hc,hs,error]

def chainingGeometricConstant : ℝ := (6*32^3*Real.exp (1/16))/(1-Real.exp (-(1/16)))

theorem chainingGeometricConstant_nonneg : 0 ≤ chainingGeometricConstant := by
  unfold chainingGeometricConstant
  have h : 0 < 1 - Real.exp (-(1/16 : ℝ)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  positivity

private theorem chaining_geometric_sum_le (J : ℕ) :
    (∑ j : Fin J, Real.sqrt (((j.val : ℝ)+3)^2 * (1/2 : ℝ)^j.val)) ≤ chainingGeometricConstant := by
  rw [Fin.sum_univ_eq_sum_range (fun j => Real.sqrt (((j : ℝ)+3)^2 * (1/2 : ℝ)^j))]
  apply (Finset.sum_le_sum (fun j _ => ?_)).trans (dyadicEntropy_sqrt_sum_le J)
  apply Real.sqrt_le_sqrt
  let x := (j : ℝ)+2
  have hx : 2 ≤ x := by unfold x; linarith [show 0 ≤ (j : ℝ) by positivity]
  have he : x+1 ≤ x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x by positivity)]
  have ha : ((j : ℝ)+3)^2 ≤ ((j : ℝ)+2)^5 := by
    calc
      _ = (x+1)^2 := by unfold x; ring
      _ ≤ (x^2)^2 := pow_le_pow_left₀ (by positivity) he 2
      _ = x^4 := by ring
      _ ≤ x^5 := pow_le_pow_right₀ (by linarith) (by decide)
  have hb₀ : 0 ≤ (1/2 : ℝ)^j := by positivity
  have hb₁ : (1/2 : ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hb : (1/2 : ℝ)^j ≤ Real.sqrt ((1/2 : ℝ)^j) := (Real.le_sqrt hb₀ hb₀).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_left hb₁ hb₀])
  exact mul_le_mul ha hb hb₀ (by positivity)

def finiteRademacherChainConstant : ℝ := 2*Real.sqrt 65536 + 2*Real.sqrt 131072*chainingGeometricConstant+1

theorem one_le_finiteRademacherChainConstant : 1 ≤ finiteRademacherChainConstant := by
  unfold finiteRademacherChainConstant
  have h₀ : 0 ≤ 2*Real.sqrt 65536 := by positivity
  have h₁ : 0 ≤ 2*Real.sqrt 131072*chainingGeometricConstant :=
    mul_nonneg (by positivity) chainingGeometricConstant_nonneg
  exact le_add_of_nonneg_left (add_nonneg h₀ h₁)

set_option maxHeartbeats 3000000 in
/-- Binary empirical covers of quadratic scale entropy give expected signed maxima
of order `sqrt(d*n)`. Doubling the class by a sign handles absolute deviation. -/
theorem expected_binary_signed_max_le_of_dyadic_covers {Θ : Type*} [Fintype Θ] [Nonempty Θ]
    {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (truth : Θ → Fin n → Bool)
    (C : ℕ → Finset (Fin n → Bool)) (rep : ∀ j, Θ → ↥(C j))
    (hcard : ∀ j, ((C j).card : ℝ) ≤ Real.exp (8192*(d : ℝ)*((j : ℝ)+2)^2))
    (hfit : ∀ j h, traceWordDistance (rep j h).val (truth h) ≤ (n : ℝ)*(1/2 : ℝ)^j) :
    (Law.pi (fun _ : Fin n => fairBit)).expect (fun s => finiteScoreMax
      (fun h : Θ × Bool => signedSum (signedBinaryWord h.2 (truth h.1)) s)) ≤
      finiteRademacherChainConstant*Real.sqrt ((d : ℝ)*n) := by
  let Q := Law.pi (fun _ : Fin n => fairBit)
  let θ₀ := Classical.choice ‹Nonempty Θ›
  letI (j : ℕ) : Nonempty ↥(C j) := ⟨rep j θ₀⟩
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog₂ : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hcpos (j : ℕ) : 0 < ((C j).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨(rep j θ₀).val,(rep j θ₀).property⟩
  have hclog (j : ℕ) : Real.log ((C j).card : ℝ) ≤ 8192*(d : ℝ)*((j : ℝ)+2)^2 :=
    (Real.log_le_iff_le_exp (hcpos j)).mpr (hcard j)
  let baseWord (a : Bool × ↥(C 0)) := signedBinaryWord a.1 a.2.val
  let baseScore (s : Fin n → Bool) := finiteScoreMax (fun a => signedSum (baseWord a) s)
  let Rad (j : ℕ) := 2*(n : ℝ)*(1/2 : ℝ)^j
  let G (j : ℕ) := {z : Bool × ↥(C (j+1)) × ↥(C j) // traceWordDistance z.2.1.val z.2.2.val ≤ Rad j}
  have hfitPair (j : ℕ) (h : Θ) : traceWordDistance (rep (j+1) h).val (rep j h).val ≤ Rad j := by
    have he := (traceWordDistance_triangle (rep (j+1) h).val (truth h) (rep j h).val).trans
      (add_le_add (hfit (j+1) h) ((traceWordDistance_comm _ _).le.trans (hfit j h)))
    rw [pow_succ] at he
    unfold Rad
    linarith [show 0 ≤ (n : ℝ)*(1/2 : ℝ)^j by positivity]
  let choosePair (j : ℕ) (h : Θ × Bool) : G j := ⟨(h.2,rep (j+1) h.1,rep j h.1),hfitPair j h.1⟩
  letI (j : ℕ) : Nonempty (G j) := ⟨choosePair j (θ₀,false)⟩
  let stepWord (j : ℕ) (a : G j) (i : Fin n) :=
    signedBinaryWord a.val.1 a.val.2.1.val i-signedBinaryWord a.val.1 a.val.2.2.val i
  let stepScore (j : ℕ) (s : Fin n → Bool) := finiteScoreMax (fun a => signedSum (stepWord j a) s)
  have hBaseLog : Real.log (Fintype.card (Bool × ↥(C 0)) : ℝ) ≤ 65536*(d : ℝ) := by
    rw [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,Fintype.card_coe,
      Real.log_mul (by norm_num) (hcpos 0).ne']
    have he := hclog 0
    norm_num at he
    linarith
  have hBase : Q.expect baseScore ≤ 2*Real.sqrt ((65536*(d : ℝ))*(n : ℝ)) :=
    expected_signedSum_max_le baseWord (by positivity) (by positivity) hBaseLog (fun a => signedBinaryWord_square_le a.1 a.2.val)
  have hStepLog (j : ℕ) : Real.log (Fintype.card (G j) : ℝ) ≤ 65536*(d : ℝ)*((j : ℝ)+3)^2 := by
    have hc := Fintype.card_le_of_injective (fun a : G j => a.val) Subtype.val_injective
    have hl := Real.log_le_log (show 0 < (Fintype.card (G j) : ℝ) by exact_mod_cast Fintype.card_pos)
      (show (Fintype.card (G j) : ℝ) ≤ Fintype.card (Bool × ↥(C (j+1)) × ↥(C j)) by exact_mod_cast hc)
    apply hl.trans
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Fintype.card_coe,Fintype.card_coe,
      Real.log_mul (by norm_num) (mul_pos (hcpos _) (hcpos _)).ne', Real.log_mul (hcpos _).ne' (hcpos _).ne']
    have hJ : 1 ≤ ((j : ℝ)+3)^2 := by nlinarith [show 0 ≤ (j : ℝ) by positivity]
    have hg : 1 ≤ (d : ℝ)*((j : ℝ)+3)^2 := by simpa using mul_le_mul hd₁ hJ zero_le_one (by positivity : 0 ≤ (d : ℝ))
    have hJ' : ((j : ℝ)+2)^2 ≤ ((j : ℝ)+3)^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
    have hC₁ := hclog (j+1)
    have hC₂ := (hclog j).trans (mul_le_mul_of_nonneg_left hJ' (by positivity : 0 ≤ 8192*(d : ℝ)))
    push_cast at hC₁
    nlinarith only [hC₁,hC₂,hg,hlog₂]
  have hStep (j : ℕ) : Q.expect (stepScore j) ≤ 2*Real.sqrt ((65536*(d : ℝ)*((j : ℝ)+3)^2)*Rad j) :=
    expected_signedSum_max_le (stepWord j) (by unfold Rad; positivity) (by positivity) (hStepLog j)
      (fun a => (signedBinaryWord_sqDist a.val.1 a.val.2.1.val a.val.2.2.val).le.trans a.property)
  have hTerm : (n : ℝ)*(1/2 : ℝ)^n ≤ 1 := by
    have he : (n : ℝ) ≤ (2 : ℝ)^n := by exact_mod_cast n.lt_two_pow_self.le
    rw [one_div,inv_pow,← div_eq_mul_inv]
    exact (div_le_one₀ (by positivity)).mpr he
  have hpoint (s : Fin n → Bool) : finiteScoreMax (fun h : Θ×Bool => signedSum (signedBinaryWord h.2 (truth h.1)) s) ≤
      baseScore s + (∑ j : Fin n, stepScore j.val s)+1 := by
    apply finiteScoreMax_le
    intro h
    let value (j : ℕ) := signedSum (signedBinaryWord h.2 (rep j h.1).val) s
    have htail : signedSum (signedBinaryWord h.2 (truth h.1)) s ≤ value n + 1 := by
      have he := (signedBinaryWord_scoreDiff_le h.2 (truth h.1) (rep n h.1).val s).trans
        ((traceWordDistance_comm _ _).le.trans ((hfit n h.1).trans hTerm))
      linarith only [he]
    have hstep (j : ℕ) : value (j+1)-value j ≤ stepScore j s := by
      have he := le_finiteScoreMax (fun a => signedSum (stepWord j a) s) (choosePair j h)
      exact (signedSum_sub _ _ _).ge.trans he
    have hbase : value 0 ≤ baseScore s :=
      le_finiteScoreMax (fun a => signedSum (baseWord a) s) (h.2,rep 0 h.1)
    have htel : value n = value 0 + ∑ j : Fin n, (value (j.val+1)-value j.val) := by
      rw [Fin.sum_univ_eq_sum_range (fun j => value (j+1)-value j),Finset.sum_range_sub]
      ring
    have he := add_le_add hbase (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun j _ => hstep j.val))
    linarith only [htel,htail,he]
  have hE := Q.expect_mono hpoint
  simp only [Law.expect_add,Law.expect_const,Law.expect_sum] at hE
  have hsum : (∑ j : Fin n, Q.expect (stepScore j.val)) ≤
      2*Real.sqrt (131072*(d : ℝ)*(n : ℝ))*chainingGeometricConstant := by
    calc
      _ ≤ ∑ j : Fin n, 2*Real.sqrt ((65536*(d : ℝ)*((j.val : ℝ)+3)^2)*Rad j.val) := Finset.sum_le_sum (fun j _ => hStep j.val)
      _ = (2*Real.sqrt (131072*(d : ℝ)*(n : ℝ))) *
          ∑ j : Fin n, Real.sqrt (((j.val : ℝ)+3)^2 * (1/2 : ℝ)^j.val) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        have he : (65536*(d : ℝ)*((j.val : ℝ)+3)^2)*Rad j.val =
            (131072*(d : ℝ)*(n : ℝ))*(((j.val : ℝ)+3)^2*(1/2 : ℝ)^j.val) := by unfold Rad; ring
        rw [he,Real.sqrt_mul (by positivity)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (chaining_geometric_sum_le n) (by positivity)
  have hN : 1 ≤ Real.sqrt ((d : ℝ)*n) := by
    have he : 1 ≤ (d : ℝ)*n := by simpa using mul_le_mul hd₁ hn₁ zero_le_one (by positivity : 0 ≤ (d : ℝ))
    simpa using Real.sqrt_le_sqrt he
  have hFactor (v : ℝ) (hv : 0 ≤ v) : Real.sqrt (v*(d : ℝ)*(n : ℝ)) = Real.sqrt v * Real.sqrt ((d : ℝ)*n) := by
    rw [mul_assoc,Real.sqrt_mul hv]
  have hU := hE.trans (add_le_add (add_le_add hBase hsum) hN)
  rw [hFactor 65536 (by norm_num),hFactor 131072 (by norm_num)] at hU
  unfold finiteRademacherChainConstant
  nlinarith only [hU]

end LeanPapers.DirectSums.Risk
