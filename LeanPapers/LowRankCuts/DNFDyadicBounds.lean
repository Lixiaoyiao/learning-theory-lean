import LeanPapers.LowRankCuts.DNFGraphResource
import Mathlib.Data.Nat.Sqrt

/-! Elementary power-of-two estimates for the actual rational DNF schedules. -/

namespace LeanPapers.LowRankCuts

structure DyadicBound (q : ℚ) (d : ℕ) : Prop where
  nonneg : 0 ≤ q
  le : q ≤ (2:ℚ)^d

namespace DyadicBound

theorem weaken {q : ℚ} {a b : ℕ} (hq : DyadicBound q a) (hab : a ≤ b) : DyadicBound q b :=
  ⟨hq.nonneg, hq.le.trans (pow_le_pow_right₀ (by norm_num) hab)⟩

theorem of_le {q p : ℚ} {a : ℕ} (hq : 0 ≤ q) (hqp : q ≤ p) (hp : DyadicBound p a) : DyadicBound q a :=
  ⟨hq,hqp.trans hp.le⟩

theorem add {q p : ℚ} {a b : ℕ} (hq : DyadicBound q a) (hp : DyadicBound p b) :
    DyadicBound (q+p) (a+b+1) := by
  have ha := (hq.weaken (Nat.le_add_right a b)).le
  have hb := (hp.weaken (Nat.le_add_left b a)).le
  refine ⟨add_nonneg hq.nonneg hp.nonneg,?_⟩
  rw [pow_succ]
  linarith

theorem mul {q p : ℚ} {a b : ℕ} (hq : DyadicBound q a) (hp : DyadicBound p b) :
    DyadicBound (q*p) (a+b) :=
  ⟨mul_nonneg hq.nonneg hp.nonneg, by rw [pow_add]; exact mul_le_mul hq.le hp.le hp.nonneg (by positivity)⟩

theorem pow {q : ℚ} {a : ℕ} (hq : DyadicBound q a) (l : ℕ) : DyadicBound (q^l) (a*l) :=
  ⟨pow_nonneg hq.nonneg _, by rw [pow_mul]; exact pow_le_pow_left₀ hq.nonneg hq.le _⟩

theorem natural (n : ℕ) : DyadicBound (n:ℚ) n := by
  refine ⟨by positivity,?_⟩
  exact_mod_cast (Nat.le_of_lt (Nat.lt_two_pow_self (n := n)))

theorem basePow (n : ℕ) : DyadicBound ((2:ℚ)^n) n := ⟨by positivity,le_rfl⟩

theorem logCap {q : ℚ} (h : 0 ≤ q) : DyadicBound q (rationalDyadicLogCap q) := by
  refine ⟨h,?_⟩
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact rationalDyadicLogCap_pow q

theorem ceil_le {q : ℚ} {a : ℕ} (hq : DyadicBound q a) : ⌈q⌉₊ ≤ 2^a := by
  apply Nat.ceil_le.mpr
  push_cast
  exact hq.le

theorem logCap_le {q : ℚ} {a : ℕ} (hq : DyadicBound q a) : rationalDyadicLogCap q ≤ a+1 := by
  unfold rationalDyadicLogCap
  apply Nat.add_le_add_right
  rcases Nat.eq_zero_or_pos ⌈q⌉₊ with hn | hn
  · simp [hn]
  · apply Nat.le_of_lt_succ
    exact Nat.log_lt_of_lt_pow hn.ne' (hq.ceil_le.trans_lt (by
      rw [pow_succ]
      have hp : 0 < (2:ℕ)^a := by positivity
      omega))

end DyadicBound

def dnfWidthInputLog (s : ℕ) : ℕ := rationalDyadicLogCap ((s:ℚ)+1)

theorem rationalDNFWidthCutoff_le_log (s : ℕ) {γ : ℚ} (hγ : 0 < γ) :
    rationalDNFWidthCutoff s γ ≤ dnfWidthInputLog s+12*rationalDNFLogPrecision γ+1 := by
  have h₁ := DyadicBound.logCap (q := (s:ℚ)+1) (by positivity)
  have h₂ := (DyadicBound.logCap (q := 1/γ) (by positivity)).pow 12
  have h := h₁.mul h₂
  rw [div_pow,one_pow,← div_eq_mul_one_div] at h
  unfold rationalDNFWidthCutoff
  simpa only [dnfWidthInputLog,rationalDNFLogPrecision,Nat.mul_comm 12] using h.logCap_le

def dnfLinearScheduleFactor (r : ℕ) : ℕ :=
  1+12*r*(25+3^(r*12))+20 + r+1 +
    4*dnfGraphConjugate r*((dnfGraphDependentCoefficient r+1)+6*(dnfGraphDependentExponent r+1)+20)

theorem rationalDNFLinearSchedule_le (r : ℕ) (γ : ℚ) :
    let C := dnfLinearScheduleFactor r
    let L := rationalDNFLogPrecision γ
    rationalDNFDenseMass r γ ≤ C*L ∧ rationalDNFShortDegree r γ ≤ C*L ∧
      rationalDNFLongDegree r γ ≤ C*L ∧ rationalDNFShortWidth r γ ≤ C*L := by
  let L := rationalDNFLogPrecision γ
  let C := dnfLinearScheduleFactor r
  let A := 12*r
  let B := 24+3^(r*12)
  let P := dnfGraphDependentCoefficient r+1
  let Q := dnfGraphDependentExponent r+1
  let J := 4*dnfGraphConjugate r
  have hL : 1 ≤ L := by unfold L rationalDNFLogPrecision rationalDyadicLogCap; omega
  have h5 : 1+5*L ≤ 6*L := by omega
  have hm : rationalDNFDenseMass r γ ≤ A*L := by
    change 2*r*(1+5*L) ≤ 12*r*L
    calc
      _ ≤ (2*r)*(6*L) := Nat.mul_le_mul_left _ h5
      _ = _ := by ring
  have hA : A ≤ C := by
    unfold A C dnfLinearScheduleFactor
    have h := Nat.le_mul_of_pos_right (12*r) (show (0:ℕ) < 25+3^(r*12) by positivity)
    omega
  have hB : A*B+20 ≤ C := by
    have h : A*B ≤ A*(B+1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    have he : A*(B+1) = 12*r*(25+3^(r*12)) := by unfold A B; ring
    rw [he] at h
    unfold C dnfLinearScheduleFactor
    omega
  have hG : r+1+J*(P+6*Q+20) ≤ C := by unfold C dnfLinearScheduleFactor J P Q; omega
  have hLong : rationalDNFLongDegree r γ ≤ C*L := by
    change rationalDNFDenseMass r γ*B+20*L ≤ C*L
    calc
      _ ≤ (A*L)*B+20*L := Nat.add_le_add (Nat.mul_le_mul_right _ hm) le_rfl
      _ = (A*B+20)*L := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hB
  have hp : P ≤ P*L := by simpa using Nat.mul_le_mul_left P hL
  have hG1 : r+1 ≤ (r+1)*L := by simpa using Nat.mul_le_mul_left (r+1) hL
  refine ⟨hm.trans (Nat.mul_le_mul_right _ hA), ?_, hLong,?_⟩
  · exact (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega : 3^(r*12) ≤ B)) (le_refl (20*L))).trans hLong
  · change r+1+J*(P+Q*(1+5*L)+20*L) ≤ C*L
    calc
      _ ≤ (r+1)*L+J*(P*L+Q*(6*L)+20*L) := Nat.add_le_add hG1
        (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add hp (Nat.mul_le_mul_left _ h5)) le_rfl))
      _ = (r+1+J*(P+6*Q+20))*L := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hG

def dnfRadiusScale (s k : ℕ) (γ : ℚ) : ℕ :=
  rationalDNFLogPrecision γ + Nat.sqrt (k+dnfWidthInputLog s) + 1

def dnfResourceScale (n s k : ℕ) (γ : ℚ) : ℕ :=
  (dnfRadiusScale s k γ)^2 + rationalDyadicLogCap ((n:ℚ)+1)

theorem dnfResourceScale_le (n s k : ℕ) (γ : ℚ) :
    dnfResourceScale n s k γ ≤
      2*(rationalDNFLogPrecision γ)^2 + 4*(k+dnfWidthInputLog s+1) + rationalDyadicLogCap ((n:ℚ)+1) := by
  let L := rationalDNFLogPrecision γ
  let q := k+dnfWidthInputLog s
  let t := Nat.sqrt q
  have hs : t*t ≤ q := Nat.sqrt_le _
  have h₁ : (L+(t+1))^2 ≤ 2*L^2+2*(t+1)^2 := by nlinarith [sq_nonneg ((L:ℤ)-((t:ℤ)+1))]
  have h₂ : (t+1)^2 ≤ 2*(q+1) := by nlinarith [sq_nonneg ((t:ℤ)-1)]
  unfold dnfResourceScale dnfRadiusScale
  change (L+t+1)^2+_ ≤ 2*L^2+4*(q+1)+_
  rw [Nat.add_assoc]
  omega

end LeanPapers.LowRankCuts
