import LeanPapers.LowRankCuts.FairWordSampling

/-! A finite Bernoulli sampler using only independent fair bits. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators
open LeanPapers.DirectSums.Risk (Law)

def fairBernoulliTrial (w a b : ℕ) (x : BinaryWord w) : Option Bool :=
  let v := binaryValue w x
  if v < b then some (decide (v < a)) else none

def firstBernoulliTrial {X : Type*} (trial : X → Option Bool) :
    (m : ℕ) → Samples X m → Option Bool
  | 0, _ => none
  | m + 1, words => (trial words.1).orElse (fun _ => firstBernoulliTrial trial m words.2)

def fairNatBernoulli (w a b m : ℕ) (words : Samples (BinaryWord w) m) : Option Bool :=
  firstBernoulliTrial (fairBernoulliTrial w a b) m words

noncomputable def fairBernoulliTapeLaw (w m : ℕ) : Law (Samples (BinaryWord w) m) :=
  sampleLaw (fairWordLaw w) m

def fairBernoulliInputBits (w m : ℕ) : ℕ := m * w

theorem lawExpect_prod_iterated {X Y : Type*} [Fintype X] [Fintype Y] (p : Law X) (q : Law Y)
    (f : X × Y → ℝ) :
    (p.prod q).expect f = p.expect (fun x => q.expect (fun y => f (x, y))) := by
  simp only [Law.expect, Law.prod, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

private theorem fairBernoulliTrial_expect (w a b : ℕ) (hab : a ≤ b) (hb : b ≤ 2 ^ w) (u v z : ℝ) :
    (fairWordLaw w).expect (fun x => match fairBernoulliTrial w a b x with
      | some true => u | some false => v | none => z) =
    z + ((b : ℝ) / 2 ^ w) * (v - z) + ((a : ℝ) / 2 ^ w) * (u - v) := by
  classical
  let hit (c : ℕ) := indicator (fun x : BinaryWord w => binaryValue w x < c)
  have he (x : BinaryWord w) :
      (match fairBernoulliTrial w a b x with | some true => u | some false => v | none => z) =
      z + hit b x * (v - z) + hit a x * (u - v) := by
    by_cases h₁ : binaryValue w x < b
    · by_cases h₂ : binaryValue w x < a <;> simp [fairBernoulliTrial, hit, indicator, h₁, h₂]
    · have h₂ : ¬ binaryValue w x < a := fun h => h₁ (h.trans_le hab)
      simp [fairBernoulliTrial, hit, indicator, h₁, h₂]
  simp_rw [he]
  have hs (c : ℕ) (hc : c ≤ 2 ^ w) (v : ℝ) :
      (fairWordLaw w).expect (fun x => hit c x * v) = ((c : ℝ) / 2 ^ w) * v := by
    rw [← fairWordLaw_expect_lt w c hc]
    simp only [Law.expect, hit, Finset.sum_mul, mul_assoc]
  simp only [Law.expect, mul_add, Finset.sum_add_distrib]
  change (fairWordLaw w).expect (fun _ => z) + (fairWordLaw w).expect (fun x => hit b x * (v - z)) +
    (fairWordLaw w).expect (fun x => hit a x * (u - v)) = _
  rw [Law.expect_const, hs b hb, hs a (hab.trans hb)]

/-- The cap returns failure with the indicated geometric mass.
On success the output has the exact rational Bernoulli law. -/
theorem fairNatBernoulli_expect (w a b m : ℕ) (hab : a ≤ b) (hb : b ≤ 2 ^ w) (hbpos : 0 < b)
    (g : Option Bool → ℝ) :
    let ρ : ℝ := 1 - (b : ℝ) / 2 ^ w
    let q : ℝ := (a : ℝ) / b
    (fairBernoulliTapeLaw w m).expect (fun words => g (fairNatBernoulli w a b m words)) =
      ρ ^ m * g none + (1 - ρ ^ m) * (q * g (some true) + (1 - q) * g (some false)) := by
  dsimp only
  induction m with
  | zero =>
    change (Law.point PUnit.unit).expect (fun _ => g none) = _
    simp
  | succ m ih =>
    let p := fairWordLaw w
    let t := fairBernoulliTapeLaw w m
    let z := t.expect (fun words => g (fairNatBernoulli w a b m words))
    change (p.prod t).expect (fun words =>
      g ((fairBernoulliTrial w a b words.1).orElse (fun _ => fairNatBernoulli w a b m words.2))) = _
    rw [lawExpect_prod_iterated]
    have hx (x : BinaryWord w) :
        t.expect (fun y => g ((fairBernoulliTrial w a b x).orElse
          (fun _ => fairNatBernoulli w a b m y))) =
        (match fairBernoulliTrial w a b x with
        | some true => g (some true)
        | some false => g (some false)
        | none => z) := by
      cases h : fairBernoulliTrial w a b x with
      | none => rfl
      | some bit => cases bit <;> simp [Option.orElse]
    simp_rw [hx]
    rw [fairBernoulliTrial_expect w a b hab hb]
    have hf : (b : ℝ) / 2 ^ w * ((a : ℝ) / b) = (a : ℝ) / 2 ^ w := by
      have hbp : (b : ℝ) ≠ 0 := by exact_mod_cast hbpos.ne'
      field_simp
    unfold z
    rw [ih, ← hf, pow_succ]
    ring

def fairRationalBernoulli (q : ℚ) (m : ℕ) (words : Samples (BinaryWord (unsignedBits q.den)) m) :
    Option Bool :=
  fairNatBernoulli (unsignedBits q.den) q.num.natAbs q.den m words

private theorem pos_rat_num_cast (q : ℚ) (hq : 0 ≤ q) :
    (q.num.natAbs : ℝ) / (q.den : ℝ) = q := by
  have hn : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg hn]
  exact (Rat.cast_def q).symm

theorem fairRationalBernoulli_expect (q : ℚ) (hq : 0 ≤ q) (hq' : q ≤ 1) (m : ℕ) (g : Option Bool → ℝ) :
    let ρ : ℝ := 1 - (q.den : ℝ) / 2 ^ unsignedBits q.den
    (fairBernoulliTapeLaw (unsignedBits q.den) m).expect
      (fun words => g (fairRationalBernoulli q m words)) =
      ρ ^ m * g none + (1 - ρ ^ m) * ((q : ℝ) * g (some true) + (1 - (q : ℝ)) * g (some false)) := by
  have hcast := pos_rat_num_cast q hq
  have hq₁ : (q : ℝ) ≤ 1 := by exact_mod_cast hq'
  have hden : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hnum : q.num.natAbs ≤ q.den := by
    apply (Nat.cast_le (α := ℝ)).mp
    apply (div_le_one hden).mp
    rw [hcast]
    exact hq₁
  simpa only [fairRationalBernoulli, hcast] using
    fairNatBernoulli_expect (unsignedBits q.den) q.num.natAbs q.den m hnum
      (unsignedBits_spec q.den).le q.den_pos g

theorem fairRationalBernoulli_fail (q : ℚ) (hq : 0 ≤ q) (hq' : q ≤ 1) (m : ℕ) :
    (fairBernoulliTapeLaw (unsignedBits q.den) m).expect
      (indicator (fun words => fairRationalBernoulli q m words = none)) ≤ (1 / 2 : ℝ) ^ m := by
  classical
  have h := fairRationalBernoulli_expect q hq hq' m (indicator (fun out => out = none))
  simp only [indicator, Option.some_ne_none, if_false, if_true, mul_zero,
    add_zero, mul_one] at h
  unfold indicator
  rw [h]
  have hb : 2 ^ unsignedBits q.den ≤ 2 * q.den := by
    rw [unsignedBits, pow_succ, mul_comm 2 q.den]
    exact Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 q.den_ne_zero)
  have hb' : (2 : ℝ) ^ unsignedBits q.den ≤ 2 * q.den := by exact_mod_cast hb
  have hd : (q.den : ℝ) ≤ 2 ^ unsignedBits q.den := by exact_mod_cast (unsignedBits_spec q.den).le
  have hp : 0 < (2 : ℝ) ^ unsignedBits q.den := by positivity
  have hnonneg : 0 ≤ 1 - (q.den : ℝ) / 2 ^ unsignedBits q.den :=
    sub_nonneg.mpr ((div_le_one hp).mpr hd)
  have hhalf : (1 / 2 : ℝ) ≤ (q.den : ℝ) / 2 ^ unsignedBits q.den := by
    apply (le_div_iff₀ hp).mpr
    linarith
  exact pow_le_pow_left₀ hnonneg (by linarith) m

end LeanPapers.LowRankCuts


