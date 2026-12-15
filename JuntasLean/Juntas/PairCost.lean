import Juntas.Vanishing
import Juntas.LogPower

/-! The actual number of observed points in the thinned experiment
has exponent O(r^(1+α)). For iid pairs fewer observations suffice. -/
noncomputable section
open Real
namespace Juntas.Pairing

def digits (α : ℝ) (r : ℕ) := ⌊(r:ℝ)^α⌋₊
def degreeBudget (r b : ℕ) := (2*(b+1)+1)*r+12
def pointCount (n r b : ℕ) :=
  let M := pairCount r (pairedCount r b)
  M*(spacing n M+2)

variable {r b n : ℕ} {α : ℝ}

theorem count_bound (r b : ℕ) :
    pairCount r (pairedCount r b) ≤ 2^(degreeBudget r b+1) := by
  have ht : tableCount r ≤ 2^(2*r+2) := by
    have hh : r+2 ≤ 2^(r+1) := Nat.lt_two_pow_self
    unfold tableCount draws
    rw [← two_mul,← mul_assoc,← pow_succ',show 2*r+2 = r+1+(r+1) by omega,pow_add (2:ℕ) (r+1) (r+1)]
    exact Nat.mul_le_mul_left _ hh
  have he : 2*r+2 ≤ degreeBudget r b := by unfold degreeBudget; nlinarith
  change 2^degreeBudget r b + tableCount r ≤ _
  rw [pow_succ,mul_two]
  exact Nat.add_le_add le_rfl (ht.trans (Nat.pow_le_pow_right (by decide) he))

theorem points_power (hn : n ≤ 2^(r+1)) :
    pointCount n r b ≤ 2^(2*degreeBudget r b+r+8) := by
  let M := pairCount r (pairedCount r b)
  let Z := 2^(degreeBudget r b+1)
  have hm : M ≤ Z := count_bound _ _
  have hj : spacing n M ≤ 30*n*M :=
    Nat.clog_le_of_le_pow (show 30*n*M ≤ 2^(30*n*M) from Nat.lt_two_pow_self.le)
  have hl : 30*n*M ≤ 30*2^(r+1)*Z := Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) hm
  have hp : 0 < 2^(r+1)*Z := by unfold Z; positivity
  have hs : spacing n M+2 ≤ 2^5 * 2^(r+1)*Z := by
    rw [mul_assoc 30 (2^(r+1)) Z] at hl
    rw [mul_assoc (2^5)]
    omega
  refine le_trans (Nat.mul_le_mul hm hs) ?_
  unfold Z
  rw [← pow_add,← pow_add,← pow_add]
  exact le_of_eq (by congr 1; omega)

theorem digits_positive (hr : 1 ≤ r) (ha : 0 ≤ α) : 1 ≤ digits α r :=
  Nat.le_floor (by rw [Nat.cast_one]; exact one_le_rpow (by exact_mod_cast hr) ha)

theorem points_bound (hn : n ≤ 2^(r+1)) (hr : 1 ≤ r) (ha : 0 ≤ α) :
    (pointCount n r (digits α r):ℝ) ≤ (2:ℝ)^(43*(r:ℝ)^(1+α)) := by
  let b := digits α r
  have hp : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hu : (b:ℝ) ≤ (r:ℝ)^α := Nat.floor_le (by positivity)
  have h₀ := one_le_rpow hp ha
  have he : (pointCount n r b:ℝ) ≤ 2^(2*degreeBudget r b+r+8) := by
    exact_mod_cast points_power (b := b) hn
  refine he.trans ?_
  rw [← Real.rpow_natCast]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  rw [degreeBudget,Real.rpow_add (by linarith : (0:ℝ)<r),Real.rpow_one]
  push_cast
  nlinarith

theorem paired_upper {ι : Type} [Fintype ι] [DecidableEq ι]
    {f : Cube ι → Bool} (hf : IsJunta f r) (ha : 0 < α) (hr : 1 ≤ r)
    (hn : Fintype.card ι ≤ 2^(r+1)) :
    let b := digits α r
    let m := pairedCount r b
    let ρ := (1:ℝ)/2^b
    let M := pairCount r m
    let j := spacing (Fintype.card ι) M
    (pointCount (Fintype.card ι) r b:ℝ) ≤ (2:ℝ)^(43*(r:ℝ)^(1+α)) ∧
      ∃ (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1),
      (5/6 ≤ ((pairLaw ρ h₀ h₁ ι).iid M).prob
         (fun z => learnPairTape ρ r m z (pairLabels f z) = f)) ∧
      (2/3 ≤ (trajectory (noiseStep h₀ h₁) j M (Law.uniform (Cube ι))).prob
         (fun z => learnPairTape ρ r m z (pairLabels f z) = f)) :=
  ⟨points_bound hn hr ha.le,vanishing_correlation hf (digits_positive hr ha.le) hn⟩

end Juntas.Pairing
