import Juntas.XorSearch

/-! Proposition 12. The explicit search samples at the paper's
dimensions. If recovery does not exceed one half, a length-d² LPN
challenge is distinguished with advantage at least 1/(40M). -/
noncomputable section
open Finset Real
open scoped Classical
namespace Juntas.XOR
open Decoding

def repeats (u : ℕ) := 1728*u
abbrev xorRows (u k : ℕ) := Fin (dimension u + k)
def rowBudget (u b m : ℕ) := repeats u * (m*b)
variable {u k m b : ℕ}

theorem fail_small (hu : 1 ≤ u) : failRate (population u) (repeats u) ≤ 1/100 := by
  have he : (2:ℝ)^(8*u)*2*100 ≤ exp (24*u) := by
    have h := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le (24*u)
    rw [← exp_nat_mul] at h
    push_cast at h
    rw [mul_one] at h
    refine le_trans (b := (2:ℝ)^(8*u)*2*2^7) (by gcongr; norm_num) ?_
    rw [← pow_succ,← pow_add]
    exact le_trans (pow_le_pow_right₀ (by norm_num) (by omega)) h
  rw [failRate,population,repeats,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_ofNat,
    show -(1728*(u:ℝ))/72 = -(24*(u:ℝ)) by ring,exp_neg]
  field_simp
  linarith

theorem enough_columns (u k : ℕ) : population u - k ≤ dimension u ^ 2 := by
  refine le_trans (Nat.sub_le _ _) ?_
  rw [population,dimension,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem proposition_12 [Nonempty (Weight (SupportIndex u) k)]
    (hu : 6 ≤ u) (hk : k ≤ 8*u) (hm : 0 < m) (hb : 0 < b)
    {T : (Fin m → Fin b → Example (Cube (SupportIndex u))) → ℝ} (ht : Test T)
    (hT : MatchGap (appropriate hu hk) T) :
    1/2 < recovery (D := xorRows u k) k (search (appropriate hu hk) (repeats u) ht)
      ∨ noticeable u (rowBudget u b m) := by
  have hr : 0 < repeats u := by
    have : 0 < u := by omega
    unfold repeats; positivity
  have hp : 0 < (rowBudget u b m:ℝ) := by unfold rowBudget; positivity
  obtain ⟨F,hF,hg⟩ := average_search (appropriate hu hk) ht hT
    (D := xorRows u k) (d := dimension u) (Fintype.card_fin _)
    (by rw [Fintype.card_fin]; exact enough_columns _ _) hm hb hr
  rw [Fintype.card_fin] at hg
  let x := lpnGap (binaryNoise (rate u) (rate_positive u).le (rate_bound u) _) F
  by_cases hx : 1/(40*(rowBudget u b m:ℝ)) ≤ |x|
  · exact Or.inr ⟨F,hF,hx⟩
  have hh := (abs_lt.mp (lt_of_not_ge hx)).1
  rw [← neg_div] at hh
  have hy : -(1/40) < x*(rowBudget u b m:ℝ) := by
    linarith only [(div_lt_iff₀ (by positivity)).mp hh]
  unfold rowBudget x at hy
  left
  linarith only [hg,hy,fail_small (by omega : 1 ≤ u),rank_small (dimension_big (by omega : 2 ≤ u))]

end Juntas.XOR
