import Juntas.XorPublic
import Juntas.FairBook

/-! The independent noise-correction coin of Proposition 12 has a
short rational representation even when k grows. -/
noncomputable section
namespace Juntas.XOR
variable {p η : ℝ} {a b k : ℕ} (h : Valid p η k)

def tickets (a b k : ℕ) := 2 * 2^b * (2^a-2)^k
def wins (a b k : ℕ) : ℤ :=
  2*(2^a)^k - 2^b*((2^a)^k-(2^a-2)^k)

theorem tickets_pos (ha : 2 < 2^a) : 0 < tickets a b k := by
  have := Nat.sub_pos_of_lt ha
  unfold tickets
  positivity

theorem ticket_budget (a b k : ℕ) : tickets a b k ≤ 2^(1+b+a*k) := by
  rw [tickets,pow_add,pow_add,pow_one,pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _)

include h in
theorem ticket_eq (ha : 2 < 2^a) (hp : p = 1/2^a) (he : η = 1/2^b) :
    extra p η k * tickets a b k = (wins a b k:ℝ) := by
  have hx := h.adjustment
  have hc : (1-2*p)^k = ((2:ℝ)^a-2)^k / (2^a)^k := by
    rw [← div_pow]
    congr 1
    rw [hp]
    field_simp
  rw [hc,he,div_mul_eq_mul_div,div_eq_iff (by positivity)] at hx
  have hy := congrArg (fun x : ℝ => x*2^b) hx
  dsimp only at hy
  rw [tickets,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_sub ha.le]
  unfold wins
  push_cast
  rw [he]
  have hz : (1-2*(1/(2:ℝ)^b)) * (2^a)^k * 2^b = (2^b-2)*(2^a)^k := by
    field_simp
  rw [hz] at hy
  linarith only [hy]

theorem coin_grid {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) {D : ℕ} (hD : 0 < D)
    {z : ℤ} (he : θ * D = z) : Grid D (coin θ h₀ h₁) := by
  intro t
  have hh : ∃ n : ℤ, (coin θ h₀ h₁).w t * D = n := by
    cases t
    · exact ⟨D-z,by simp only [coin,Bool.false_eq_true,if_false,Int.cast_sub,Int.cast_natCast]
                    rw [sub_mul,one_mul,he]⟩
    exact ⟨z,he⟩
  obtain ⟨n,hn⟩ := hh
  have hp : (0:ℝ) ≤ n := hn ▸ mul_nonneg ((coin θ h₀ h₁).nonneg t) (Nat.cast_nonneg D)
  refine ⟨n.natAbs,?_⟩
  rw [eq_div_iff (by positivity),Nat.cast_natAbs,Int.cast_abs,abs_of_nonneg hp,hn]

abbrev ExtraBook (h : Valid p η k) (a b : ℕ) :=
  Sampling.Book (coin (extra p η k) h.extra_pos h.extra_le) (1+b+a*k)

theorem extra_book (ha : 2 < 2^a) (hp : p = 1/2^a) (he : η = 1/2^b) :
    Nonempty (ExtraBook h a b) :=
  Sampling.book false (coin_grid _ _ (tickets_pos ha) (ticket_eq h ha hp he))
    (tickets_pos ha) (ticket_budget _ _ _)

end Juntas.XOR
