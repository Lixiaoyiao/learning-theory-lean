import Juntas.BinaryReduction
import Juntas.Polynomial
import Juntas.LogScales

/-! Fixed polynomial exponents. The polynomial-time passive reduction
needs no lower bound on how quickly the number of relevant bits grows. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas.Trade

def constantScale (a : ℕ) (_ : ℕ) := (a:ℝ)
def restrictedSize (r : ℕ → ℕ) (N : ℕ) := min (r (N^2)) (Nat.log 2 (N^2))
def along (f : ℕ → ℕ) (N : ℕ) := f (N^2)

variable {r L M Q T : ℕ → ℕ} {a : ℕ}

theorem slow_sequence (h : Tendsto r atTop atTop) (ha : 1 ≤ a) :
    Sequence (restrictedSize r) (constantScale a) := by
  refine ⟨min_grows (h.comp squares_tend) (log2_tends.comp squares_tend),?_,
    Eventually.of_forall (fun _ => by unfold constantScale; exact_mod_cast ha)⟩
  filter_upwards [squares_tend.eventually (eventually_ge_atTop 1)] with N hn
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_right _ _)).trans
    (Nat.pow_log_le_self _ (by omega))

theorem poly_cap (h : ∀ᶠ n in atTop, M n ≤ n^a) :
    ∀ᶠ N in atTop, (along M N:ℝ) ≤ ((N^2:ℕ):ℝ)^constantScale a N := by
  filter_upwards [squares_tend.eventually h] with N hn
  rw [constantScale,Real.rpow_natCast]
  exact_mod_cast hn

theorem poly_time {s : ℕ → ℝ} (h : Sequence r s) (ht : Poly T) :
    Fast (learnerScale r s) (along T) := by
  obtain ⟨p,hp⟩ := ht
  exact (h.polynomial p).mono (squares_tend.eventually hp)

theorem polynomial_cost (h : Sequence r (constantScale a))
    (hm : Poly M) (ht : Poly T) (p : ℕ) :
    Poly (fun N => measure N (blocks (r N) (constantScale a N))
      (along M N) 0 (along T N)^p) := by
  have hb : Poly (fun N => 2^blocks (r N) (constantScale a N)) :=
    Poly.index.mono (h.fits.mono fun _ hn => hn.preprocessing)
  have hb' := hb.mono (g := fun N => blocks (r N) (constantScale a N))
    (Eventually.of_forall fun _ => Nat.lt_two_pow_self.le)
  have hM := hm.comp (Poly.bound 2) squares_tend
  have hT := ht.comp (Poly.bound 2) squares_tend
  have he := ((hM.add (Poly.const (checkCount 0))).add (Poly.const 2000)).mul hb'
  exact (((((Poly.index.add hb).add he).add hT).add (Poly.const 1)).mul (Poly.const (2^0))).pow p

def PolynomialConsequence (r M T : ℕ → ℕ) (a : ℕ) :=
  let R := restrictedSize r
  let s := constantScale a
  Consequence R s (along M) (fun _ => 0) (along T)
    (fun N => (along M N+400)*blocks (R N) (s N)) ∧
  ∀ p : ℕ, Poly (fun N => measure N (blocks (R N) (s N)) (along M N) 0 (along T N)^p)

theorem polynomial_transfer {P : ∀ n, PAC.Concept n} (hr : Tendsto r atTop atTop)
    (ha : 1 ≤ a) (ht : ∀ᶠ n in atTop, T n ≤ n^a) (hm : ∀ᶠ n in atTop, M n ≤ T n)
    (hp : ∀ᶠ n in atTop, PAC.disjoint n (min (r n) (Nat.log 2 n)) ≤ P n)
    (hl : ∀ᶠ n in atTop, PAC.Passive (P n) (M n)) :
    PolynomialConsequence r M T a := by
  have h := slow_sequence hr ha
  have hT : Poly T := ⟨a,ht⟩
  have hc := poly_cap (M := M) (a := a) ((hm.and ht).mono fun _ h => h.1.trans h.2)
  exact ⟨passive_4 (P := fun N => P (N^2)) h (poly_time h hT) (squares_tend.eventually hm)
    hc (squares_tend.eventually hp) (squares_tend.eventually hl),
    polynomial_cost h (hT.mono hm) hT⟩

theorem mq_cost {s : ℕ → ℝ} (hs : ∀ᶠ N in atTop, s N = a) (ha : 1 ≤ a)
    (hq : Little (fun N => (Q N:ℝ)) (fun N => (r N:ℝ)*log ((N^2:ℕ):ℝ))) :
    Little (fun N => (Q N:ℝ)) (learnerScale r s) := by
  have hh : 0 < (a:ℝ) := by exact_mod_cast ha
  refine hq.rescale hh ?_
  filter_upwards [hs,eventually_ge_atTop 1] with N hn hp
  rw [learnerScale,hn,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (log_nonneg (by exact_mod_cast one_le_pow₀ (n := 2) hp))
  rw [mul_comm]
  exact (div_le_iff₀ hh).mp (le_max_right _ _)

end Juntas.Trade
