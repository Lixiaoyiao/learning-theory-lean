import Juntas.XorJoint
import Juntas.PolyTransfer

/-! Both runtime conclusions of Proposition 12. The weak version
of P only concerns polynomial time and inverse-polynomial gaps. -/
noncomputable section
open Filter
open scoped Topology
namespace Juntas.XOR
open Decoding Trade Resource
variable {R M T : ℕ → ℕ} {v : ℕ → ℝ} {a : ℕ} {C : BinaryModel}
    {A : PassiveFamily M} {G : Model (fun u => Planted u (sparsity R v u))}
    {P₀ : ∀ N : ℕ, PAC.Concept (N^2)}

structure Reduction (C : BinaryModel) (R M T : ℕ → ℕ) (v : ℕ → ℝ)
    (A : PassiveFamily M) (G : Model (fun u => Planted u (sparsity R v u))) where
  F : ∀ u, RowInput u
  B : ∀ u, Planted u (sparsity R v u)
  coupled : ∀ᶠ u in atTop,
    Implements (A (population u)) (R (population u)) (v (population u)) (F u) (B u)
  binary_cost : C.PolynomialIn F (work R M T v)
  recovery_cost : G.PolynomialIn B (work R M T v)

def Exact (R : ℕ → ℕ) (v : ℕ → ℝ) (B : ∀ u, Planted u (sparsity R v u)) :=
  ∀ᶠ u in atTop, WinsAt u (sparsity R v u) (B u)

theorem alternative (V : Reduction C R M T v A G)
    (h : Sequence R v) (hm : Fast (learnerScale R v) M)
    (hc : ∀ᶠ N in atTop, (M N:ℝ) ≤ ((N^2:ℕ):ℝ)^(v N))
    (hp : ∀ᶠ N in atTop, PAC.disjoint (N^2) (R N) ≤ P₀ N)
    (ha : ∀ᶠ N in atTop, passiveGood (A N) (P₀ N)) :
    ∀ᶠ u in atTop, (∀ B, Test (V.F u B)) ∧
      (WinsAt u (sparsity R v u) (V.B u) ∨
        1/(40*total R M v u) ≤ |Hardware.score u (V.F u)|) := by
  filter_upwards [V.coupled,eventually_ge_atTop 6,pop_grows.eventually h.fits,
    pop_grows.eventually (Sequence.sample_ok hc hm),pop_grows.eventually hp,
    pop_grows.eventually ha] with u hu h₁ h₂ h₃ h₄ h₅
  exact hu.valid ⟨h₁,h₂⟩ h₃ h₄ h₅

theorem reads_pos (u : ℕ) (hu : 6 ≤ u) : 0 < total R M v u := by
  have hb : 0 < blocks (R (population u)) (v (population u)) := by
    have := odd (R (population u)) (v (population u)); omega
  unfold total reads rowBudget repeats
  have : 0 < u := by omega
  positivity

theorem recover_if (V : Reduction C R M T v A G)
    (h : Sequence R v) (hm : Fast (learnerScale R v) M)
    (hc : ∀ᶠ N in atTop, (M N:ℝ) ≤ ((N^2:ℕ):ℝ)^(v N))
    (hp : ∀ᶠ N in atTop, PAC.disjoint (N^2) (R N) ≤ P₀ N)
    (ha : ∀ᶠ N in atTop, passiveGood (A N) (P₀ N))
    {D : ℕ → ℕ} (hd : ∀ᶠ u in atTop, 40*total R M v u ≤ D u)
    (hs : (∀ᶠ u in atTop, ∀ B, Test (V.F u B)) →
      ∀ᶠ u in atTop, |Hardware.score u (V.F u)| < 1/(D u:ℝ)) :
    Exact R v V.B := by
  have hx := alternative V h hm hc hp ha
  filter_upwards [eventually_ge_atTop 6,hx,hd,hs (hx.mono fun _ hh => hh.1)] with u hu he h₁ h₂
  rcases he.2 with hl|hl
  · exact hl
  have h₀ : 0 < (total R M v u:ℝ) := by exact_mod_cast reads_pos u hu
  have ht : 40*(total R M v u:ℝ) ≤ D u := by exact_mod_cast h₁
  exact (not_lt_of_ge ((one_div_le_one_div_of_le (by positivity) ht).trans hl) h₂).elim

theorem conditional_12 (V : Reduction C R M T v A G)
    (hP : Decoding.P C) (h : Sequence R v) (ht : Fast (learnerScale R v) T)
    (hm : ∀ᶠ N in atTop, M N ≤ T N)
    (hc : ∀ᶠ N in atTop, (M N:ℝ) ≤ ((N^2:ℕ):ℝ)^(v N))
    (hp : ∀ᶠ N in atTop, PAC.disjoint (N^2) (R N) ≤ P₀ N)
    (ha : ∀ᶠ N in atTop, passiveGood (A N) (P₀ N)) :
    Exact R v V.B ∧ G.BelowScale V.B (fun u => scale u (sparsity R v u)) := by
  have hw := fast_work h ht hm
  have hh := V.binary_cost.cap (fun p => rate_cap (regime h) (hw p))
  exact ⟨recover_if V h (ht.mono hm) hc hp ha (price_cap (regime h) (fast_rows h ht hm))
    (hP _ hh),V.recovery_cost.fast (fun p => rate_fast (hw p))⟩

def PolyP (C : BinaryModel) :=
  ∀ F, C.PolynomialIn F dimension → (∀ᶠ u in atTop, ∀ B, Test (F u B)) →
    ∀ b : ℕ, ∀ᶠ u in atTop, |Hardware.score u (F u)| < 1/((dimension u:ℝ)^b)

theorem power_cap {Y : ℕ → ℕ} (h : Poly Y) :
    ∃ p : ℕ, ∀ᶠ u in atTop, Y (population u) ≤ dimension u ^ p := by
  obtain ⟨p,hp⟩ := h
  refine ⟨2*p,?_⟩
  filter_upwards [pop_grows.eventually hp] with u hu
  rw [pow_mul]
  exact hu.trans (Nat.pow_le_pow_left (by simpa using enough_columns u 0) _)

theorem lift_poly {X : ℕ → Type} {G : Model X} {B : ∀ i, X i} {Y : ℕ → ℕ}
    (h : Poly Y) (he : G.PolynomialIn B (Y ∘ population)) : G.PolynomialIn B dimension := by
  obtain ⟨b,hb⟩ := power_cap h
  obtain ⟨p,hp⟩ := he
  refine ⟨b*p,hp.mono ?_⟩
  filter_upwards [hb] with u hu
  rw [pow_mul]
  exact Nat.pow_le_pow_left hu _

theorem polynomial_12 {G : Model (fun u => Planted u (sparsity R (constantScale a) u))}
    {A : PassiveFamily (along M)}
    (V : Reduction C R (along M) (along T) (constantScale a) A G)
    (hP : PolyP C) (h : Sequence R (constantScale a))
    (ht : ∀ᶠ n in atTop, T n ≤ n^a) (hm : ∀ᶠ n in atTop, M n ≤ T n)
    (hp : ∀ᶠ N in atTop, PAC.disjoint (N^2) (R N) ≤ P₀ N)
    (ha : ∀ᶠ N in atTop, passiveGood (A N) (P₀ N)) :
    Exact R (constantScale a) V.B ∧ G.PolynomialIn V.B dimension := by
  have hT : Poly T := ⟨a,ht⟩
  let Y := Trade.size R (constantScale a) (along M) (fun _ => 0) (along T)
  have hY : Poly Y := by simpa only [pow_one] using polynomial_cost h (hT.mono hm) hT 1
  have hc := poly_cap (M := M) (a := a) ((hm.and ht).mono fun _ hh => hh.1.trans hh.2)
  have ht' := ((Poly.const 40).mul (((Poly.const 1728).mul Poly.index).mul hY))
  obtain ⟨b,hb⟩ := power_cap ht'
  have he : C.PolynomialIn V.F dimension := lift_poly hY V.binary_cost
  refine ⟨recover_if V h (poly_time h (hT.mono hm)) hc hp ha (D := fun u => dimension u ^ b)
    ?_ ?_,lift_poly hY V.recovery_cost⟩
  · filter_upwards [hb] with u hu
    exact (Nat.mul_le_mul_left _ (total_bound (T := along T) _)).trans hu
  intro hv
  simpa only [Nat.cast_pow] using hP V.F he hv b

end Juntas.XOR
