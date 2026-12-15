import DT.Exact
import DT.Width
import DT.Seed
import DT.Influence

/-! Theorem 7, finite combinatorial version. All external inputs are finite
codes, graphs and scalar budgets. In particular no decision tree, cover
decoder, seed, interpolation plan or lower bound on solution complexity is
assumed here. This statement makes no running-time or asymptotic claim. -/
namespace DT
open Finset
open scoped Classical
variable {p : Sizes} {d : Scheme p}

/-- Two encoders, independent of the truth of the original predicates.
A data word extends any Boolean string. The second table stores arbitrary
first-table vectors at designated objects. -/
structure Codebook (d : Scheme p) where
  write : Cube p.Var → p.Edge → p.Value
  readback : ∀ y i, d.bit i (write y (d.loc i)) = y i
  code : ∀ y v s, s ⊆ d.graph.star v → s.card = 60 →
    ∀ e ∈ d.graph.star v, write y e = d.interpolate v s (write y) e
  pack : (p.Edge → p.Value) → p.Row
  valid : ∀ a x, d.valid x (pack a x)
  agree : ∀ a, d.coherent univ (pack a)
  store : ∀ a e, d.unpack e (pack a (d.home e)) = a e

theorem Codebook.global (c : Codebook d) {y : Cube p.Var} (sol : d.Solves y) :
    d.Legal univ ⟨c.pack (c.write y), univ, c.write y⟩ where
  code x _ := c.valid _ x
  agree := c.agree _
  stored e _ := ⟨mem_univ _, (c.store _ e).symm⟩
  close v s sub sz _ e he := ⟨mem_univ _,c.code y v s sub sz e he⟩
  check a _ := by
    change d.test a (d.reads (c.write y))
    rw [show d.reads (c.write y) = y from funext (c.readback y)]
    exact sol a

namespace Layout
variable (u : Layout d)

/-- Scalar inequalities for a particular finite instance. -/
structure Budget (b : Bounds) : Prop where
  pos : 0 < p.positions
  alphabet : 2*d.L < p.alphabet
  scale : 3 ≤ p.P*b.j
  width : (u.width + 3)*p.alphabet^11 ≤ 4*p.P
  patterns : 8 * Fintype.card d.Pattern ≤ 2^u.flags
  leaves : u.leafBudget u.width ≤ 2^(4*p.P)
  input : 3 * (u.B + u.w) ≤ 4*p.alphabet^3

variable (r : u.Records)

/-- The observable result of path, cover and candidate recovery. -/
def Recovered (b : Bounds) (t : Tree u.Bit Bool) : Prop :=
  ∃ x, t.eval x = false ∧ (t.path x).card ≤ Nat.clog 2 t.leaves + 3 ∧
    let m := (u.encoding r).markers t x
    Covers d.hit m ∧ m.card ≤ 5*p.P*b.j ∧
    ∃ (a s : Finset p.Obj) (decoder : d.Decoder a s (d.menu m) b),
      d.GoodSeed b a s (d.menu m) ∧
      ∃ μ ∈ d.answers s (d.menu m), d.Solves (decoder.candidate μ)

theorem Recovered.solution {u : Layout d} {r : u.Records} {b} {t}
    (h : u.Recovered r b t) : ∃ y, d.Solves y := by
  obtain ⟨_,_,_,_,_,_,_,dec,_,μ,_,sol⟩ := h
  exact ⟨dec.candidate μ,sol⟩

/-- The target is the explicit disjunction of the encoded forbidden patterns. -/
structure FiniteReduction (b : Bounds) : Prop where
  dimension : Fintype.card u.Bit ≤ 4*p.P*p.alphabet^4
  width : ∀ e, (u.term r e).dom.card ≤ u.width
  precision : (u.width+3)*p.alphabet^11 ≤ 4*p.P
  mass : 8 * ones (u.encoding r).target ≤ Fintype.card (Cube u.Bit)
  exactTree : ∀ y, d.Solves y →
    ∃ t : Tree u.Bit Bool, t.leaves ≤ 2^(4*p.P) ∧ ∀ x, t.eval x = (u.encoding r).target x
  restrictions : ∀ y, d.Solves y → ∀ fixed bits,
    let f := restrict (u.encoding r).target fixed bits
    (∑ i, influence f i) ≤ 2 * minority f * logTwo ((2:ℝ)^(4*p.P) / minority f)
  pathInequality : ∀ (t : Tree u.Bit Bool) (τ : ℕ),
    (∀ s, Covers d.hit s → τ ≤ s.card) →
    Fintype.card (Cube u.Bit) * 2^τ ≤
      (ones (u.encoding r).target + (1+2^u.width)*errors (u.encoding r).target t)*2^τ +
      t.leaves * Fintype.card (Cube u.Bit)
  recover : ∀ t : Tree u.Bit Bool, t.leaves ≤ 2^(4*p.P*b.j) →
    2^(u.width+3) * errors (u.encoding r).target t ≤ Fintype.card (Cube u.Bit) →
    u.Recovered r b t

/-- COLT Theorem 7 on finite input data. Lemma 34 is included as a further
consequence of the exact-tree branch. -/
theorem theorem7 {b : Bounds} {g : Scale} (book : Codebook d)
    (res : d.Resources b) (geometry : d.Geometry b g) (mix : d.Mixing b g)
    (bounds : u.Budget b) : u.FiniteReduction r b := by
  have width := u.width_le r
  have mass := u.sparse_target r bounds.patterns
  have exactTree (y) (sol : d.Solves y) :=
    u.lemma14 r bounds.pos bounds.alphabet (book.global sol) width bounds.leaves
  refine ⟨?_,width,bounds.width,mass,exactTree,?_,?_,?_⟩
  · apply u.dimension.trans
    have le := Nat.mul_le_mul_left (p.P*p.alphabet) bounds.input
    nlinarith only [le]
  · intro y sol fixed bits
    obtain ⟨t,sz,ht⟩ := exactTree y sol
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using lemma34 t sz ht fixed bits
  · intro t τ h
    exact lemma4 (u.encoding r) t width τ h
  · intro t sz err
    obtain ⟨x,z,cover,len⟩ := lemma15 (u.encoding r) t width mass err
    have small : ((u.encoding r).markers t x).card ≤ 5*p.P*b.j := by
      have le := ((u.encoding r).markers_le t x).trans
        (len.trans (Nat.add_le_add_right (Nat.clog_le_of_le_pow sz) 3))
      exact le.trans (by nlinarith only [bounds.scale])
    exact ⟨x,z,len,cover,small,d.lemma12 res (Scheme.lemma10 geometry mix) _ small cover⟩

variable {u r} {b : Bounds}

theorem FiniteReduction.recover_at_inverse (red : u.FiniteReduction r b)
    (t : Tree u.Bit Bool) (size : t.leaves ≤ 2^(4*p.P*b.j))
    (err : 2^(4*p.P)*errors (u.encoding r).target t ≤ Fintype.card (Cube u.Bit)) :
    u.Recovered r b t := by
  have hpos := Nat.zero_le d.L |>.trans_lt d.smallList
  have le := (Nat.le_mul_of_pos_right _ (pow_pos hpos 11)).trans red.precision
  exact red.recover _ size ((Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0 < 2) le)).trans err)

/-- Gap formulation. Unsatisfiability forces errors strictly above
the allowed threshold for every tree in the larger size class. -/
theorem FiniteReduction.gap (red : u.FiniteReduction r b) (unsat : ¬ ∃ y, d.Solves y)
    (t : Tree u.Bit Bool) (size : t.leaves ≤ 2^(4*p.P*b.j)) :
    Fintype.card (Cube u.Bit) < 2^(u.width+3) * errors (u.encoding r).target t := by
  apply lt_of_not_ge
  intro h
  exact unsat (red.recover t size h).solution

end Layout
end DT
