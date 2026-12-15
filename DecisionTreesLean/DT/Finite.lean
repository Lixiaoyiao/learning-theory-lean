import DT.Concrete
import DT.GraphTest
import DT.Erasure

/-! Main entry point. Inputs include the finite coding and graph resources
from outside the requested lemmas. All sizes, error bounds, and exceptional
sets are explicit integers. -/
namespace DT
open Finset
open scoped Classical
variable {p : Sizes} {d : Scheme p} {b : Bounds} {g : Scale}

/-- Structural inputs for the first graph and the two other combinatorial
objects (list recovery and connection). No erasure-set plans are provided. -/
structure Inputs (d : Scheme p) (b : Bounds) : Prop where
  smallLists : d.ListBound b.H
  connect : d.Connector b.j b.loss b.window
  arity : ∀ c, (d.scope c).card ≤ b.arity
  expansion : d.graph.expansion b.missing
  cost : 60120^21 * p.edges^20 * b.arity ≤ b.batch^21
  budget : b.cap + b.K*b.batch ≤ b.window

theorem Inputs.resources (h : Inputs d b) : d.Resources b :=
  ⟨h.smallLists,h.connect,h.arity,d.graph.erasure_guarantee h.expansion,h.cost,h.budget⟩

/-- Theorem 7 (finite combinatorial reduction).
The same target works simultaneously in the exact and approximate directions.
The graph test is the one-direction, fixed-report-alphabet version. -/
theorem theorem7 (book : Codebook d) (input : Inputs d b) (geo : d.Geometry b g)
    (mix : d.GraphTest b g) (u : Layout d) (pars : u.Parameters b) :
    3*p.P*p.alphabet^4 ≤ 4 * Fintype.card u.Bit ∧
    8*Fintype.card d.Pattern ≤ 2^((u.w+33)*u.T*p.positions) ∧
    ∃ r : u.Records, u.FiniteReduction r b :=
  u.theorem7_finite book input.resources geo mix.toMixing pars

/-- Two-sided promise gap at the explicit small error, as an equivalence
over all Boolean decision trees (arbitrary ordering and repeated tests). -/
theorem promise_gap (u : Layout d) {r : u.Records} (red : u.FiniteReduction r b)
    (hj : 1 ≤ b.j) :
    (∃ y, d.Solves y) ↔
    ∃ t : Tree u.Bit Bool, t.leaves ≤ 2^(4*p.P*b.j) ∧
      2^(u.width+3) * errors (u.encoding r).target t ≤ Fintype.card (Cube u.Bit) := by
  constructor
  · rintro ⟨y,ok⟩
    obtain ⟨t,ht,eq⟩ := red.exactTree y ok
    refine ⟨t,ht.trans (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ hj)),?_⟩
    simp [errors,eq]
  · rintro ⟨t,sz,err⟩
    exact (red.recover t sz err).solution

end DT
