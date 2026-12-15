import DT.Reduction
import DT.Dimension
import DT.Counting
import DT.Scalars

/-! Scalar sufficient conditions for Theorem 7. No register code, width
estimate, target sparsity or leaf-count inequality needs to be supplied. -/
namespace DT.Layout
open Finset
open scoped Classical
variable {p : Sizes} {d : Scheme p} (u : Layout d)

/-- The small numerical premises have slack in the paper's regime.
Here R = p.alphabet, ℓ = p.positions and m₀ = p.objects. -/
structure Parameters (b : Bounds) : Prop where
  positions : 0 < p.positions
  lists : 2*d.L < p.alphabet
  scale : 3 ≤ p.P*b.j
  packing : recordChoices (d := d) ≤ 2^(u.w-1)
  overhead : 6*(36*(u.w+1)+1) ≤ p.alphabet
  buckets : u.G*p.alphabet^2 ≤ 6*p.objects
  groupSize : u.B ≤ p.alphabet^3
  locality : u.T*p.alphabet^16 ≤ p.objects
  roots : 8*p.objects ≤ 2^(u.T*p.positions)

variable {u} {b : Bounds}

theorem Parameters.description (h : u.Parameters b) :
    labelCount d ≤ 2^((32+u.w)*p.positions) := by
  have hl : d.listChoices ≤ 2^u.w := by
    have hd : d.listChoices ≤ recordChoices (d := d) := by
      unfold recordChoices
      exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans
        ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans
          (Nat.le_mul_of_pos_left _ (by decide)))
    exact (hd.trans h.packing).trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
  rw [labelCount,add_mul,pow_add,pow_mul 2 u.w]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide)
    (Nat.le_mul_of_pos_right _ h.positions)) (Nat.pow_le_pow_left hl _)

theorem Parameters.term_count (h : u.Parameters b) :
    8*Fintype.card d.Pattern ≤ 2^((u.w+33)*u.T*p.positions) := by
  calc
    _ ≤ 8*(p.objects*(labelCount d)^u.T) := Nat.mul_le_mul_left _ u.pattern_count
    _ ≤ 2^(u.T*p.positions) * (2^((32+u.w)*p.positions))^u.T := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul h.roots (Nat.pow_le_pow_left h.description _)
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring

theorem Parameters.flags (h : u.Parameters b) :
    (u.w+33)*u.T*p.positions ≤ u.flags := by
  have hs : 8*(u.w+33) ≤ 7*(p.alphabet-d.L) := by
    have := h.overhead
    have := h.lists
    omega
  have hi : 7*p.positions ≤ 8*minOrd p := by unfold minOrd; omega
  unfold Layout.flags
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 8)
  nlinarith only [Nat.mul_le_mul_right (u.T*p.positions) hs,
    Nat.mul_le_mul_right (u.T*(p.alphabet-d.L)) hi]

theorem Parameters.budget (h : u.Parameters b) : u.Budget b := by
  have hw := h.overhead
  refine ⟨h.positions,h.lists,h.scale,?_,
    h.term_count.trans (Nat.pow_le_pow_right (by decide) h.flags),
    Scalar.leaf_count _ h.groupSize h.overhead h.buckets,?_⟩
  · exact Scalar.precision (by omega) h.groupSize (by omega) h.positions u.pos h.locality
  · have := h.groupSize
    have hv := Nat.le_self_pow (by decide : 3 ≠ 0) p.alphabet
    omega

/-- Theorem 7 with an existential register code, sharp order of the
dimension on both sides, and an explicit bound on the number of terms. -/
theorem theorem7_finite (u : Layout d) {b : Bounds} {g : Scale}
    (book : Codebook d) (res : d.Resources b) (geometry : d.Geometry b g)
    (mix : d.Mixing b g) (pars : u.Parameters b) :
    3*p.P*p.alphabet^4 ≤ 4 * Fintype.card u.Bit ∧
    8*Fintype.card d.Pattern ≤ 2^((u.w+33)*u.T*p.positions) ∧
    ∃ r : u.Records, u.FiniteReduction r b := by
  obtain ⟨r⟩ := u.records_exist pars.packing
  exact ⟨u.dimension_lower pars.buckets, pars.term_count,
    r,u.theorem7 r book res geometry mix pars.budget⟩

end DT.Layout
