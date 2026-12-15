import Juntas.TaylorSize
import Juntas.Polynomial
import Juntas.TransportSize
import Mathlib.Data.Nat.Log

/-! The bit-length bounds are polynomials under arbitrary
polynomial schedules for the precision, radius and input fractions. -/
open Filter
namespace Juntas

theorem Poly.clog {f : ℕ → ℕ} (h : Poly f) : Poly (fun n => Nat.clog 2 (f n)) :=
  h.mono (Eventually.of_forall fun _ => Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le)

theorem Poly.mixture_bits {f g e : ℕ → ℕ} (hf : Poly f) (hg : Poly g) (he : Poly e) :
    Poly (fun n => Mixtures.bits (f n) (g n) (e n)) :=
  ((hf.mul hf).add ((hf.add ((Poly.const 2).mul hg)).mul hf)).add he

theorem Poly.transport {q d : ℕ → ℕ} (hq : Poly q) (hd : Poly d) :
    Poly (fun n => LWE.transportBits (q n) (d n)) :=
  (hq.pow 9).mixture_bits (hd.mul (Poly.const 9)) (hq.pow 9)

namespace Numeric
variable {P L B : ℕ → ℕ}

theorem poly_arc (hp : Poly P) : Poly (fun i => arcBits (P i)) := by
  have hu := ((Poly.const 2).mul hp).add (Poly.const 1)
  exact hp.mul (((hu.mul (Poly.const 239)).add hu).add (Poly.const 1))

theorem poly_circle (hp : Poly P) : Poly (fun i => circleBits (P i)) := by
  have hu := poly_arc (hp.add (Poly.const 6))
  exact (((Poly.const 16).add hu).add ((Poly.const 4).add hu)).add (Poly.const 1)

theorem poly_exp (hp : Poly P) (hb : Poly B) :
    Poly (fun i => expBits (P i) (B i)) :=
  (hp.add (Poly.const 1)).mul (((hp.mul hb).add (hp.pow 2)).add (Poly.const 1))

theorem poly_divisor (hl : Poly L) : Poly (fun i => divisor (L i)) :=
  (Poly.const 10).mul ((hl.add (Poly.const 1)).pow 2)

theorem poly_precision (hp : Poly P) (hl : Poly L) :
    Poly (fun i => precision (P i) (L i)) :=
  (hp.add (poly_divisor hl).clog).add (Poly.const 1)

theorem poly_arg (hp : Poly P) (hl : Poly L) (hb : Poly B) :
    Poly (fun i => argBits (P i) (L i) (B i)) :=
  (poly_circle hp).add ((((Poly.const 2).mul hl).add hb).add (poly_divisor hl))

theorem poly_coeff (hp : Poly P) (hl : Poly L) (hb : Poly B) :
    Poly (fun i => coeffBits (P i) (L i) (B i)) :=
  (poly_divisor hl).mul (poly_exp (poly_precision hp hl)
    (poly_arg (poly_precision hp hl) hl hb))

theorem poly_denominator (hp : Poly P) (hl : Poly L) (hb : Poly B) :
    Poly (fun i => coeffBits (P i) (L i) (B i) +
      (2*L i+1)*(coeffBits (P i) (L i) (B i)+1)) := by
  have hc := poly_coeff hp hl hb
  exact hc.add ((((Poly.const 2).mul hl).add (Poly.const 1)).mul (hc.add (Poly.const 1)))

end Numeric
end Juntas
