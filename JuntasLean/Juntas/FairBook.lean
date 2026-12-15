import Juntas.FairSampling
import Juntas.Coordinate

/-! One integer lookup table can be reused for all requested
precisions. Its stored counts do not depend on the cutoff. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Sampling

variable {X : Type} [Fintype X] {b : ℕ} {μ : Law X}

structure Book (μ : Law X) (b : ℕ) where
  D : ℕ
  positive : 0 < D
  size : D ≤ 2^b
  count : X → ℕ
  bounded : ∀ x, count x ≤ D
  weight : ∀ x, μ.w x = count x/(D:ℝ)
  fallback : X

theorem book (x : X) {D : ℕ} (h : Grid D μ) (hD : 0 < D) (hb : D ≤ 2^b) :
    Nonempty (Book μ b) := by
  choose n hn he using h.num hD
  refine ⟨⟨D,hD,hb,n,hn,?_,x⟩⟩
  intro a
  exact (eq_div_iff (by positivity)).mpr (he a)

namespace Book
variable (T : Book μ b)

instance nz : NeZero T.D := ⟨T.positive.ne'⟩

def output (t : ℕ) :=
  (Law.uniform _).map (rejectTable T.D t T.fallback T.count)

theorem accurate (t : ℕ) : Close (1/(2:ℝ)^t) (T.output t) μ := by
  let E := Equiv.piCongrRight (fun _ : Fin t => decodeBits (Nat.clog 2 T.D))
  have ht := (bounded_uniform (bits_enough T.D).1 (bits_enough T.D).2 t).map
    (fun i => lookup T.count T.fallback univ.toList i.val)
  rw [lookup_law _ _ μ T.weight,Law.mass_iid_uniform,
    ← Law.map_equiv_uniform E,Law.map_comp,Law.map_comp] at ht
  exact ht

theorem costs (k t : ℕ) : t*Nat.clog 2 T.D ≤ t*b ∧
    comparisons T.count univ.toList k ≤ Fintype.card X := by
  exact ⟨Nat.mul_le_mul_left _ ((Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr T.size),
    by simpa using comparisons_le T.count univ.toList k⟩

theorem repeated (I : Type) [Fintype I] [DecidableEq I] (t : ℕ) :
    Close (Fintype.card I * (1/(2:ℝ)^t)) (Law.piLaw fun _ : I => T.output t)
      (Law.piLaw fun _ : I => μ) :=
  Law.pi_close (fun _ => T.accurate t)

end Book
end Juntas.Sampling
