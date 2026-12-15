import Juntas.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Nilpotent.Basic

/-! Power-of-two arithmetic for the nine-coordinate construction. -/
noncomputable section
open Finset
namespace Juntas.LWE

structure Moduli (B C H q : ℕ) : Prop where
  power : ∃ c : ℕ, C = 2^c
  big : 64 ≤ C
  bound : 2*B < C
  modulus : q = C^40
  half : q = 2*H

variable {B C H q : ℕ} (m : Moduli B C H q)

namespace Moduli
include m

theorem large : 32 * C^30 ≤ H := by
  have hh : 64 ≤ C^10 := m.big.trans (le_self_pow₀ (by have := m.big; omega) (by decide))
  have ht := Nat.mul_le_mul_left (C^30) hh
  rw [← pow_add,show 30+10 = 40 by rfl,← m.modulus] at ht
  rw [m.half] at ht
  linarith

theorem high : 8*(2*C^4) < C^24 := by
  have hh : 17 ≤ C^20 := by
    have hb := m.big
    exact le_trans (by omega : 17 ≤ C) (le_self_pow₀ (by omega) (by decide))
  have ht := Nat.mul_le_mul_left (C^4) hh
  rw [← pow_add,show 4+20=24 by rfl] at ht
  have hc : 0 < C := by have := m.big; omega
  linarith [show 0 < C^4 by positivity]

theorem space : 2*C^30 + 8*(2*C^4) < H := by
  have hc : 1 ≤ C := by have := m.big; omega
  have ht : C^24 ≤ C^30 := Nat.pow_le_pow_right hc (by decide)
  linarith [m.high,m.large]

theorem hpos : 0 < H := by have := m.space; omega
theorem qpos : 0 < q := by have := m.hpos; rw [m.half]; omega

theorem evenC : ∃ l, C = 2*l := by
  obtain ⟨c,hc⟩ := m.power
  cases c with
  | zero => have := m.big; simp [hc] at this
  | succ c => exact ⟨2^c,by rw [hc,pow_succ']⟩

theorem divH : C ∣ H := by
  obtain ⟨l,hl⟩ := m.evenC
  have he : H = C * (C^38*l) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [← m.half,m.modulus,hl]
    ring
  exact ⟨_,he⟩

theorem divq : C ∣ q := m.half.symm ▸ dvd_mul_of_dvd_right m.divH 2

theorem many : C^23 ≤ H/C := by
  have hc : 0 < C := by have := m.big; omega
  rw [Nat.le_div_iff_mul_le hc,← pow_succ]
  exact le_trans (Nat.pow_le_pow_right hc (show 24 ≤ 30 by decide)) (by linarith [m.large])

theorem two_nil : IsNilpotent (2 : ZMod q) := by
  obtain ⟨c,hc⟩ := m.power
  refine ⟨c*40,?_⟩
  have he : q = 2^(c*40) := by rw [m.modulus,hc,pow_mul]
  have hz := ZMod.natCast_self q
  conv_lhs at hz => arg 1; rw [he]
  push_cast at hz
  exact hz

theorem odd_unit (a : ZMod q) : IsUnit (1 + 2*a) := by
  obtain ⟨j,hj⟩ := m.two_nil
  exact IsNilpotent.isUnit_one_add (show IsNilpotent (2*a) from
    ⟨j,by rw [mul_pow,hj,zero_mul]⟩)

theorem small_multiple (a : ℤ) (ha : a ≠ 0) (hb : a.natAbs ≤ B) :
    ∃ u : ZMod q, 2*(a : ZMod q)*u = C := by
  have hh (c : ℕ) (z : ℤ) (hn : z ≠ 0) (hs : 2*z.natAbs < 2^c) :
      ∃ u : ZMod q, 2*(z : ZMod q)*u = 2^c := by
    induction c generalizing z with
    | zero => simp at hs; omega
    | succ c ih =>
      rcases Int.even_or_odd z with ⟨w,rfl⟩|⟨w,rfl⟩
      · have he : (w+w).natAbs = 2*w.natAbs := by rw [← two_mul,Int.natAbs_mul]; rfl
        rw [he,pow_succ] at hs
        obtain ⟨u,hu⟩ := ih w (by omega) (by omega)
        refine ⟨u,?_⟩
        rw [pow_succ,← hu,Int.cast_add]
        ring
      · have hu : IsUnit (((2*w+1 : ℤ) : ZMod q)) := by
          push_cast
          rw [add_comm]
          exact m.odd_unit _
        obtain ⟨u,he⟩ := hu
        refine ⟨↑(u⁻¹) * 2^c,?_⟩
        rw [← he,pow_succ',mul_assoc,← mul_assoc (u : ZMod q),Units.mul_inv,one_mul]
  obtain ⟨c,hc⟩ := m.power
  have he : 2*a.natAbs < 2^c := by rw [← hc]; have := m.bound; omega
  rw [hc,Nat.cast_pow,Nat.cast_ofNat]
  exact hh c a ha he

end Moduli
end Juntas.LWE
