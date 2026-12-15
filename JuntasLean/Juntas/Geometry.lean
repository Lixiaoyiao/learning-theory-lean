import Juntas.Radix
import Juntas.Moduli

/-! Safe and deep centers on the lower half of the ring. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE

def mid {H : ℕ} (r : ℕ) (a : Fin H) := r ≤ a.val ∧ a.val + r < H
def radius (C : ℕ) := 2*C^4
def spread (C : ℕ) (i : Fin (C^23)) : ℤ := (C:ℤ)^24 + C*i.val
def drift {H : ℕ} (C : ℕ) (a : Fin H) (i : Fin (C^23)) :=
  if 2*a.val < H then spread C i else -spread C i

variable {B C H q : ℕ} {E : Type} [Fintype E] (σ : Noise E B)
  (m : Moduli B C H q)

theorem boundary_card (r H : ℕ) :
    (univ.filter (fun a : Fin H => ¬ mid r a)).card ≤ 2*r := by
  let S := univ.filter (fun a : Fin H => a.val < r)
  let T := univ.filter (fun a : Fin H => H-1-a.val < r)
  have hs : S.card ≤ r := by
    rw [← card_range r]
    apply card_le_card_of_injOn Fin.val
    · intro a ha; exact mem_range.mpr (mem_filter.mp ha).2
    exact Fin.val_injective.injOn
  have ht : T.card ≤ r := by
    rw [← card_range r]
    apply card_le_card_of_injOn (fun a => H-1-a.val)
    · intro a ha; exact mem_range.mpr (mem_filter.mp ha).2
    intro a _ b _ he
    dsimp only at he
    exact Fin.ext (by omega)
  apply le_trans _ ((card_union_le S T).trans (show S.card + T.card ≤ 2*r by omega))
  apply card_le_card
  intro a
  simp [mid,S,T]
  omega

theorem plain_safe {r H : ℕ} (a : Fin H) (ha : mid r a) (z : ℤ) (hz : |z| < (r:ℤ)) :
    ∃ t : Fin H, (t.val:ℤ) = a.val + z := by
  rw [abs_lt] at hz
  unfold mid at ha
  exact ⟨⟨((a.val:ℤ)+z).toNat,by omega⟩,by dsimp only; omega⟩

theorem plain_cover {r H : ℕ} (t : Fin H) (ht : mid (2*r) t) (z : ℤ)
    (hz : |z| < (r:ℤ)) :
    ∃ a : Fin H, mid r a ∧ (a.val:ℤ)+z = t.val := by
  rw [abs_lt] at hz
  unfold mid at ht
  refine ⟨⟨((t.val:ℤ)-z).toNat,by omega⟩,?_⟩
  unfold mid
  dsimp only
  omega

include m in
theorem spread_bounds (i : Fin (C^23)) :
    (C:ℤ)^24 ≤ spread C i ∧ spread C i < 2*(C:ℤ)^24 := by
  have hc : (0:ℤ) < C := by have := m.big; omega
  have hi : (i.val:ℤ) < (C:ℤ)^23 := by exact_mod_cast i.isLt
  unfold spread
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  linarith [mul_lt_mul_of_pos_left hi hc]

include m in
theorem drift_separated (a : Fin H) : Function.Injective (drift C a) := by
  have hc : (0:ℤ) < C := by have := m.big; omega
  intro i j hij
  simp only [drift,spread] at hij
  have he : (C:ℤ)*i.val = C*j.val := by
    split at hij <;> linarith
  exact Fin.ext (by exact_mod_cast mul_left_cancel₀ hc.ne' he)

include m in
theorem forward_distance {e : Tri E} (he : e ≠ rep3 σ.z) (i : Fin (C^23)) :
    (C:ℤ)^24 ≤ spread C i * radix C (σ.digits e)^2 ∧
    spread C i * radix C (σ.digits e)^2 < 2*(C:ℤ)^30 := by
  have hx := (σ.radix_zero m.bound e).not.mpr he
  have h₁ : 1 ≤ radix C (σ.digits e)^2 := by have := sq_pos_of_ne_zero hx; omega
  have h₂ : radix C (σ.digits e)^2 < (C:ℤ)^6 := by
    have hh := σ.radix_lt m.bound e
    rw [show (6:ℕ) = 3*2 by rfl,pow_mul,← sq_abs (radix C (σ.digits e))]
    exact pow_lt_pow_left₀ hh (abs_nonneg _) (by decide)
  have hc : 0 < (C:ℤ) := by have := m.big; omega
  obtain ⟨hl,hu⟩ := spread_bounds m i
  constructor
  · exact hl.trans (le_mul_of_one_le_right (le_trans (by positivity) hl) h₁)
  have hh := mul_lt_mul_of_pos_right hu (show 0 < radix C (σ.digits e)^2 by omega)
  have hk := mul_lt_mul_of_pos_left h₂ (show 0 < 2*(C:ℤ)^24 by positivity)
  linarith

include m in
theorem inward_safe {a : Fin H} (ha : ¬mid (2*radius C) a)
    {e : Tri E} (he : e ≠ rep3 σ.z) (i : Fin (C^23)) :
    ∃ t : Fin H, mid (2*radius C) t ∧ (t.val:ℤ) =
      a.val + offset C (drift C a i) (σ.digits e) := by
  have hh : (8:ℤ) * (2*C^4) < (C:ℤ)^24 := by exact_mod_cast m.high
  have hu : 2*(C:ℤ)^30 + 8*(2*(C:ℤ)^4) < H := by exact_mod_cast m.space
  have h₀ := σ.plain_lt m.bound e
  rw [offset,zero_mul,add_zero,abs_lt] at h₀
  obtain ⟨hl,ht⟩ := forward_distance σ m he i
  have hcast : ((C^4 : ℕ):ℤ) = (C:ℤ)^4 := by norm_cast
  unfold mid radius at ha
  let z := (a.val:ℤ) + offset C (drift C a i) (σ.digits e)
  have hb : 2*(radius C : ℤ) ≤ z ∧ z + 2*(radius C:ℤ) < H := by
    unfold z radius offset drift
    push_cast
    split
    · omega
    rw [neg_mul]
    omega
  refine ⟨⟨z.toNat,by omega⟩,?_⟩
  change (2*radius C ≤ z.toNat ∧ z.toNat + 2*radius C < H) ∧ (z.toNat:ℤ) = z
  omega

end Juntas.LWE
