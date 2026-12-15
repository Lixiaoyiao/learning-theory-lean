import Juntas.Unrank

/-! One fair-bit implementation of an index and of a support. Support
sets are decoded in increasing ground-set order. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Sampling
variable {N k m : ℕ}

def toWeight (N k : ℕ) (i : Fin (N.choose k)) : Weight (Fin N) k :=
  ⟨unrank (List.finRange N) k i.val,mem_powersetCard.mpr ⟨subset_univ _,
    (valid (List.nodup_finRange N) (by simp :
      i.val < (List.finRange N).length.choose k)).2⟩⟩

theorem toWeight_inj (N k : ℕ) : Function.Injective (toWeight N k) := by
  intro i j h
  exact Fin.ext (unrank_inj (List.nodup_finRange N) k i.val j.val
    (by simp) (by simp) (congrArg Subtype.val h))

def supportEquiv (N k : ℕ) : Fin (N.choose k) ≃ Weight (Fin N) k :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨toWeight_inj N k,by rw [Decoding.weight_count,Fintype.card_fin,Fintype.card_fin]⟩)

abbrev Tape (m t : ℕ) := Fin t → Cube (Fin (Nat.clog 2 m))

def index (m t : ℕ) [NeZero m] (z : Tape m t) :=
  bounded m t (decodeBits _ ∘ z)

def draw (m t : ℕ) [NeZero m] : Law (Fin m) :=
  (Law.uniform _).map (index m t)

theorem draw_close (m t : ℕ) [NeZero m] :
    Close (1/(2:ℝ)^t) (Law.uniform _) (draw m t) := by
  let E := Equiv.piCongrRight (fun _ : Fin t => decodeBits (Nat.clog 2 m))
  have hh := (bounded_uniform (bits_enough m).1 (bits_enough m).2 t).symm
  rw [Law.mass_iid_uniform,← Law.map_equiv_uniform E,Law.map_comp] at hh
  exact hh

def drawSupport (N k t : ℕ) [NeZero (N.choose k)] :=
  (draw (N.choose k) t).map (toWeight N k)

theorem draw_support (N k t : ℕ) [NeZero (N.choose k)] [Nonempty (Weight (Fin N) k)] :
    Close (1/(2:ℝ)^t) (Law.uniform _) (drawSupport N k t) := by
  have hh := (draw_close (N.choose k) t).map (supportEquiv N k)
  rw [Law.map_equiv_uniform] at hh
  exact hh

theorem support_bits (N k : ℕ) : Nat.clog 2 (N.choose k) ≤ N :=
  Nat.clog_le_of_le_pow (Nat.choose_le_two_pow N k)

theorem intermediate_bits (n k : ℕ) : binom n k * (n-k) ≤ 2^(2*n) := by
  rw [binom_eq,two_mul,pow_add]
  exact Nat.mul_le_mul (Nat.choose_le_two_pow n k)
    ((Nat.sub_le n k).trans Nat.lt_two_pow_self.le)

end Juntas.Sampling
