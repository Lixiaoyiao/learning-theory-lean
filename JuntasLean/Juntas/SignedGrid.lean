import Juntas.Correction
import Juntas.CenterTables

/-! Common denominators for the signed correction. Sampling uses
the absolute values, while the original integer sign decides whether
to flip the final answer. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas

def SignedGrid {X : Type} (D : ℕ) (k : X → ℝ) :=
  ∀ x, ∃ a : ℤ, k x = a / (D:ℝ)

theorem SignedGrid.absolute {X : Type} [Fintype X] {μ ν : Law X}
    {op : X → X → X} {D : ℕ} {S : Signed op μ ν}
    (h : SignedGrid D S.k) (hD : 0 < D) (hb : absMass S.k ≤ 2) :
    ∃ M : ℕ, 0 < M ∧ M ≤ 2*D ∧ Grid M S.sample := by
  choose a ha using h
  let M := ∑ x, (a x).natAbs
  have he : absMass S.k = (M:ℝ)/D := by
    simp only [absMass,ha,abs_div,abs_of_pos (show (0:ℝ)<D by positivity),
      M,Nat.cast_sum,Nat.cast_natAbs,Int.cast_abs,sum_div]
  have h₀ := S.mass_pos
  rw [he,div_pos_iff_of_pos_right (by positivity)] at h₀
  rw [he,div_le_iff₀ (by positivity)] at hb
  refine ⟨M,by exact_mod_cast h₀,by exact_mod_cast hb,fun x => ⟨(a x).natAbs,?_⟩⟩
  change |S.k x| / absMass S.k = _
  rw [he,ha,abs_div,abs_of_pos (show (0:ℝ)<D by positivity),Nat.cast_natAbs,Int.cast_abs]
  field_simp

namespace Decoding
variable {ι : Type} [Fintype ι] [DecidableEq ι] {η : ℝ}
    (h₀ : 0 ≤ η) (h₁ : η ≤ 1) (hη : η < 1/2) {d : ℕ}

theorem conv_grid {D E : ℕ} {g : Cube ι → ℝ} {μ : Law (Cube ι)}
    (h : SignedGrid D g) (hm : Grid E μ) :
    SignedGrid (D*E) (conv g μ.w) := by
  choose a ha using h
  choose b hb using hm
  intro x
  refine ⟨∑ y, a y * (b (shift y x):ℤ),?_⟩
  simp only [conv,ha,hb,Int.cast_sum,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,
    div_mul_div_comm,sum_div]

def invIndex (d : ℕ) (a : Bool) : ℤ := if a then -1 else 2^d-1

theorem inv_bit_grid (he : η = 1/(2:ℝ)^d) (hd : 2 ≤ 2^d) (a : Bool) :
    invBit η a = (invIndex d a : ℝ) / ((2^d-2:ℕ):ℝ) := by
  rw [Nat.cast_sub hd,Nat.cast_pow,Nat.cast_ofNat,he]
  have hu : (1:ℝ)-2*(1/2^d) = (2^d-2)/2^d := by field_simp
  simp only [invBit,hu,div_div_eq_mul_div]
  cases a <;> simp [invIndex]
  field_simp

omit [DecidableEq ι] in
theorem inv_grid (he : η = 1/(2:ℝ)^d) (hd : 2 ≤ 2^d) :
    SignedGrid ((2^d-2)^Fintype.card ι) (inverseNoise (ι := ι) η) := by
  intro x
  refine ⟨∏ i, invIndex d (x i),?_⟩
  simp only [inverseNoise,inv_bit_grid he hd,Int.cast_prod,prod_div_distrib,prod_const,
    card_univ,Nat.cast_pow]

theorem corr_grid (he : η = 1/(2:ℝ)^d) (hd : 2 < 2^d)
    (ht : (1/(1-2*η))^Fintype.card ι ≤ 2) :
    ∃ M : ℕ, 0 < M ∧ M ≤ 2^(1+2*d*Fintype.card ι) ∧
      Grid M (correction ι h₀ h₁ hη).sample := by
  let μ := (errors ι η h₀ h₁).map (capErrors 2)
  have hu : absMass μ.w = 1 := by
    unfold absMass
    simp_rw [abs_of_nonneg (μ.nonneg _)]
    exact μ.total
  have hc : absMass (correction ι h₀ h₁ hη).k ≤ 2 := by
    refine (conv_young (inverseNoise η) μ.w).trans ?_
    rw [hu,mul_one,inv_norm h₀ hη]
    exact ht
  have hg := (error_grid (I := ι) h₀ h₁ he).map (capErrors 2)
  obtain ⟨M,hM,hb,hm⟩ := SignedGrid.absolute (S := correction ι h₀ h₁ hη)
    (conv_grid (inv_grid he hd.le) hg) (by have := Nat.sub_pos_of_lt hd; positivity) hc
  refine ⟨M,hM,hb.trans ?_,hm⟩
  rw [pow_add,pow_one,show 2*d*Fintype.card ι = d*Fintype.card ι + d*Fintype.card ι by ring,
    pow_add]
  simp only [pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _))

end Decoding
end Juntas
