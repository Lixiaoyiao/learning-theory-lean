import Juntas.ReduceSupport
import Juntas.IntegerSolve
import Juntas.GridLaw

/-! A denominator bound for any realizable rational stochastic
mixture, independent of the cardinality of its set of possible maps. -/
noncomputable section
open Matrix Module Finset
open scoped Classical
namespace Juntas.Mixtures
variable {I Y : Type} [Fintype I] [Fintype Y] {D E : ℕ}

def coefficients (K : I → Law Y) (D : ℕ) : Matrix Y I ℝ :=
  Matrix.of fun y i => (K i).w y * D

theorem coefficients_mul (K : I → Law Y) (D : ℕ) (x : I → ℝ) (y : Y) :
    (coefficients K D *ᵥ x) y = D * ∑ i, x i * (K i).w y := by
  rw [mulVec,dotProduct,mul_sum]
  exact sum_congr rfl (fun i _ => by simp only [coefficients,Matrix.of_apply]; ring)

theorem coeff_inj {K : I → Law Y} (hd : 0 < D)
    (hn : ∀ x, Null K x → x = 0) :
    Function.Injective (coefficients K D).mulVec := by
  intro x z he
  apply sub_eq_zero.mp
  apply hn
  intro y
  have hh := congrFun he y
  rw [coefficients_mul,coefficients_mul] at hh
  simp only [Pi.sub_apply,sub_mul,sum_sub_distrib]
  exact sub_eq_zero.mpr (mul_left_cancel₀ (by positivity : (D:ℝ) ≠ 0) hh)

theorem coeff_rank {K : I → Law Y} (hd : 0 < D)
    (hn : ∀ x, Null K x → x = 0) :
    Fintype.card I ≤ Fintype.card Y := by
  have hi : Function.Injective (coefficients K D).mulVecLin := coeff_inj hd hn
  simpa only [finrank_pi] using LinearMap.finrank_le_finrank_of_injective hi

theorem whole_ratio {t : ℝ} (ht : 0 ≤ t) {d : ℤ} (hd : d ≠ 0)
    (hE : 0 < E) (he : Whole (d*(E*t))) :
    ∃ n : ℕ, t = n/((d.natAbs*E:ℕ):ℝ) := by
  obtain ⟨z,hz⟩ := he
  have hd' : 0 < d.natAbs := Int.natAbs_pos.mpr hd
  refine ⟨z.natAbs,?_⟩
  rw [eq_div_iff (by positivity),Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs,
    Nat.cast_natAbs,Int.cast_abs,← hz,abs_mul,abs_mul,abs_of_nonneg ht,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) E)]
  ring

def denominator (m D E : ℕ) := m.factorial * (m*D^2)^m * E

theorem mixture_grid [Nonempty Y] {K : I → Law Y} (π : Law I)
    (hd : 0 < D) (he : 0 < E) (hK : ∀ i, Grid D (K i)) (hν : Grid E (π.bind K))
    (hn : ∀ x, Null K x → x = 0) :
    ∃ B : ℕ, 0 < B ∧ B ≤ denominator (Fintype.card Y) D E ∧ Grid B π := by
  let A := coefficients K D
  have hi : ∀ y i, Whole (A y i) := by
    intro y i
    obtain ⟨n,_,he⟩ := (hK i).num hd y
    exact ⟨n,by simpa only [Int.cast_natCast] using he⟩
  have hl : ∀ y i, |A y i| ≤ D := by
    intro y i
    change |(K i).w y * D| ≤ _
    rw [abs_of_nonneg (mul_nonneg ((K i).nonneg _) (by positivity))]
    exact mul_le_of_le_one_left (by positivity) ((K i).w_le_one _)
  have hm : ∀ y, Whole ((A *ᵥ ((E:ℝ) • π.w)) y) := by
    intro y
    obtain ⟨n,_,hh⟩ := hν.num he y
    change (∑ i, π.w i * (K i).w y) * E = n at hh
    refine ⟨(D:ℤ)*n,?_⟩
    unfold A
    rw [mulVec_smul,Pi.smul_apply,smul_eq_mul,coefficients_mul,Int.cast_mul,
      Int.cast_natCast,Int.cast_natCast,← hh]
    ring
  have hf : Function.Injective A.mulVec := coeff_inj hd hn
  have hg : (Aᵀ*A).det ≠ 0 := ((isUnit_iff_isUnit_det _).mp
    (mulVec_injective_iff_isUnit.mp (gram_inj A hf))).ne_zero
  obtain ⟨d,hd'⟩ := whole_det (gram_whole hi)
  rw [hd'] at hg
  have hd₀ : d ≠ 0 := by exact_mod_cast hg
  have hp : 0 < d.natAbs := Int.natAbs_pos.mpr hd₀
  refine ⟨d.natAbs*E,by positivity,?_,fun i => ?_⟩
  · have ht := det_bound hl
    rw [hd'] at ht
    have h₀ : d.natAbs ≤ (Fintype.card I).factorial *
        (Fintype.card Y * D^2)^Fintype.card I := by
      rw [← Nat.cast_le (α := ℝ),Nat.cast_natAbs,Int.cast_abs]
      push_cast
      exact ht
    have hc := coeff_rank hd hn
    exact Nat.mul_le_mul_right _ (h₀.trans (Nat.mul_le_mul (Nat.factorial_le hc)
      (Nat.pow_le_pow_right (by positivity) hc)))
  have hw := gram_solution hf hi hm i
  rw [hd'] at hw
  exact whole_ratio (π.nonneg i) hd₀ he hw

end Juntas.Mixtures
