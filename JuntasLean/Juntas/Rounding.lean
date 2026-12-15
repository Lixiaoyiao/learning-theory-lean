import Juntas.Condition
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.Sigma

/-! Rational finite sampling by flooring masses and returning the
remainder to a public atom. This also covers dyadic probabilities. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas
variable {X : Type} [Fintype X]

def Grid (L : ℕ) (μ : Law X) : Prop := ∀ x, ∃ t : ℕ, μ.w x = t/(L:ℝ)

def RationalLaw (μ : Law X) : Prop := ∀ x, ∃ r : ℚ, μ.w x = r

theorem Grid.rational {μ : Law X} {L : ℕ} (h : Grid L μ) : RationalLaw μ := by
  intro x
  obtain ⟨t,ht⟩ := h x
  exact ⟨(t:ℚ)/L,by rw [ht]; push_cast; rfl⟩

theorem Grid.sample {μ : Law X} {L : ℕ} [NeZero L] (h : Grid L μ) :
    ∃ f : Fin L → X, (Law.uniform _).map f = μ := by
  have hL := NeZero.pos L
  choose n hn using h
  have hh : ∑ x, n x = L := by
    have hm := μ.total
    simp_rw [hn] at hm
    rw [← sum_div,div_eq_iff (by positivity),one_mul] at hm
    exact_mod_cast hm
  let e : Fin L ≃ Σ x, Fin (n x) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sigma,hh])
  refine ⟨fun i => (e i).1,?_⟩
  apply Law.ext_mean
  intro g
  rw [Law.mean_map,Law.mean_uniform,avg,Fintype.card_fin]
  have he : ∑ i : Fin L, g (e i).1 = ∑ p : (Σ x, Fin (n x)), g p.1 :=
    e.sum_comp (fun p => g p.1)
  rw [he,Fintype.sum_sigma,Law.mean,sum_div]
  apply sum_congr rfl
  intro x _
  rw [hn]
  simp [div_mul_eq_mul_div]

theorem grid_round (μ : Law X) (z : X) {L : ℕ} (hL : 0 < L) :
    ∃ ν : Law X, Grid L ν ∧ Close (Fintype.card X / (L:ℝ)) μ ν ∧
      (∀ x, ν.w x ≤ μ.w x ∨ x = z) ∧ μ.w z ≤ ν.w z := by
  let n (x : X) := ⌊μ.w x * L⌋₊
  let v (x : X) := (n x:ℝ)/L
  have hl (x) : v x ≤ μ.w x := (div_le_iff₀ (by positivity)).mpr
    (Nat.floor_le (mul_nonneg (μ.nonneg _) (by positivity)))
  have hu (x) : μ.w x - v x ≤ 1/(L:ℝ) := by
    have he := Nat.lt_floor_add_one (μ.w x * L)
    unfold v n
    field_simp
    linarith
  have hm : ∑ x, v x ≤ 1 := (sum_le_sum (fun x _ => hl x)).trans_eq μ.total
  have ht : ∑ x, n x ≤ L := by
    unfold v at hm
    rw [← sum_div,div_le_one (by positivity)] at hm
    exact_mod_cast hm
  let d := 1 - ∑ x, v x
  have hd : 0 ≤ d := sub_nonneg.mpr hm
  have he : ∑ x, (μ.w x - v x) = d := by rw [sum_sub_distrib,μ.total]
  have hc : d ≤ Fintype.card X / (L:ℝ) := by
    rw [← he]
    apply le_trans (sum_le_sum (fun x _ => hu x))
    simp [div_eq_mul_inv]
  let ν : Law X := {
    w := fun x => v x + if x = z then d else 0
    nonneg := fun x => add_nonneg (by unfold v; positivity) (by split <;> simp [hd])
    total := by simp [sum_add_distrib,d] }
  refine ⟨ν,?_,?_,?_,?_⟩
  · intro x
    by_cases hx : x = z
    · refine ⟨n x + (L-∑ i, n i),?_⟩
      simp only [ν,if_pos hx,v,d,← sum_div,Nat.cast_add,Nat.cast_sub ht,Nat.cast_sum]
      field_simp
    exact ⟨n x,by simp [ν,v,hx]⟩
  · intro g hg
    let a := ∑ x, (μ.w x - v x)*g x
    have h₀ : 0 ≤ a := sum_nonneg fun x _ => mul_nonneg (sub_nonneg.mpr (hl x)) (hg x).1
    have h₁ : a ≤ d := by
      rw [← he]
      exact sum_le_sum (fun x _ => mul_le_of_le_one_right (sub_nonneg.mpr (hl x)) (hg x).2)
    have hb : μ.mean g - ν.mean g = a - d*g z := by
      simp only [Law.mean,ν,a,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib,ite_mul,
        zero_mul,sum_ite_eq',mem_univ,if_true]
      ring
    rw [hb,abs_le]
    constructor <;> linarith [mul_nonneg hd (hg z).1,mul_le_of_le_one_right hd (hg z).2]
  · intro x
    by_cases hx : x = z
    · exact Or.inr hx
    exact Or.inl (by simpa [ν,hx] using hl x)
  · have hh : μ.w z - v z ≤ d := by
      rw [← he]
      exact single_le_sum (f := fun x => μ.w x - v x)
        (fun x _ => sub_nonneg.mpr (hl x)) (mem_univ z)
    simp only [ν,if_true]
    linarith

end Juntas
