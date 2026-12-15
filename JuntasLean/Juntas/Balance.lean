import Juntas.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Finset.Max

/-! Lemma 5. Positivity of a prior mapping a square stochastic channel
to the uniform law. We use a maximum coordinate instead of a Neumann series. -/
noncomputable section
open Finset
namespace Juntas

variable {α : Type} [Fintype α]

def push (K : α → α → ℝ) : (α → ℝ) →ₗ[ℝ] (α → ℝ) where
  toFun v y := ∑ x, v x * K x y
  map_add' v w := by ext; simp [add_mul,sum_add_distrib]
  map_smul' a v := by ext; simp [mul_assoc,mul_sum]

theorem push_apply (K : α → α → ℝ) (v : α → ℝ) (y : α) :
    push K v y = ∑ x, v x * K x y := rfl

theorem push_preserves_sum {K : α → α → ℝ} (hr : ∀ x, ∑ y, K x y = 1) (v : α → ℝ) :
    ∑ y, push K v y = ∑ x, v x := by
  simp only [push_apply]
  rw [sum_comm]
  simp [← mul_sum,hr]

variable [DecidableEq α]

def CloseColumns (K : α → α → ℝ) : Prop :=
  ∀ y, ∑ x, |K x y - (if x = y then 1 else 0)| < 1/2

theorem CloseColumns.bound {K : α → α → ℝ} (hc : CloseColumns K)
    (v : α → ℝ) {M : ℝ} (hm : 0 < M) (hv : ∀ x, |v x| ≤ M) (y : α) :
    |push K v y - v y| < M/2 := by
  have hid : ∑ x, v x * (if x = y then (1:ℝ) else 0) = v y := by
    simp [mul_ite]
  calc
    _ = |∑ x, v x * (K x y - (if x = y then 1 else 0))| := by
      simp only [mul_sub,sum_sub_distrib,hid,push_apply]
    _ ≤ ∑ x, |v x * (K x y - (if x = y then 1 else 0))| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, M * |K x y - (if x = y then 1 else 0)| := by
      apply sum_le_sum
      intro x _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hv x) (abs_nonneg _)
    _ < M/2 := by rw [← mul_sum,div_eq_mul_one_div M]; exact mul_lt_mul_of_pos_left (hc y) hm

theorem CloseColumns.injective {K : α → α → ℝ} (hc : CloseColumns K) :
    Function.Injective (push K) := by
  intro v w h
  funext i
  by_contra hi
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun x => |(v-w) x|) ⟨i,mem_univ _⟩
  have hm : 0 < |(v-w) j| := lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hi)) (hj i (mem_univ _))
  have hh := hc.bound (v-w) hm (fun x => hj x (mem_univ _)) j
  rw [map_sub,h,sub_self,Pi.zero_apply,zero_sub,abs_neg] at hh
  linarith

/-- The balancing distribution exists, is strictly positive, and is unique. -/
theorem balance [Nonempty α] {K : α → α → ℝ}
    (hr : ∀ x, ∑ y, K x y = 1) (hc : CloseColumns K) :
    ∃! π : α → ℝ, (∀ x, 0 < π x) ∧ (∑ x, π x = 1) ∧
      ∀ y, ∑ x, π x * K x y = 1 / (Fintype.card α : ℝ) := by
  let u := 1 / (Fintype.card α : ℝ)
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨v,hv⟩ := LinearMap.surjective_of_injective hc.injective (fun _ => u)
  have hs : ∑ x, v x = 1 := by
    rw [← push_preserves_sum hr v,hv,sum_const,card_univ,nsmul_eq_mul]
    unfold u
    field_simp
  have hp : ∀ i, 0 < v i := by
    obtain ⟨j,_,hj⟩ := exists_max_image univ (fun x => |v x|) univ_nonempty
    have hm : 0 < |v j| := by
      by_contra! h
      have he (x : α) : v x = 0 := abs_nonpos_iff.mp ((hj x (mem_univ _)).trans h)
      simp [he] at hs
    have hb (x : α) : |u - v x| < |v j|/2 := by
      simpa only [hv] using hc.bound v hm (fun y => hj y (mem_univ _)) x
    have hvj := abs_lt.mp (hb j)
    intro i
    have hvi := abs_lt.mp (hb i)
    rcases le_total 0 (v j) with h|h
    · rw [abs_of_nonneg h] at hvj hvi
      linarith
    · rw [abs_of_nonpos h] at hvj
      linarith
  refine ⟨v,⟨hp,hs,fun y => congrFun hv y⟩,?_⟩
  rintro π ⟨_,_,hπ⟩
  exact hc.injective ((show push K π = fun _ => u from funext hπ).trans hv.symm)

end Juntas
