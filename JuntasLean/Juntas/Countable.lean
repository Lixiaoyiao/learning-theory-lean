import Juntas.Condition
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Countable probability masses with real-valued weights. Infinite
sums below are justified by summability, including all interchanges. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas

structure Discrete (X : Type) where
  w : X → ℝ
  nonneg : ∀ x, 0 ≤ w x
  total : HasSum w 1

namespace Discrete
variable {X Y Z : Type}
def mean (μ : Discrete X) (g : X → ℝ) := ∑' x, μ.w x * g x

def CloseD (ε : ℝ) (μ ν : Discrete X) : Prop :=
  ∀ g, Test g → |μ.mean g - ν.mean g| ≤ ε

variable (μ : Discrete X)

theorem total_one : ∑' x, μ.w x = 1 := μ.total.tsum_eq
theorem sumble : Summable μ.w := μ.total.summable

theorem sum_test {g : X → ℝ} (hg : Test g) : Summable (fun x => μ.w x * g x) :=
  .of_nonneg_of_le (fun x => mul_nonneg (μ.nonneg x) (hg x).1)
    (fun x => mul_le_of_le_one_right (μ.nonneg x) (hg x).2) μ.sumble

theorem w_one (x : X) : μ.w x ≤ 1 :=
  (μ.sumble.le_tsum x fun i _ => μ.nonneg i).trans_eq μ.total_one

theorem test_mean {g : X → ℝ} (hg : Test g) : 0 ≤ μ.mean g ∧ μ.mean g ≤ 1 := by
  refine ⟨tsum_nonneg (fun x => mul_nonneg (μ.nonneg x) (hg x).1),?_⟩
  exact ((μ.sum_test hg).tsum_le_tsum (fun x => mul_le_of_le_one_right (μ.nonneg x) (hg x).2)
    μ.sumble).trans_eq μ.total_one

@[simp] theorem mean_const (a : ℝ) : μ.mean (fun _ => a) = a := by
  rw [mean,tsum_mul_right,μ.total_one,one_mul]

theorem mean_compl {g : X → ℝ} (hg : Test g) :
    μ.mean (fun x => 1-g x) = 1 - μ.mean g := by
  simp only [mean,mul_sub,mul_one,μ.sumble.tsum_sub (μ.sum_test hg),μ.total_one]

theorem mean_scale (g : X → ℝ) (c : ℝ) : μ.mean (fun x => c*g x) = c * μ.mean g := by
  rw [mean,mean,← tsum_mul_left]
  exact tsum_congr fun x => mul_left_comm _ _ _

def product (ν : Discrete Y) : Discrete (X × Y) where
  w z := μ.w z.1 * ν.w z.2
  nonneg z := mul_nonneg (μ.nonneg _) (ν.nonneg _)
  total := by
    have h := μ.sumble.mul_of_nonneg ν.sumble μ.nonneg ν.nonneg
    rw [← show ∑' z : X × Y, μ.w z.1 * ν.w z.2 = 1 by
      rw [h.tsum_prod]; simp [tsum_mul_left,μ.total_one,ν.total_one]]
    exact h.hasSum

theorem mean_product (ν : Discrete Y) {g : X × Y → ℝ} (hg : Test g) :
    (μ.product ν).mean g = μ.mean fun x => ν.mean fun y => g (x,y) := by
  rw [mean,((μ.product ν).sum_test hg).tsum_prod]
  simp only [product,mean,mul_assoc,tsum_mul_left]

def reindex (e : Y ≃ X) : Discrete Y where
  w y := μ.w (e y)
  nonneg _ := μ.nonneg _
  total := e.hasSum_iff.mpr μ.total

theorem reindex_mean (e : Y ≃ X) (g : X → ℝ) :
    (μ.reindex e).mean (g ∘ e) = μ.mean g := e.tsum_eq (fun x => μ.w x * g x)

def marginal (κ : Discrete (X × Y)) : Discrete X where
  w x := ∑' y, κ.w (x,y)
  nonneg x := tsum_nonneg fun _ => κ.nonneg _
  total := by
    have he := κ.sumble.tsum_prod.symm.trans κ.total_one
    exact he ▸ κ.sumble.prod.hasSum

theorem marginal_mean (κ : Discrete (X × Y)) {g : X → ℝ} (hg : Test g) :
    κ.marginal.mean g = κ.mean fun p => g p.1 := by
  have hh : Test (fun p : X × Y => g p.1) := fun p => hg p.1
  rw [mean,mean,(κ.sum_test hh).tsum_prod]
  simp only [marginal,tsum_mul_right]

theorem CloseD.dominates {μ ν : Discrete X} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ x, (1-ε)*ν.w x ≤ μ.w x) : CloseD ε μ ν := by
  have he (g) (hg : Test g) : ν.mean g - μ.mean g ≤ ε := by
    have hl : (1-ε)*ν.mean g ≤ μ.mean g := by
      rw [mean,← tsum_mul_left]
      apply Summable.tsum_le_tsum _ ((ν.sum_test hg).mul_left (1-ε)) (μ.sum_test hg)
      intro x
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h x) (hg x).1
    nlinarith [(ν.test_mean hg).2]
  intro g hg
  have hh := he (fun x => 1-g x) (fun x => ⟨sub_nonneg.mpr (hg x).2,sub_le_self _ (hg x).1⟩)
  rw [ν.mean_compl hg, μ.mean_compl hg] at hh
  rw [abs_le]
  constructor <;> linarith [he g hg]


theorem CloseD.of_relative {μ ν : Discrete X} {ε a : ℝ}
    (he : 0 ≤ ε) (he' : ε ≤ 1)
    (h : ∀ x, a*(1-ε)*ν.w x ≤ μ.w x ∧ μ.w x ≤ a*(1+ε)*ν.w x) :
    CloseD (2*ε) μ ν := by
  have hm : 1 ≤ a*(1+ε) := by
    have hh := μ.sumble.tsum_le_tsum (fun x => (h x).2) (ν.sumble.mul_left (a*(1+ε)))
    simpa only [μ.total_one,tsum_mul_left,ν.total_one,mul_one] using hh
  have ht : 1 - 2*ε ≤ a*(1-ε) := by
    apply (mul_le_mul_iff_left₀ (by linarith : 0 < 1+ε)).mp
    nlinarith [mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr he')]
  apply CloseD.dominates (by positivity)
  intro x
  exact (mul_le_mul_of_nonneg_right ht (ν.nonneg x)).trans (h x).1

variable [Fintype Y]
def project (f : X → Y) : Law Y where
  w y := ∑' x, if f x = y then μ.w x else 0
  nonneg _ := tsum_nonneg fun x => by split; exact μ.nonneg x; exact le_rfl
  total := by
    have hs (y : Y) (_ : y ∈ univ) : Summable (fun x => if f x = y then μ.w x else 0) :=
      μ.sumble.indicator {x | f x = y}
    rw [← Summable.tsum_finsetSum hs]
    simp [μ.total_one]

theorem mean_project (f : X → Y) (g : Y → ℝ) :
    (μ.project f).mean g = μ.mean (g ∘ f) := by
  have hs (y : Y) (_ : y ∈ univ) :
      Summable (fun x => (if f x = y then μ.w x else 0) * g y) :=
    (show Summable (fun x => if f x = y then μ.w x else 0) from
      μ.sumble.indicator {x | f x = y}).mul_right _
  simp only [Law.mean,project,← tsum_mul_right]
  rw [← Summable.tsum_finsetSum hs]
  simp [mean,ite_mul]

theorem CloseD.project {μ ν : Discrete X} {ε : ℝ} (h : CloseD ε μ ν) (f : X → Y) :
    Close ε (μ.project f) (ν.project f) := by
  intro g hg
  rw [mean_project,mean_project]
  exact h _ (fun x => hg _)

end Discrete
end Juntas
