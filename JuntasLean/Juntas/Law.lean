import Juntas.Probability
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Finite probability laws and their product experiments. -/
noncomputable section
open Finset
open scoped Classical

namespace Juntas
structure Law (α : Type) [Fintype α] where
  w : α → ℝ
  nonneg : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

namespace Law
variable {α β γ ι : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype ι]

def mean (μ : Law α) (f : α → ℝ) : ℝ := ∑ i, μ.w i * f i

def prob (μ : Law α) (P : α → Prop) : ℝ :=
  μ.mean fun x => if P x then 1 else 0

def uniform (α : Type) [Fintype α] [Nonempty α] : Law α where
  w _ := 1 / (Fintype.card α : ℝ)
  nonneg _ := by positivity
  total := by rw [sum_const, card_univ,nsmul_eq_mul]; field_simp

def point (x : α) : Law α where
  w y := if x = y then 1 else 0
  nonneg _ := by split <;> norm_num
  total := by simp

theorem mean_uniform [Nonempty α] (f : α → ℝ) : (uniform α).mean f = avg f := by
  simp only [mean,uniform,avg,← mul_sum, div_eq_inv_mul,mul_one]

theorem prob_uniform [Nonempty α] (P : α → Prop) : (uniform α).prob P = mass P :=
  mean_uniform _

theorem mean_one (μ : Law α) : μ.mean (fun _ => 1) = 1 := by
  simp [mean,μ.total]

@[simp] theorem mean_const (μ : Law α) (c : ℝ) : μ.mean (fun _ => c) = c := by
  simp only [mean,← sum_mul, μ.total, one_mul]

theorem mean_add (μ : Law α) (f g : α → ℝ) :
    μ.mean (fun x => f x + g x) = μ.mean f + μ.mean g := by
  simp only [mean,mul_add, sum_add_distrib]

theorem mean_sub (μ : Law α) (f g : α → ℝ) :
    μ.mean (fun x => f x - g x) = μ.mean f - μ.mean g := by
  simp only [mean,mul_sub,sum_sub_distrib]

theorem mean_smul (μ : Law α) (c : ℝ) (f : α → ℝ) :
    μ.mean (fun x => c * f x) = c * μ.mean f := by
  simp only [mean,mul_sum,mul_left_comm c]

theorem mean_mul (μ : Law α) (f : α → ℝ) (c : ℝ) :
    μ.mean (fun x => f x * c) = μ.mean f * c := by
  simp only [mean,← mul_assoc,sum_mul]

theorem mean_mono (μ : Law α) {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    μ.mean f ≤ μ.mean g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nonneg x)

theorem mean_nonneg (μ : Law α) {f : α → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ μ.mean f :=
  sum_nonneg fun x _ => mul_nonneg (μ.nonneg x) (h x)

theorem mean_congr (μ : Law α) {f g : α → ℝ} (h : ∀ x, 0 < μ.w x → f x = g x) :
    μ.mean f = μ.mean g := by
  apply sum_congr rfl
  intro x _
  rcases (μ.nonneg x).eq_or_lt with he|hp
  · rw [← he, zero_mul,zero_mul]
  rw [h x hp]

theorem mean_le (μ : Law α) {f : α → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) :
    μ.mean f ≤ c := (μ.mean_mono h).trans_eq (μ.mean_const c)

omit [Fintype β] in
theorem mean_sum (μ : Law α) (s : Finset β) (f : α → β → ℝ) :
    μ.mean (fun x => ∑ y ∈ s, f x y) = ∑ y ∈ s, μ.mean (fun x => f x y) := by
  simp only [mean,mul_sum]
  rw [sum_comm]

theorem mean_comm (μ : Law α) (ν : Law β) (f : α → β → ℝ) :
    μ.mean (fun x => ν.mean (f x)) = ν.mean (fun y => μ.mean (fun x => f x y)) := by
  simp only [mean,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem prob_not (μ : Law α) (P : α → Prop) :
    μ.prob (fun x => ¬P x) = 1 - μ.prob P := by
  unfold prob
  rw [← μ.mean_one, ← mean_sub]
  apply congrArg μ.mean
  funext x
  by_cases h : P x <;> simp [h]

theorem prob_mono (μ : Law α) {P Q : α → Prop} (h : ∀ x, P x → Q x) :
    μ.prob P ≤ μ.prob Q := by
  apply μ.mean_mono
  intro x
  by_cases hp : P x
  · simp [hp,h x hp]
  · simp [hp]; split <;> norm_num

theorem prob_nonneg (μ : Law α) (P : α → Prop) : 0 ≤ μ.prob P := by
  apply μ.mean_nonneg
  intro x
  split <;> norm_num

theorem prob_le_one (μ : Law α) (P : α → Prop) : μ.prob P ≤ 1 := by
  apply μ.mean_le
  intro x
  split <;> norm_num

theorem prob_point (μ : Law α) (a : α) : μ.prob (fun x => x = a) = μ.w a := by
  simp [prob,mean,mul_ite]

theorem prob_or (μ : Law α) (P Q : α → Prop) :
    μ.prob (fun x => P x ∨ Q x) ≤ μ.prob P + μ.prob Q := by
  unfold prob
  rw [← mean_add]
  apply μ.mean_mono
  intro x
  by_cases hp : P x <;> by_cases hq : Q x <;> norm_num [hp,hq]

theorem prob_union (μ : Law α) (P : α → β → Prop) :
    μ.prob (fun x => ∃ y, P x y) ≤ ∑ y, μ.prob (fun x => P x y) := by
  unfold prob
  rw [← mean_sum μ univ (fun x y => if P x y then (1:ℝ) else 0)]
  apply μ.mean_mono
  intro x
  split
  · rename_i h
    obtain ⟨y,hy⟩ := h
    calc
      (1 : ℝ) = (if P x y then (1:ℝ) else 0) := by simp [hy]
      _ ≤ _ := single_le_sum (f := fun z => if P x z then (1:ℝ) else 0)
        (fun z _ => by by_cases hz : P x z <;> simp [hz]) (mem_univ _)
  · exact sum_nonneg fun _ _ => by split <;> norm_num

def bind (μ : Law α) (k : α → Law β) : Law β where
  w y := μ.mean fun x => (k x).w y
  nonneg y := μ.mean_nonneg (fun x => (k x).nonneg y)
  total := by
    rw [← mean_sum μ univ (fun x y => (k x).w y)]
    simp only [total,mean_const]

theorem mean_bind (μ : Law α) (k : α → Law β) (f : β → ℝ) :
    (μ.bind k).mean f = μ.mean fun x => (k x).mean f := by
  simp only [mean,bind,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

def map (μ : Law α) (f : α → β) : Law β := μ.bind (fun x => point (f x))

theorem mean_map (μ : Law α) (f : α → β) (g : β → ℝ) :
    (μ.map f).mean g = μ.mean fun x => g (f x) := by
  rw [map,mean_bind]
  simp [point,mean,ite_mul]

def prodLaw (μ : Law α) (ν : Law β) : Law (α × β) where
  w p := μ.w p.1 * ν.w p.2
  nonneg p := mul_nonneg (μ.nonneg _) (ν.nonneg _)
  total := by simp only [Fintype.sum_prod_type,← mul_sum,ν.total,mul_one,μ.total]

theorem mean_prodLaw (μ : Law α) (ν : Law β) (f : α × β → ℝ) :
    (μ.prodLaw ν).mean f = μ.mean fun x => ν.mean fun y => f (x,y) := by
  simp only [mean,prodLaw,Fintype.sum_prod_type,mul_sum,mul_assoc]

def piLaw [DecidableEq ι] (μ : ι → Law α) : Law (ι → α) where
  w x := ∏ i, (μ i).w (x i)
  nonneg x := prod_nonneg (fun i _ => (μ i).nonneg _)
  total := by rw [← Fintype.prod_sum (fun i x => (μ i).w x)]; simp [total]

theorem mean_piLaw [DecidableEq ι] (μ : ι → Law α) (f : ι → α → ℝ) :
    (piLaw μ).mean (fun x => ∏ i, f i (x i)) = ∏ i, (μ i).mean (f i) := by
  simp only [mean,piLaw,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => (μ i).w x * f i x)).symm

def iid (μ : Law α) (t : ℕ) : Law (Fin t → α) := piLaw (fun _ => μ)

theorem mean_iid_mul (μ : Law α) (t : ℕ) (f : α → ℝ) :
    (μ.iid t).mean (fun x => ∏ i, f (x i)) = (μ.mean f)^t := by
  simpa only [prod_const,card_univ,Fintype.card_fin] using
    (mean_piLaw (fun _ : Fin t => μ) (fun _ => f))

end Law
end Juntas
