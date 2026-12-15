import Juntas.Law

/-! Algebra of independent trials, tests and deterministic relabeling. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Law

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

@[ext] theorem ext {μ ν : Law α} (h : ∀ x, μ.w x = ν.w x) : μ = ν := by
  cases μ; cases ν
  congr 1
  exact funext h

theorem ext_mean {μ ν : Law α} (h : ∀ f, μ.mean f = ν.mean f) : μ = ν := by
  ext i
  rw [← μ.prob_point i,← ν.prob_point i]
  exact h _

theorem mean_point (x : α) (g : α → ℝ) : (point x).mean g = g x := by
  simp [point,mean,ite_mul]

theorem prob_map (μ : Law α) (f : α → β) (P : β → Prop) :
    (μ.map f).prob P = μ.prob (fun x => P (f x)) := mean_map _ _ _

theorem prob_bind (μ : Law α) (k : α → Law β) (P : β → Prop) :
    (μ.bind k).prob P = μ.mean (fun x => (k x).prob P) := mean_bind _ _ _

theorem prob_iid_all (μ : Law α) (P : α → Prop) (t : ℕ) :
    (μ.iid t).prob (fun xs => ∀ i, P (xs i)) = μ.prob P ^ t := by
  have h := mean_iid_mul μ t (fun x => if P x then (1:ℝ) else 0)
  simp only [Fintype.prod_ite_zero,prod_const_one] at h
  unfold prob
  refine Eq.trans ?_ h
  apply congrArg (μ.iid t).mean
  funext x
  by_cases hp : ∀ i, P (x i) <;> simp [hp]

theorem mass_iid_uniform [Nonempty α] (t : ℕ) :
    (uniform α).iid t = uniform (Fin t → α) := by
  ext x
  simp [iid,piLaw,uniform]

theorem map_equiv_uniform [Nonempty α] [Nonempty β] (e : α ≃ β) :
    (uniform α).map e = uniform β := by
  apply ext_mean
  intro g
  rw [mean_map,mean_uniform,mean_uniform]
  exact avg_equiv e _ _ (fun _ => rfl)

theorem uniform_prod [Nonempty α] [Nonempty β] :
    (uniform α).prodLaw (uniform β) = uniform (α × β) := by
  ext x
  simp [uniform,prodLaw,mul_comm]

theorem map_comp (μ : Law α) (f : α → β) (g : β → γ) :
    (μ.map f).map g = μ.map (g ∘ f) := by
  apply ext_mean
  intro h
  simp only [mean_map,Function.comp_apply]

theorem bind_assoc (μ : Law α) (f : α → Law β) (g : β → Law γ) :
    (μ.bind f).bind g = μ.bind (fun x => (f x).bind g) := by
  apply ext_mean
  intro h
  simp only [mean_bind]

theorem bind_map (μ : Law α) (f : α → β) (g : β → Law γ) :
    (μ.map f).bind g = μ.bind (fun x => g (f x)) := by
  apply ext_mean
  intro h
  simp only [mean_bind,mean_map]

theorem bind_const (μ : Law α) (ν : Law β) : μ.bind (fun _ => ν) = ν := by
  apply ext_mean
  intro h
  rw [mean_bind,mean_const]

theorem prob_compl_le (μ : Law α) (P : α → Prop) {b : ℝ}
    (h : μ.prob (fun x => ¬P x) ≤ b) : 1-b ≤ μ.prob P := by
  rw [prob_not] at h
  linarith

theorem prob_bad_union (μ : Law α) {P Q R : α → Prop} {b₁ b₂ : ℝ}
    (hp : μ.prob P ≤ b₁) (hq : μ.prob Q ≤ b₂) (h : ∀ x, ¬P x → ¬Q x → R x) :
    1 - (b₁+b₂) ≤ μ.prob R := by
  apply prob_compl_le
  refine le_trans (μ.prob_mono ?_) ((μ.prob_or P Q).trans (add_le_add hp hq))
  intro x hn
  by_cases hh : P x
  · exact Or.inl hh
  exact Or.inr (by_contradiction fun hx => hn (h x hh hx))

theorem abs_mean (μ : Law α) (f : α → ℝ) : |μ.mean f| ≤ μ.mean fun x => |f x| := by
  exact le_trans (abs_sum_le_sum_abs (fun x => μ.w x * f x) univ)
    (sum_le_sum fun x _ => by rw [abs_mul,abs_of_nonneg (μ.nonneg x)])

end Juntas.Law
