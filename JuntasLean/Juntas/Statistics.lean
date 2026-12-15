import Juntas.Experiments
import Mathlib.Algebra.BigOperators.Fin

/-! Bounded statistical tests and finite hybrids. The normalization is
total variation (test values lie in [0,1], not [-1,1]). -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas

def Test {α : Type} (f : α → ℝ) : Prop := ∀ x, 0 ≤ f x ∧ f x ≤ 1

variable {α β : Type} [Fintype α] [Fintype β]

def Close (ε : ℝ) (μ ν : Law α) : Prop :=
  ∀ g, Test g → |μ.mean g - ν.mean g| ≤ ε

variable {μ ν κ : Law α} {ε δ : ℝ}

theorem Law.test_mean (μ : Law α) {g : α → ℝ} (hg : Test g) :
    0 ≤ μ.mean g ∧ μ.mean g ≤ 1 :=
  ⟨μ.mean_nonneg (fun x => (hg x).1), μ.mean_le (fun x => (hg x).2)⟩

theorem Law.mean_abs_diff (μ : Law α) {g h : α → ℝ} {r : ℝ} (hh : ∀ x, |g x-h x| ≤ r) :
    |μ.mean g - μ.mean h| ≤ r := by
  rw [← Law.mean_sub]
  exact (μ.abs_mean _).trans (μ.mean_le hh)

theorem Close.symm (h : Close ε μ ν) : Close ε ν μ :=
  fun g hg => by rw [abs_sub_comm]; exact h g hg

theorem Close.trans (h : Close ε μ ν) (h' : Close δ ν κ) : Close (ε+δ) μ κ := by
  intro g hg
  exact (abs_sub_le _ _ _).trans (add_le_add (h g hg) (h' g hg))

theorem Close.weaken (h : Close ε μ ν) (h' : ε ≤ δ) : Close δ μ ν :=
  fun g hg => (h g hg).trans h'

theorem Close.event (h : Close ε μ ν) (P : α → Prop) :
    |μ.prob P - ν.prob P| ≤ ε := by
  apply h
  intro x
  by_cases h : P x <;> norm_num [h]

theorem Close.map (h : Close ε μ ν) (f : α → β) : Close ε (μ.map f) (ν.map f) := by
  intro g hg
  rw [Law.mean_map,Law.mean_map]
  exact h _ (fun x => hg (f x))

theorem Close.bind (h : Close ε μ ν) (k : α → Law β) :
    Close ε (μ.bind k) (ν.bind k) := by
  intro g hg
  rw [Law.mean_bind,Law.mean_bind]
  exact h _ (fun x => (k x).test_mean hg)

theorem Close.under (p : Law β) {k k' : β → Law α} (h : ∀ x, Close ε (k x) (k' x)) :
    Close ε (p.bind k) (p.bind k') := by
  intro g hg
  rw [Law.mean_bind,Law.mean_bind]
  exact p.mean_abs_diff (fun x => h x g hg)

theorem Close.couple (μ : Law α) (f g : α → β) :
    Close (μ.prob (fun x => f x ≠ g x)) (μ.map f) (μ.map g) := by
  intro t ht
  rw [Law.mean_map,Law.mean_map,← Law.mean_sub]
  apply le_trans (μ.abs_mean _)
  apply μ.mean_mono
  intro x
  split
  · exact abs_sub_le_iff.mpr ⟨by linarith [(ht (f x)).2,(ht (g x)).1],
      by linarith [(ht (g x)).2,(ht (f x)).1]⟩
  · rename_i hn
    simp [not_ne_iff.mp hn]

theorem Close.modify (μ : Law α) (f : α → α) :
    Close (μ.prob (fun x => x ≠ f x)) μ (μ.map f) := by
  have he : μ.map id = μ := by
    apply Law.ext_mean
    intro g
    rw [Law.mean_map]
    rfl
  simpa only [he,id_eq] using Close.couple μ id f


theorem Law.mean_iid_succ (μ : Law α) (n : ℕ) (g : (Fin (n+1) → α) → ℝ) :
    (μ.iid (n+1)).mean g =
      μ.mean fun x => (μ.iid n).mean fun xs => g (Fin.cons x xs) := by
  let e : α × (Fin n → α) ≃ (Fin (n+1) → α) := Fin.consEquiv (fun _ => α)
  unfold Law.mean
  rw [← e.sum_comp]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro xs _
  change (∏ i : Fin (n+1), μ.w ((Fin.cons x xs : Fin (n+1) → α) i)) * g (Fin.cons x xs) =
    μ.w x * ((∏ i, μ.w (xs i)) * g (Fin.cons x xs))
  rw [Fin.prod_univ_succ]
  simp [mul_assoc]

theorem Close.iid (h : Close ε μ ν) (n : ℕ) : Close (n*ε) (μ.iid n) (ν.iid n) := by
  induction n with
  | zero =>
    intro g _
    simp [Law.mean,Law.iid,Law.piLaw]
  | succ n ih =>
    intro g hg
    rw [Law.mean_iid_succ,Law.mean_iid_succ,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    apply le_trans (abs_sub_le _ (μ.mean fun x => (ν.iid n).mean fun xs =>
        g (Fin.cons x xs)) _)
    apply add_le_add
    · exact μ.mean_abs_diff (fun x => ih _ (fun xs => hg (Fin.cons x xs)))
    · exact h _ (fun x => (ν.iid n).test_mean (fun xs => hg (Fin.cons x xs)))

theorem Law.iid_map (μ : Law α) (f : α → β) (n : ℕ) :
    (μ.map f).iid n = (μ.iid n).map (fun x => f ∘ x) := by
  induction n with
  | zero =>
    apply Law.ext_mean
    intro g
    rw [Law.mean_map]
    simp [Law.mean,Law.iid,Law.piLaw]
    congr 1
    exact Subsingleton.elim _ _
  | succ n ih =>
    apply Law.ext_mean
    intro g
    rw [Law.mean_map,Law.mean_iid_succ,Law.mean_iid_succ,Law.mean_map,ih]
    apply congrArg μ.mean
    funext x
    rw [Law.mean_map]
    apply congrArg (μ.iid n).mean
    funext xs
    apply congrArg g
    funext i
    cases i using Fin.cases <;> simp

theorem Law.prob_congr (μ : Law α) {P Q : α → Prop} (h : ∀ x, P x ↔ Q x) :
    μ.prob P = μ.prob Q := congrArg μ.prob (funext fun x => propext (h x))

end Juntas
