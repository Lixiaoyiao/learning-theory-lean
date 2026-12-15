import Juntas.Balance
import Juntas.Experiments

/-! Balancing a channel with public centers. Includes the label and the
null experiment, so a marginal uniformity claim cannot be used in place
of a joint law. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

theorem balanced_prior [Nonempty α] [DecidableEq α] (K : α → Law α)
    (hc : CloseColumns (fun x => (K x).w)) :
    ∃ π : Law α, (∀ i, 0 < π.w i) ∧ π.bind K = Law.uniform α := by
  obtain ⟨v,⟨hv,hs,he⟩,_⟩ := balance (K := fun x => (K x).w) (fun x => (K x).total) hc
  exact ⟨⟨v,fun i => (hv i).le,hs⟩,hv,Law.ext he⟩

theorem close_of_diagonal [DecidableEq α] (K : α → Law α) {d : ℝ}
    (hd : (Fintype.card α : ℝ) * d < 1/2) (hk : ∀ i, 1-d ≤ (K i).w i) :
    CloseColumns (fun x => (K x).w) := by
  intro y
  refine lt_of_le_of_lt (b := ∑ _ : α, d) (sum_le_sum ?_) ?_
  · intro x _
    have hl := hk x
    have hu := (K x).prob_le_one (fun z => z = x)
    rw [Law.prob_point] at hu
    by_cases h : x = y
    · subst y
      rw [if_pos rfl,abs_of_nonpos (sub_nonpos.mpr hu)]
      linarith
    have hle : (K x).w y + (K x).w x ≤ 1 := by
      have h' := sum_le_sum_of_subset_of_nonneg
        (f := (K x).w) (s := {y,x}) (t := univ)
        (subset_univ _) (fun i _ _ => (K x).nonneg i)
      simpa [Ne.symm h,Law.total] using h'
    rw [if_neg h,sub_zero,abs_of_nonneg ((K x).nonneg _)]
    linarith
  · simpa using hd

theorem Law.map_w (μ : Law α) (F : α → β) (y : β) :
    (μ.map F).w y = μ.prob (fun x => F x = y) := by
  rw [← Law.prob_point,Law.prob_map]

theorem close_of_atom [DecidableEq α] (μ : Law β) (z : β) (F : α → β → α)
    (h : ∀ x, F x z = x) {d : ℝ} (hd : (Fintype.card α : ℝ)*d < 1/2)
    (hm : 1-d ≤ μ.w z) :
    CloseColumns (fun x => (μ.map (F x)).w) := by
  apply close_of_diagonal (fun x => μ.map (F x)) hd
  intro x
  rw [Law.map_w]
  rw [← μ.prob_point z] at hm
  exact hm.trans (μ.prob_mono fun e he => he.symm ▸ h x)

/-- A noisy measurement and a randomized, secret-independent encoder. -/
structure Transport (α β : Type) [Fintype α] [Fintype β] [Nonempty α]
    (μ : Law β) (label : α → Bool) where
  prior : Law α
  send : α → β → α
  uniform : prior.bind (fun c => μ.map (send c)) = Law.uniform α
  safe : ∀ c e, 0 < μ.w e → label (send c e) = label c

namespace Transport
variable [Nonempty α] {μ : Law β} {label : α → Bool}

theorem joint (T : Transport α β μ label) (g : α → Bool → ℝ) :
    T.prior.mean (fun c => μ.mean fun e => g (T.send c e) (label c)) =
    avg (fun y => g y (label y)) := by
  rw [← Law.mean_uniform,← T.uniform,Law.mean_bind]
  apply T.prior.mean_congr
  intro c _
  rw [Law.mean_map]
  apply μ.mean_congr
  intro e he
  rw [T.safe c e he]

theorem prior_label (T : Transport α β μ label) (g : Bool → ℝ) :
    T.prior.mean (fun c => g (label c)) = avg (fun y => g (label y)) := by
  simpa using (T.joint (fun _ b => g b))

theorem prior_balanced (T : Transport α β μ label)
    (hl : mass (fun x => label x = true) = 1/2) :
    T.prior.map label = Law.uniform Bool := by
  have hp : T.prior.prob (fun c => label c = true) = 1/2 := by
    calc
      _ = avg (fun c => if label c then (1:ℝ) else 0) := by
        have hh := T.prior_label (fun b => if b then (1:ℝ) else 0)
        refine Eq.trans ?_ hh
        apply congrArg T.prior.mean
        funext c
        by_cases h : label c = true <;> simp [h]
      _ = mass (fun x => label x = true) := by
        apply congrArg avg
        funext c
        by_cases h : label c = true <;> simp [h]
      _ = _ := hl
  ext b
  rw [Law.map_w]
  cases b
  · have he : (fun x => label x = false) = (fun x => ¬label x = true) := by
      funext x; simp
    rw [he,Law.prob_not,hp]
    norm_num [Law.uniform]
  · rw [hp]
    norm_num [Law.uniform]

/-- Independently permuting a uniform public input, even by a map
selected using the center and hidden noise, preserves the product law. -/
theorem planted [Nonempty γ] (T : Transport α β μ label)
    (perm : α → β → Equiv.Perm γ) (g : γ → α → Bool → ℝ) :
    T.prior.mean (fun c => μ.mean (fun e => avg (fun a =>
      g (perm c e a) (T.send c e) (label c)))) =
    avg (fun a => avg (fun y => g a y (label y))) := by
  rw [avg_comm (fun a y => g a y (label y))]
  refine Eq.trans ?_ (T.joint (fun y b => avg (fun a => g a y b)))
  apply T.prior.mean_congr
  intro c _
  apply μ.mean_congr
  intro e _
  exact avg_equiv (perm c e) _ _ (fun _ => rfl)

theorem null [Nonempty γ] (T : Transport α β μ label)
    (hl : mass (fun x => label x = true) = 1/2)
    (perm : α → Equiv.Perm γ) (g : γ → Bool → ℝ) :
    T.prior.mean (fun c => avg (fun a => g (perm c a) (label c))) =
    avg (fun a => avg (g a)) := by
  rw [avg_comm g,← Law.mean_uniform,← T.prior_balanced hl, Law.mean_map]
  apply T.prior.mean_congr
  intro c _
  exact avg_equiv (perm c) _ _ (fun _ => rfl)

end Transport
end Juntas
