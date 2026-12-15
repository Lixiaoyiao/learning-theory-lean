import Juntas.Statistics

/-! Conditioning, with an exact one-sided coupling loss. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Law
variable {α β : Type} [Fintype α] [Fintype β]

def condition (μ : Law α) (P : α → Prop) (hp : 0 < μ.prob P) : Law α where
  w x := (if P x then μ.w x else 0) / μ.prob P
  nonneg x := div_nonneg (by split; exact μ.nonneg x; exact le_rfl) hp.le
  total := by
    rw [← sum_div]
    have h : ∑ x, (if P x then μ.w x else 0) = μ.prob P := by
      simp [prob,mean,mul_ite]
    rw [h, div_self hp.ne']

variable {μ : Law α} {P : α → Prop} {hp : 0 < μ.prob P}
theorem cond_pos {x : α} (h : 0 < (μ.condition P hp).w x) : P x := by
  by_contra hx
  simp [condition,hx] at h

theorem cond_w {x : α} (hx : P x) : μ.w x ≤ (μ.condition P hp).w x := by
  simp only [condition,if_pos hx]
  exact (le_div_iff₀ hp).mpr (mul_le_of_le_one_right (μ.nonneg x) (μ.prob_le_one _))

theorem restrict_mean (μ : Law α) (P : α → Prop) (hp : 0 < μ.prob P) (g : α → ℝ) :
    μ.prob P * (μ.condition P hp).mean g = μ.mean fun x => if P x then g x else 0 := by
  unfold mean
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : P x
  · simp only [condition,if_pos hx]
    field_simp
  simp [condition,hx]

theorem close_condition (μ : Law α) (P : α → Prop) (hp : 0 < μ.prob P) :
    Close (μ.prob fun x => ¬P x) μ (μ.condition P hp) := by
  intro g hg
  let m := (μ.condition P hp).mean g
  let d := μ.mean (fun x => if P x then 0 else g x)
  have hd : 0 ≤ d := μ.mean_nonneg fun x => by split; exact le_rfl; exact (hg x).1
  have hu : d ≤ μ.prob (fun x => ¬P x) := by
    apply μ.mean_mono
    intro x
    by_cases hx : P x <;> simp [hx,(hg x).2]
  have he : μ.mean g = μ.prob P * m + d := by
    unfold m d
    rw [restrict_mean,← mean_add]
    apply congrArg μ.mean
    funext x
    split <;> simp
  have hm : 0 ≤ m ∧ m ≤ 1 := (μ.condition P hp).test_mean hg
  rw [prob_not] at hu ⊢
  change |μ.mean g - m| ≤ _
  have hn := μ.prob_le_one P
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hm.2)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hn) hm.1]

theorem lower_of_good (μ : Law α) {g : α → ℝ} {p : ℝ} (P : α → Prop)
    (hg : ∀ x, 0 ≤ g x) (h : ∀ x, P x → p ≤ g x) :
    μ.prob P * p ≤ μ.mean g := by
  rw [prob,← mean_mul]
  apply μ.mean_mono
  intro x
  by_cases hx : P x <;> simp [hx,hg,h x]

theorem prob_and_lb (μ : Law α) (P Q : α → Prop) :
    μ.prob P - μ.prob (fun x => ¬ Q x) ≤ μ.prob (fun x => P x ∧ Q x) := by
  apply sub_le_iff_le_add'.mpr
  refine le_trans ?_ (μ.prob_or (fun x => ¬ Q x) (fun x => P x ∧ Q x))
  apply μ.prob_mono
  exact fun x hx => or_iff_not_imp_left.mpr (fun h => ⟨hx,not_not.mp h⟩)

theorem map_bind (μ : Law α) (k : α → Law β) {γ : Type} [Fintype γ] (f : β → γ) :
    (μ.bind k).map f = μ.bind fun x => (k x).map f := by
  apply ext_mean
  intro g
  simp only [mean_map,mean_bind]

theorem w_le_one (μ : Law α) (x : α) : μ.w x ≤ 1 := by
  rw [← μ.prob_point]
  exact μ.prob_le_one _

end Juntas.Law
