import Juntas.RandomColumns
import Juntas.Validation

/-! Choosing a cutoff without prior knowledge of a clock. The sampled
maximum covers a fresh complete run, including all validation calls.
No continuity of the runtime distribution is assumed. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Clock
variable {X : Type} [Fintype X] (μ : Law X) (time : X → ℕ) {j : ℕ}

def cutoff (z : Fin j → X) := univ.sup fun i => time (z i)
def covered (t : ℕ) := μ.prob (fun x => time x ≤ t)

omit [Fintype X] in
theorem cutoff_le {T : ℕ} (h : ∀ x, time x ≤ T) (z : Fin j → X) :
    cutoff time z ≤ T := Finset.sup_le fun _ _ => h _

theorem mono {s t : ℕ} (hst : s ≤ t) : covered μ time s ≤ covered μ time t :=
  μ.prob_mono fun _ h => h.trans hst

theorem quantile {p : ℝ} (hp : 0 ≤ p) :
    μ.prob (fun x => covered μ time (time x) < p) ≤ p := by
  let S := univ.filter (fun x => covered μ time (time x) < p)
  by_cases h : S.Nonempty
  · obtain ⟨x,hx,hmax⟩ := exists_max_image S time h
    refine le_trans (b := covered μ time (time x)) ?_ (mem_filter.mp hx).2.le
    exact μ.prob_mono fun y hy => hmax y (mem_filter.mpr ⟨mem_univ _,hy⟩)
  have hn (x) : ¬covered μ time (time x) < p :=
    fun hx => h ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  simp only [Law.prob,hn,if_false,Law.mean_const]
  exact hp

theorem pilot_failure {p : ℝ} (hp : 0 ≤ p) (j : ℕ) :
    (μ.iid j).prob (fun z => covered μ time (cutoff time z) < p) ≤ p^j := by
  let Q (x : X) := covered μ time (time x) < p
  refine le_trans ((μ.iid j).prob_mono (Q := fun z => ∀ i, Q (z i)) ?_) ?_
  · intro z hz i
    exact lt_of_le_of_lt (mono μ time (le_sup (f := fun k => time (z k)) (mem_univ i))) hz
  rw [Law.prob_iid_all μ Q]
  exact pow_le_pow_left₀ (μ.prob_nonneg _) (quantile μ time hp) _

def stop (t : ℕ) (f : X → ℝ) (x : X) := if time x ≤ t then f x else 0

theorem stopped {f : X → ℝ} (hf : Test f) (t : ℕ) :
    μ.mean f - (1-covered μ time t) ≤ μ.mean (stop time t f) ∧
      μ.mean (stop time t f) ≤ μ.mean f := by
  constructor
  · rw [sub_le_comm,← Law.mean_sub,covered,← Law.prob_not]
    apply μ.mean_mono
    intro x
    by_cases he : time x ≤ t <;> simp [stop,he,(hf x).2]
  apply μ.mean_mono
  intro x
  by_cases he : time x ≤ t <;> simp [stop,he,(hf x).1]

theorem good_pilot :
    99/100 ≤ (μ.iid 100).prob (fun z => 19/20 ≤ covered μ time (cutoff time z)) := by
  have hh := pilot_failure μ time (by norm_num : (0:ℝ) ≤ 19/20) 100
  refine (show (99:ℝ)/100 ≤ 1-1/100 from by norm_num).trans (Law.prob_compl_le _ _ ?_)
  simp only [not_le]
  exact hh.trans (by norm_num)

end Juntas.Clock
