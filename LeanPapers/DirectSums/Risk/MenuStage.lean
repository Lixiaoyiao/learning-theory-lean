import LeanPapers.DirectSums.Risk.MenuTransfer
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The multiplicative-weights stage in Appendix B, Step 1. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

variable {E X Y : Type*} [Fintype E] [Nonempty E] [Fintype Y]

private def expertWeight (η : ℝ) (c : E → ℕ) (i : E) : ℝ :=
  Real.exp (η * (c i : ℝ))

private def expertTotal (η : ℝ) (c : E → ℕ) : ℝ :=
  ∑ i, expertWeight η c i

private theorem expertTotal_pos (η : ℝ) (c : E → ℕ) : 0 < expertTotal η c := by
  classical
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty

/-- Gibbs law of the candidate predictors after their integer reward counts. -/
def expertLaw (η : ℝ) (c : E → ℕ) : Law E where
  mass i := expertWeight η c i / expertTotal η c
  mass_nonneg i := div_nonneg (Real.exp_pos _).le (expertTotal_pos η c).le
  sum_mass := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ (expertTotal_pos η c).ne'

/-- Labels receiving at least α of the candidate probability at the query. -/
def thresholdMenu (predict : E → X → Y) (η α : ℝ) (c : E → ℕ) (x : X) : Finset Y :=
  Finset.univ.filter fun y => α ≤ ((expertLaw η c).map (fun i => predict i x)).mass y

omit [Nonempty E] in
private theorem filter_mass_card (p : Law Y) (α : ℝ) :
    ((Finset.univ.filter fun y => α ≤ p.mass y).card : ℝ) * α ≤ 1 := by
  let A := Finset.univ.filter fun y => α ≤ p.mass y
  change (A.card : ℝ) * α ≤ 1
  calc
    _ = ∑ _y ∈ A, α := by simp [nsmul_eq_mul]
    _ ≤ ∑ y ∈ A, p.mass y := Finset.sum_le_sum fun y hy => (Finset.mem_filter.mp hy).2
    _ ≤ ∑ y, p.mass y :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun y _ _ => p.mass_nonneg y)
    _ = 1 := p.sum_mass

theorem thresholdMenu_card_mul_le (predict : E → X → Y) (η α : ℝ) (c : E → ℕ) (x : X) :
    ((thresholdMenu predict η α c x).card : ℝ) * α ≤ 1 :=
  filter_mass_card ((expertLaw η c).map fun i => predict i x) α

omit [Nonempty E] in
/-- Reward a candidate only for a correct label omitted by both menus. -/
def menuReward (predict : E → X → Y) (old new : X → Finset Y) (z : X × Y) (i : E) : ℕ :=
  if predict i z.1 = z.2 ∧ z.2 ∉ old z.1 ∧ z.2 ∉ new z.1 then 1 else 0

omit [Fintype E] [Nonempty E] [Fintype Y] in
theorem menuReward_eq_zero_or_one (predict : E → X → Y) (old new : X → Finset Y)
    (z : X × Y) (i : E) :
    menuReward predict old new z i = 0 ∨ menuReward predict old new z i = 1 := by
  unfold menuReward
  split <;> simp

/-- The evolving reward counts. The rule at round t uses only earlier observations. -/
def menuStageCounts (predict : E → X → Y) (old : X → Finset Y)
    (η α : ℝ) (z : ℕ → X × Y) : ℕ → E → ℕ
  | 0 => fun _ => 0
  | t + 1 =>
    let c := menuStageCounts predict old η α z t
    fun i => c i + menuReward predict old (thresholdMenu predict η α c) (z t) i

theorem menuStageCounts_eq_of_prefix (predict : E → X → Y) (old : X → Finset Y)
    (η α : ℝ) {z z' : ℕ → X × Y} (t : ℕ) (h : ∀ j < t, z j = z' j) :
    menuStageCounts predict old η α z t = menuStageCounts predict old η α z' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [menuStageCounts, menuStageCounts, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)),
      h t (Nat.lt_succ_self t)]

private theorem menuReward_mean_le (predict : E → X → Y) (old : X → Finset Y)
    (η α : ℝ) (hα : 0 ≤ α) (c : E → ℕ) (z : X × Y) :
    (expertLaw η c).expect
      (fun i => (menuReward predict old (thresholdMenu predict η α c) z i : ℝ)) ≤ α := by
  classical
  by_cases hn : z.2 ∈ thresholdMenu predict η α c z.1
  · simpa [Law.expect, menuReward, hn] using hα
  · have hlt : ((expertLaw η c).map (fun i => predict i z.1)).mass z.2 < α := by
      by_contra! h
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    calc
      _ ≤ ((expertLaw η c).map (fun i => predict i z.1)).mass z.2 := by
        unfold Law.expect Law.map
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : predict i z.1 = z.2
        · by_cases ho : z.2 ∈ old z.1
          · simpa [menuReward, hi, ho] using (expertLaw η c).mass_nonneg i
          · simp [menuReward, hi, ho, hn]
        · simp [menuReward, hi]
      _ ≤ α := hlt.le

private theorem expertTotal_updated_le (predict : E → X → Y) (old : X → Finset Y)
    {η α : ℝ} (hη : 0 ≤ η) (hα : 0 ≤ α) (c : E → ℕ) (z : X × Y) :
    expertTotal η (fun i => c i + menuReward predict old (thresholdMenu predict η α c) z i) ≤
      expertTotal η c * Real.exp ((Real.exp η - 1) * α) := by
  classical
  let u (i : E) : ℕ := menuReward predict old (thresholdMenu predict η α c) z i
  let W := expertTotal η c
  let β := Real.exp η - 1
  have hβ : 0 ≤ β := by
    dsimp [β]
    exact sub_nonneg.mpr (by simpa using Real.exp_le_exp.mpr hη)
  have hrec (i : E) : expertWeight η (fun j => c j + u j) i =
      expertWeight η c i * (1 + β * (u i : ℝ)) := by
    rcases menuReward_eq_zero_or_one predict old (thresholdMenu predict η α c) z i with h | h
    · have h' : u i = 0 := h
      simp [expertWeight, h']
    · have h' : u i = 1 := h
      simp [expertWeight, h', Nat.cast_add, mul_add, Real.exp_add, β]
  have hnorm : (∑ i, expertWeight η c i * (u i : ℝ)) ≤ W * α := by
    have hm := menuReward_mean_le predict old η α hα c z
    change (∑ i, (expertWeight η c i / W) * (u i : ℝ)) ≤ α at hm
    have heq : (∑ i, (expertWeight η c i / W) * (u i : ℝ)) =
        (∑ i, expertWeight η c i * (u i : ℝ)) / W := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [heq] at hm
    simpa [mul_comm] using (div_le_iff₀ (expertTotal_pos η c)).mp hm
  calc
    _ = W + β * ∑ i, expertWeight η c i * (u i : ℝ) := by
      change (∑ i, expertWeight η (fun j => c j + u j) i) = _
      simp_rw [hrec, mul_add, mul_one, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ W * (1 + β * α) := by
      have hm := mul_le_mul_of_nonneg_left hnorm hβ
      linarith
    _ ≤ W * Real.exp (β * α) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (β * α)]) (expertTotal_pos _ _).le

/-- The deterministic cumulative omitted-hit reward bound of the weighted-menu stage. -/
theorem menuStage_reward_le (predict : E → X → Y) (old : X → Finset Y)
    {η α : ℝ} (hη : 0 < η) (hα : 0 ≤ α) (z : ℕ → X × Y) (T : ℕ) (f : E) :
    (menuStageCounts predict old η α z T f : ℝ) ≤
      (Real.log (Fintype.card E : ℝ) + (T : ℝ) * ((Real.exp η - 1) * α)) / η := by
  let c := menuStageCounts predict old η α z
  let β := (Real.exp η - 1) * α
  have hpos : 0 < (Fintype.card E : ℝ) := by exact_mod_cast Fintype.card_pos
  have hgrowth : ∀ t : ℕ, expertTotal η (c t) ≤ (Fintype.card E : ℝ) * Real.exp ((t : ℝ) * β) := by
    intro t
    induction t with
    | zero => simp [expertTotal, expertWeight, c, menuStageCounts, nsmul_eq_mul]
    | succ t ih =>
      calc
        _ ≤ expertTotal η (c t) * Real.exp β :=
          expertTotal_updated_le predict old hη.le hα (c t) (z t)
        _ ≤ ((Fintype.card E : ℝ) * Real.exp ((t : ℝ) * β)) * Real.exp β :=
          mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
        _ = _ := by
          rw [mul_assoc, ← Real.exp_add]
          push_cast
          congr 2
          ring
  have hf : expertWeight η (c T) f ≤ expertTotal η (c T) :=
    Finset.single_le_sum (f := expertWeight η (c T)) (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ f)
  have hlog : Real.log (expertWeight η (c T) f) ≤ Real.log ((Fintype.card E : ℝ) * Real.exp ((T : ℝ) * β)) :=
    Real.log_le_log (Real.exp_pos _) (hf.trans (hgrowth T))
  rw [expertWeight, Real.log_exp, Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  exact (le_div_iff₀ hη).mpr (by simpa [c, β, mul_comm] using hlog)

end LeanPapers.DirectSums.Risk

