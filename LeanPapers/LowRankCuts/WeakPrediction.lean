import LeanPapers.LowRankCuts.Basic

/-!
The deterministic inequalities in Lemma A.1. The end-to-end theorem takes
certificates for the cut losses, projection identity, and final estimation error.
-/

namespace LeanPapers.LowRankCuts

noncomputable section

variable {Ω : Type*} [Fintype Ω]

def clip (t : ℝ) : ℝ := max (-1) (min 1 t)

theorem abs_clip_le_one (x : ℝ) : |clip x| ≤ 1 := by
  apply abs_le.mpr
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clip_of_abs_le_one {x : ℝ} (h : |x| ≤ 1) : clip x = x := by
  rcases abs_le.mp h with ⟨hl, hu⟩
  unfold clip
  rw [min_eq_right hu, max_eq_right hl]

theorem abs_clip_sub_clip_le (x y : ℝ) : |clip x - clip y| ≤ |x - y| := by
  apply abs_le.mpr
  have h₁ := le_abs_self (x - y)
  have h₂ := neg_le_abs (x - y)
  unfold clip
  simp only [min_def, max_def]
  split_ifs <;> constructor <;> linarith

theorem abs_half_sub_clip_le (x : ℝ) : |x / 2 - clip (x / 2)| ≤ x ^ 2 / 16 := by
  unfold clip
  simp only [max_def, min_def]
  split_ifs <;> rw [abs_le] <;> constructor <;>
    nlinarith [sq_nonneg x, sq_nonneg (x - 4), sq_nonneg (x + 4)]

theorem correlation_comm (f h : Ω → ℝ) : correlation f h = correlation h f := by
  unfold correlation
  simp only [mul_comm]

theorem correlation_sub_right (f g h : Ω → ℝ) :
    correlation f (fun z => g z - h z) = correlation f g - correlation f h := by
  simp only [correlation, mul_sub, average_sub]

/-- Separate the rank-certificate pairing from the error of its cut approximant. -/
theorem cut_pairing_budget {discarded witness approx : Ω → ℝ} {cost ζ : ℝ}
    (hpair : |correlation discarded approx| ≤ cost) (hd : l2Norm discarded ≤ 1)
    (happrox : l2Norm (fun z => witness z - approx z) ≤ ζ) :
    |correlation discarded witness| ≤ cost + ζ := by
  have hcs := abs_correlation_le discarded (fun z => witness z - approx z)
  have hnonneg : 0 ≤ l2Norm (fun z => witness z - approx z) := Real.sqrt_nonneg _
  have hprod := mul_le_mul hd happrox hnonneg (by norm_num : (0 : ℝ) ≤ 1)
  rw [correlation_sub_right] at hcs
  have hdif : |correlation discarded witness - correlation discarded approx| ≤ ζ := by
    exact hcs.trans (by simpa only [one_mul] using hprod)
  calc
    _ ≤ |correlation discarded witness - correlation discarded approx| +
        |correlation discarded approx| := by
      simpa only [sub_add_cancel] using
        abs_add_le (correlation discarded witness - correlation discarded approx)
          (correlation discarded approx)
    _ ≤ _ := by linarith

theorem l2Sq_sub_scaled (u v : Ω → ℝ) (t : ℝ) :
    l2Sq (fun z => u z - t * v z) =
      l2Sq u - 2 * t * correlation u v + t ^ 2 * l2Sq v := by
  have h : (fun z => (u z - t * v z) ^ 2) =
      (fun z => u z ^ 2 - (2 * t) * (u z * v z) + t ^ 2 * v z ^ 2) := by
    funext z
    ring
  unfold correlation l2Sq
  rw [h, average_add, average_sub, average_const_mul, average_const_mul]

theorem average_abs_le_l2Norm [Nonempty Ω] (u : Ω → ℝ) :
    average (fun z => |u z|) ≤ l2Norm u := by
  let t := average (fun z => |u z|)
  have ht : 0 ≤ t := average_nonneg fun _ => abs_nonneg _
  have h₀ := l2Sq_nonneg (fun z => |u z| - t * (fun _ => (1 : ℝ)) z)
  rw [l2Sq_sub_scaled] at h₀
  have h₁ : l2Sq (fun z => |u z|) = l2Sq u := by simp [l2Sq, sq_abs]
  have h₂ : correlation (fun z => |u z|) (fun _ => (1 : ℝ)) = t := by
    simp [correlation, t]
  have h₃ : l2Sq (fun _ : Ω => (1 : ℝ)) = 1 := by simp [l2Sq, average_const]
  rw [h₁, h₂, h₃, ← l2Norm_sq] at h₀
  apply (sq_le_sq₀ ht (Real.sqrt_nonneg _)).mp
  change t ^ 2 ≤ l2Norm u ^ 2
  nlinarith

theorem projection_normSq_lower {u v : Ω → ℝ} {B γ : ℝ} (hB : 0 < B) (hγ : 0 ≤ γ)
    (hv : l2Norm v ≤ B) (hedge : γ / 2 ≤ correlation u v) :
    γ ^ 2 / (4 * B ^ 2) ≤ l2Sq u := by
  let t := γ / (2 * B ^ 2)
  have ht : 0 ≤ t := by positivity
  have h₀ := l2Sq_nonneg (fun z => u z - t * v z)
  rw [l2Sq_sub_scaled] at h₀
  have hb : l2Sq v ≤ B ^ 2 := by
    rw [← l2Norm_sq]
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) hB.le).mpr hv
  have h₁ := mul_le_mul_of_nonneg_left hedge (show 0 ≤ 2 * t by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hb (sq_nonneg t)
  have h₃ : 2 * t * (γ / 2) - t ^ 2 * B ^ 2 = γ ^ 2 / (4 * B ^ 2) := by
    dsimp [t]
    field_simp; ring
  linarith

theorem clip_estimate_edge [Nonempty Ω] {g u uHat : Ω → ℝ} (hg : IsBounded g)
    (hprojection : correlation g u = l2Sq u) :
    (7 / 16) * l2Sq u - l2Norm (fun z => u z - uHat z) / 2 ≤
      correlation g (fun z => clip (uHat z / 2)) := by
  have hpoint (z : Ω) :
      g z * (u z / 2) - (u z ^ 2 / 16 + |u z - uHat z| / 2) ≤
        g z * clip (uHat z / 2) := by
    have hdiff : |u z / 2 - clip (uHat z / 2)| ≤ u z ^ 2 / 16 + |u z - uHat z| / 2 := by
      calc
        _ ≤ |u z / 2 - clip (u z / 2)| + |clip (u z / 2) - clip (uHat z / 2)| := by
          convert abs_add_le (u z / 2 - clip (u z / 2))
            (clip (u z / 2) - clip (uHat z / 2)) using 1; ring_nf
        _ ≤ u z ^ 2 / 16 + |u z / 2 - uHat z / 2| :=
          add_le_add (abs_half_sub_clip_le _) (abs_clip_sub_clip_le _ _)
        _ = _ := by rw [← sub_div, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hmul : g z * (u z / 2 - clip (uHat z / 2)) ≤ |u z / 2 - clip (uHat z / 2)| := by
      calc
        _ ≤ |g z * (u z / 2 - clip (uHat z / 2))| := le_abs_self _
        _ = |g z| * |u z / 2 - clip (uHat z / 2)| := abs_mul _ _
        _ ≤ _ := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (hg z) (abs_nonneg (u z / 2 - clip (uHat z / 2)))
    linarith
  have h := average_mono hpoint
  simp_rw [div_eq_mul_inv, ← mul_assoc] at h
  rw [average_sub, average_add, average_mul_const, average_mul_const, average_mul_const] at h
  change correlation g u * 2⁻¹ - (l2Sq u * 16⁻¹ + _ * 2⁻¹) ≤ _ at h
  rw [hprojection] at h
  have habs := average_abs_le_l2Norm (fun z => u z - uHat z)
  change _ ≤ correlation g (fun z => clip (uHat z / 2))
  change _ ≤ correlation g (fun z => clip (uHat z / 2)) at h
  norm_num at h
  linarith

theorem telescoping_correlation_loss (u : ℕ → Ω → ℝ) (v : Ω → ℝ)
    (m : ℕ) (loss : ℝ)
    (h : ∀ j < m, correlation (u j) v - correlation (u (j + 1)) v ≤ loss) :
    correlation (u 0) v - (m : ℝ) * loss ≤ correlation (u m) v := by
  induction m with
  | zero => simp
  | succ j ih =>
    have hprev := ih (fun i hi => h i (by omega))
    have hnew := h j (by omega)
    push_cast
    linarith

theorem weak_prediction_of_certified_sweep [Nonempty Ω]
    {g v uHat : Ω → ℝ} (u : ℕ → Ω → ℝ) (m : ℕ) (loss : ℝ)
    {B γ : ℝ} (hB : 0 < B) (hγ : 0 < γ) (hg : IsBounded g)
    (hv : l2Norm v ≤ B) (hedge : γ ≤ correlation g v)
    (hstart : u 0 = g) (hbudget : (m : ℝ) * loss ≤ γ / 2)
    (hcut : ∀ j < m, correlation (u j) v - correlation (u (j + 1)) v ≤ loss)
    (hprojection : correlation g (u m) = l2Sq (u m))
    (hestimate : l2Norm (fun z => u m z - uHat z) ≤ γ ^ 2 / (64 * B ^ 2)) :
    IsBounded (fun z => clip (uHat z / 2)) ∧
      γ ^ 2 / (64 * B ^ 2) ≤ correlation g (fun z => clip (uHat z / 2)) := by
  refine ⟨fun z => abs_clip_le_one _, ?_⟩
  have ht := telescoping_correlation_loss u v m loss hcut
  rw [hstart] at ht
  have hlower := projection_normSq_lower hB hγ.le hv
    (show γ / 2 ≤ correlation (u m) v by linarith)
  have hclip := clip_estimate_edge (uHat := uHat) hg hprojection
  have hpositive : 0 ≤ γ ^ 2 / (64 * B ^ 2) := by positivity
  have hscale : γ ^ 2 / (4 * B ^ 2) = 16 * (γ ^ 2 / (64 * B ^ 2)) := by
    ring
  rw [hscale] at hlower
  linarith

end

end LeanPapers.LowRankCuts
