import Juntas.Coset
import Juntas.DiscreteTools

/-! Conditional law of the difference given the sum. The third term
removes the parity obstruction, without assuming independence of the
unperturbed sum and difference. -/
noncomputable section
open Real
namespace Juntas.Gaussian
variable {U V : ℝ} (hu : 0 < U) (hv : 0 < V)

def sumIndex := ((D hu).product (D hu)).reindex (Discrete.totalShift id)

def difference (s : ℤ) :=
  coset (show 0 < 2*U by positivity) (by decide : (2:ℤ) ≠ 0) (-s)

theorem sumIndex_weight (s i : ℤ) :
    (sumIndex hu).w (s,i) =
      (raw (2*U) s / (Z U * Z U)) * raw (2*U) (location 2 (-s) i) := by
  change (D hu).w i * (D hu).w (s-i) = _
  rw [D_w,D_w,div_mul_div_comm,div_mul_eq_mul_div]
  congr 1
  unfold raw location
  rw [← exp_add,← exp_add]
  push_cast
  congr 1
  ring

theorem conditional_difference (s i : ℤ) :
    (sumIndex hu).w (s,i) = (sumIndex hu).marginal.w s * (difference hu s).w i := by
  have hz := partition_pos (show 0 < 2*U by positivity) (by decide : (2:ℤ) ≠ 0) (-s)
  rw [Discrete.marginal]
  change (sumIndex hu).w (s,i) = (∑' n, (sumIndex hu).w (s,n)) *
    (raw (2*U) (location 2 (-s) i) / partition (2*U) 2 (-s))
  simp_rw [sumIndex_weight,tsum_mul_left]
  change _ = _ * partition (2*U) 2 (-s) * _
  field_simp

theorem joint_difference {f : ℤ → ℤ → ℝ} (hf : ∀ s, Test (f s)) :
    (D hu).mean (fun a => (D hu).mean (fun b => f (a+b) (a-b))) =
      (sumIndex hu).marginal.mean (fun s =>
        (difference hu s).mean (fun i => f s (location 2 (-s) i))) := by
  let g := fun z : ℤ × ℤ => f (z.1 + z.2) (z.1-z.2)
  let g' := fun z : ℤ × ℤ => f z.1 (location 2 (-z.1) z.2)
  have hg : Test g := fun _ => hf _ _
  have hg' : Test g' := fun _ => hf _ _
  have he : g ∘ Discrete.totalShift id = g' := by
    funext p
    simp [g,g',Discrete.totalShift,location]
    congr 1
    ring
  refine Eq.trans ((D hu).mean_product (D hu) hg).symm ?_
  rw [← Discrete.reindex_mean _ (Discrete.totalShift id),he]
  exact Discrete.cond_mean _ _ (conditional_difference hu) hg'

theorem smooth_difference (hw : 1 ≤ effective (2*U) V 2)
    {g : ℤ → ℤ → ℝ} (hg : ∀ s, Test (g s)) :
    |(D hu).mean (fun a => (D hu).mean (fun b =>
      (D hv).mean (fun h => g (a+b) (a-b+h)))) -
      (sumIndex hu).marginal.mean (fun s =>
        (D (show 0 < 2*U+V by positivity)).mean (fun y => g s y))| ≤
        6 * exp (-π * effective (2*U) V 2) := by
  let f (s x : ℤ) := (D hv).mean (fun h => g s (x+h))
  have hf (s) : Test (f s) := fun _ => (D hv).test_mean (fun _ => hg _ _)
  rw [joint_difference hu hf]
  apply Discrete.test_diff
  · exact fun s => (difference hu s).test_mean fun _ => hf _ _
  · exact fun _ => Discrete.test_mean _ (fun _ => hg _ _)
  intro s
  exact convolution_test (show 0 < 2*U by positivity) hv (by decide : (2:ℤ) ≠ 0) (-s) hw (hg s)

theorem smoothed_pair (hU : 6 ≤ U) (hV : U ≤ V) {g : ℤ → ℤ → ℝ} (hg : ∀ s, Test (g s)) :
    |(D hu).mean (fun a => (D hu).mean (fun b =>
      (D hv).mean (fun h => g (a+b) (a-b+h)))) -
      (D (show 0 < 2*U by positivity)).mean (fun s =>
        (D (show 0 < 2*U+V by positivity)).mean (fun y => g s y))| ≤
        12 * exp (-π * (U/6)) := by
  have h₁ : U/6 ≤ effective (2*U) V 2 := by
    rw [effective,le_div_iff₀ (by positivity)]
    push_cast
    nlinarith
  have h₂ : U/6 ≤ U*U/(U+U) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  let f s := (D (show 0 < 2*U+V by positivity)).mean (fun y => g s y)
  have ht : Test f := fun s => Discrete.test_mean _ (hg s)
  have he := ordinary_convolution hu hu (by linarith) ht
  have hsum : (sumIndex hu).marginal.mean f =
      (D hu).mean (fun a => (D hu).mean (fun b => f (a+b))) :=
    Discrete.sum_mean _ _ id ht
  have h₃ : D (add_pos hu hu) = D (show 0 < 2*U by positivity) := by
    congr 1
    ring
  rw [← hsum,h₃] at he
  have hh := smooth_difference hu hv (by linarith) hg
  refine le_trans (abs_sub_le _ ((sumIndex hu).marginal.mean f) _) ?_
  refine le_trans (add_le_add hh he) ?_
  have hle (x : ℝ) (hx : U/6 ≤ x) : exp (-π * x) ≤ exp (-π * (U/6)) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx (neg_nonpos.mpr pi_pos.le))
  linarith [hle _ h₁,hle _ h₂]

end Juntas.Gaussian
