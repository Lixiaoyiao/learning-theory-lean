import Juntas.Difference
import Mathlib.Data.ZMod.Basic

/-! The one-coordinate Gaussian estimates as tests of ring-valued draws. -/
noncomputable section
open Real
namespace Juntas.Gaussian
variable {U V : ℝ} (hu : 0 < U) (hv : 0 < V)
  {q : ℕ} [NeZero q]

def wrap (q : ℕ) [NeZero q] := (D hu).project (fun n => (n:ZMod q))
def cost (V : ℝ) := 12 * exp (-π*(V/6))

theorem cost_nonneg (V : ℝ) : 0 ≤ cost V := by unfold cost; positivity

theorem wrapped_sum (hw : 1 ≤ U*V/(U+V)) {f : ZMod q → ℝ} (hf : Test f) :
    |(wrap hu q).mean (fun a => (wrap hv q).mean (fun b => f (a+b))) -
      (wrap (add_pos hu hv) q).mean f| ≤ 6 * exp (-π * (U*V/(U+V))) := by
  have ht := ordinary_convolution hu hv hw
    (g := fun n => f (n:ZMod q)) (fun n => hf _)
  simp only [wrap,Discrete.mean_project,Function.comp_def]
  simpa only [Int.cast_add] using ht

theorem wrapped_selected (hU : 6 ≤ U) (hV : U ≤ V)
    {g : ZMod q → ZMod q → ℝ} (hg : ∀ s, Test (g s)) :
    |(wrap hu q).mean (fun a => (wrap hu q).mean (fun b =>
      (wrap hv q).mean (fun h => g (a+b) (a-b+h)))) -
      (wrap (show 0 < 2*U by positivity) q).mean (fun s =>
        (wrap (show 0 < 2*U+V by positivity) q).mean (fun y => g s y))| ≤ cost U := by
  have ht := smoothed_pair hu hv hU hV
    (g := fun s y => g (s:ZMod q) (y:ZMod q)) (fun s y => hg _ _)
  simp only [wrap,Discrete.mean_project,Function.comp_def]
  simpa only [Int.cast_add,Int.cast_sub,cost] using ht

theorem wrapped_unselected (hU : 6 ≤ U) {f : ZMod q → ℝ} (hf : Test f) :
    |(wrap hu q).mean (fun a => (wrap hu q).mean (fun b => f (a+b))) -
      (wrap (show 0 < 2*U by positivity) q).mean f| ≤ cost U := by
  have he : U*U/(U+U) = U/2 := by field_simp; ring
  have hh := wrapped_sum hu hu (by rw [he]; linarith) hf
  have h' : wrap (add_pos hu hu) q = wrap (show 0 < 2*U by positivity) q := by congr 1; ring
  rw [h',he] at hh
  unfold cost
  refine hh.trans ?_
  have hv' : exp (-π*(U/2)) ≤ exp (-π*(U/6)) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.mpr pi_pos.le))
  linarith [exp_pos (-π*(U/6))]

theorem wrapped_extra (hU : 6 ≤ U) (hV : U ≤ V) {f : ZMod q → ℝ} (hf : Test f) :
    |(wrap hu q).mean (fun a => (wrap hv q).mean (fun b => f (a+b))) -
      (wrap (add_pos hu hv) q).mean f| ≤ cost U := by
  have he : U/2 ≤ U*V/(U+V) := by rw [le_div_iff₀ (by positivity)]; nlinarith
  refine (wrapped_sum hu hv (by linarith) hf).trans ?_
  unfold cost
  have hf' : exp (-π*(U*V/(U+V))) ≤ exp (-π*(U/6)) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.mpr pi_pos.le))
  linarith [exp_pos (-π*(U/6))]

end Juntas.Gaussian
