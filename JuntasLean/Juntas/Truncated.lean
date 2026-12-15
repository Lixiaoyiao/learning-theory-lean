import Juntas.Normalize
import Juntas.Channel
import Juntas.Clip
import Juntas.Chain

/-! Truncating and then normalizing is within the exact omitted mass,
before any rounding. Projection to an arbitrary finite output is free. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Juntas.Gaussian
open Numeric
variable {V : ℝ}

def rawTable (V : ℝ) (L : ℕ) (n : Small L) := raw V n.val

theorem raw_weight (V : ℝ) (L : ℕ) : Weights (rawTable V L) where
  nonneg _ := (exp_pos _).le
  unit := ⟨zeroSmall L,by simp [rawTable,raw,zeroSmall]⟩

def finiteGauss (V : ℝ) (L : ℕ) := (raw_weight V L).normalize

theorem in_range (L : ℕ) (z : ℤ) :
    z ∈ Icc (-(L:ℤ)) (L:ℤ) ↔ z.natAbs ≤ L := by
  rw [mem_Icc]; omega

theorem retained_mass (hv : 0 < V) (L : ℕ) :
    (∑ x : Small L, rawTable V L x) / Z V =
      1 - (D hv).prob (fun n => L < n.natAbs) := by
  let f (n : ℤ) := @ite ℝ (L < n.natAbs) (Classical.propDecidable _) 1 0
  have hf : Test f := fun x => by unfold f; split <;> norm_num
  have he := (D hv).mean_compl hf
  change _ = 1-(D hv).mean f
  rw [← he,Discrete.mean,tsum_eq_sum (s := Icc (-(L:ℤ)) (L:ℤ))]
  · unfold rawTable Small
    rw [sum_coe_sort _ (fun x => raw V x),sum_div]
    apply sum_congr rfl
    intro x hx
    have hh := (in_range L x).mp hx
    simp [D_w,f,not_lt.mpr hh]
  intro x hx
  rw [in_range] at hx
  simp [f,lt_of_not_ge hx]

theorem finite_close (hv : 0 < V) (h : 1 ≤ V) (L : ℕ)
    {Y : Type} [Fintype Y] (f : ℤ → Y) :
    Close (cutLoss V L) ((D hv).project f)
      ((finiteGauss V L).map (fun z => f z.val)) := by
  have he := retained_mass hv L
  have hu : 1-cutLoss V L ≤ (∑ x : Small L, rawTable V L x) / Z V := by
    rw [he]; exact sub_le_sub_left (tail hv h L) _
  have hz := Z_pos hv
  have ht := (raw_weight V L).positive
  refine Close.of_dominates (by unfold cutLoss; positivity) (fun y => ?_)
  let g (i : ℤ) := @ite ℝ (f i = y) (Classical.propDecidable _) ((D hv).w i) 0
  have hs : Summable g := (D hv).sumble.indicator {x | f x = y}
  have hh : (∑ i ∈ Icc (-(L:ℤ)) (L:ℤ), g i) ≤ ((D hv).project f).w y :=
    hs.sum_le_tsum _ (fun i _ => by unfold g; split; exact (D hv).nonneg _; exact le_rfl)
  refine le_trans ?_ hh
  rw [← sum_coe_sort _ g,Law.map_w,Law.prob,Law.mean,mul_sum]
  apply sum_le_sum
  intro i _
  by_cases hi : f i.val = y
  · simp only [hi,if_true,mul_one,g,D_w]
    refine le_trans (mul_le_mul_of_nonneg_right hu ((finiteGauss V L).nonneg _)) (le_of_eq ?_)
    change _ * (rawTable V L i / ∑ x, rawTable V L x) = rawTable V L i / Z V
    field_simp
  simp [g,hi]

end Juntas.Gaussian
