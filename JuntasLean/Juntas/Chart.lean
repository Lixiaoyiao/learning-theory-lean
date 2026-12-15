import Juntas.ChecksDistance
import Juntas.Hypergeom

/-! A single affine chart in projective space suffices for the lower
bound on the number of witnesses. Every pair of distinct chart points
gives two independent uniform syndrome words. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding
variable {K J L : Type} [Field K] [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]

def columnUnit (a : L) (z : K) (j : L) := if j = a then z else 0

theorem apply_column (v : L → K) (a : L) (z : K) :
    applyRows (columnUnit a z) v = v a * z := by simp [applyRows,columnUnit,mul_ite]

omit [Fintype J] [DecidableEq J] [DecidableEq L] in
theorem image_add (H H' : J → L → K) (v : L → K) :
    imageVector (H+H') v = imageVector H v + imageVector H' v := by
  funext i
  simp [imageVector,applyRows,mul_add,sum_add_distrib]

variable [Fintype K]
theorem uniform_word {v : L → K} (hv : v ≠ 0) :
    (Law.uniform (J → L → K)).map (fun H => imageVector H v) = Law.uniform _ := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hv
  change v a ≠ 0 at ha
  apply uniform_of_action
  intro y
  let M (i : J) := columnUnit a ((v a)⁻¹*y i)
  have he : imageVector M v = y := by
    funext i
    simp [imageVector,M,apply_column,ha]
  exact ⟨Equiv.addRight M,fun H => (image_add H M v).trans (by rw [he])⟩

variable [DecidableEq K]
def chart (a : L) (K : Type) [Field K] [Fintype K] [DecidableEq K] :=
  (univ : Finset (L → K)).filter (fun v => v a = 1)

theorem chart_card (a : L) :
    ((chart a K).card:ℝ) * Fintype.card K = (Fintype.card K:ℝ)^Fintype.card L := by
  have he := congrArg (fun μ => Law.w μ 1) (coordinate_uniform (G := K) a)
  dsimp only at he
  rw [Law.map_w,uniform_event,Fintype.card_subtype,Fintype.card_fun,Nat.cast_pow] at he
  change ((chart a K).card:ℝ) / _ = 1 / (Fintype.card K:ℝ) at he
  simpa using (div_eq_div_iff (by positivity) (by positivity)).mp he

theorem chart_nonzero {a : L} {v : L → K} (h : v ∈ chart a K) : v ≠ 0 := by
  rintro rfl
  simp [chart] at h

omit [Fintype K] [DecidableEq K] in
theorem chart_solve {a : L} {v z : L → K} (hv : v a = 1) (hz : z a = 1)
    (h : v ≠ z) (x y : K) :
    ∃ r : L → K, applyRows r v = x ∧ applyRows r z = y := by
  obtain ⟨b,hb⟩ := Function.ne_iff.mp h
  let t := (x-y)/(v b-z b)
  let r := columnUnit a (x-v b*t) + columnUnit b t
  have hr (w : L → K) (hw : w a = 1) : applyRows r w = x-v b*t + w b*t := by
    change applyRows (columnUnit _ _ + columnUnit _ _) _ = _
    rw [show applyRows (columnUnit a (x-v b*t) + columnUnit b t) w =
      applyRows (columnUnit a (x-v b*t)) w + applyRows (columnUnit b t) w from
        by simp [applyRows,mul_add,sum_add_distrib],apply_column,apply_column,hw,one_mul]
  refine ⟨r,by rw [hr v hv]; ring,?_⟩
  rw [hr z hz]
  have ht : t*(v b-z b) = x-y := div_mul_cancel₀ _ (sub_ne_zero.mpr hb)
  linear_combination -ht

theorem chart_pair {a : L} {v z : L → K} (hv : v ∈ chart a K)
    (hz : z ∈ chart a K) (h : v ≠ z) :
    (Law.uniform (J → L → K)).map (fun H => (imageVector H v,imageVector H z)) =
      Law.uniform _ := by
  apply uniform_of_action
  rintro ⟨x,y⟩
  choose M h₁ h₂ using fun i => chart_solve (mem_filter.mp hv).2 (mem_filter.mp hz).2 h (x i) (y i)
  have he₁ : imageVector M v = x := funext h₁
  have he₂ : imageVector M z = y := funext h₂
  refine ⟨Equiv.addRight M,fun H => ?_⟩
  simp [image_add,he₁,he₂]

end Juntas.Decoding
