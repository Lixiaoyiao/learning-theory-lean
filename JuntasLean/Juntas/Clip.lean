import Juntas.GaussianTail
import Juntas.Wrapped
import Juntas.Rounding
import Mathlib.Data.Int.Interval

/-! Truncation to an integer interval with all discarded mass returned
to zero. The finite grid law can be sampled with one bounded draw. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Juntas

abbrev Small (L : ℕ) := ↥(Icc (-(L:ℤ)) (L:ℤ))

def zeroSmall (L : ℕ) : Small L := ⟨0,by simp⟩
theorem card_small (L : ℕ) : Fintype.card (Small L) = 2*L+1 := by
  rw [Fintype.card_coe,Int.card_Icc]
  omega

def clipInt (L : ℕ) (n : ℤ) : Small L :=
  if h : n.natAbs ≤ L then ⟨n,mem_Icc.mpr (by omega)⟩ else zeroSmall L

theorem clip_val {n : ℤ} {L : ℕ} (h : n.natAbs ≤ L) : (clipInt L n).val = n := by
  simp [clipInt,h]

theorem small_bound {L : ℕ} (x : Small L) : x.val.natAbs ≤ L := by
  obtain ⟨hh,hk⟩ := mem_Icc.mp x.property
  omega

theorem small_abs {L : ℕ} (x : Small L) : |x.val| ≤ (L:ℤ) := by
  rw [← Int.natCast_natAbs]
  exact_mod_cast small_bound x

namespace Gaussian
variable {V : ℝ} (hv : 0 < V)
def clipped (L : ℕ) := (D hv).project (clipInt L)
def cutLoss (V : ℝ) (L : ℕ) := 4 * exp (-π * L^2 / (2*V))

theorem clip_test (h : 1 ≤ V) (L : ℕ) {X : Type} [Fintype X] (f : ℤ → X) :
    Close (cutLoss V L) ((D hv).project f)
      ((clipped hv L).map (fun n => f n.val)) := by
  rw [clipped,Discrete.project_apply]
  refine ((D hv).couple_project _ _).weaken (le_trans ?_ (tail hv h L))
  unfold Discrete.prob Discrete.mean
  have ht (P : ℤ → Prop) : Test (fun n => if P n then (1:ℝ) else 0) :=
    fun x => by by_cases hp : P x <;> norm_num [hp]
  apply Summable.tsum_le_tsum _ ((D hv).sum_test (ht _)) ((D hv).sum_test (ht _))
  intro n
  apply mul_le_mul_of_nonneg_left _ ((D hv).nonneg _)
  by_cases hn : L < n.natAbs
  · simp only [if_pos hn]
    split <;> norm_num
  simp [hn,clip_val (le_of_not_gt hn)]

theorem grid_gauss (h : 1 ≤ V) (L N : ℕ) (hN : 0 < N) :
    ∃ ν : Law (Small L), Grid N ν ∧ ∀ q : ℕ, ∀ [NeZero q],
      Close (cutLoss V L + (2*L+1 : ℕ)/(N:ℝ))
        (wrap hv q) (ν.map (fun x => (x.val:ZMod q))) := by
  obtain ⟨ν,hν,he,_,_⟩ := grid_round (clipped hv L) (zeroSmall L) hN
  rw [card_small] at he
  exact ⟨ν,hν,fun q _ => (clip_test hv h L (fun z => (z:ZMod q))).trans (he.map _)⟩

end Gaussian
end Juntas
