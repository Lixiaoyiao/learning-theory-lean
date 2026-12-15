import Juntas.DistanceRisk

/-! One prescribed position in the shell costs a factor w/k.
We keep a simpler factor 1/k in the lower bound. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Juntas.Decoding

def expectedFloor (q k l w : ℕ) :=
  ((q:ℝ)^l * exp (k*qaryEntropy q (w/k))) /
    ((q:ℝ)*(k:ℝ)*((k:ℝ)+1)*q^k)

theorem contains_index {w k : ℕ} (hw : 0 < w) (hk : 0 < k) :
    k.choose w ≤ k * (k-1).choose (w-1) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.succ_sub_one,Nat.succ_sub_one,Nat.add_one_mul_choose_eq]
  exact Nat.le_mul_of_pos_right _ (by omega)

variable {K J L : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J]
    [Fintype L] [DecidableEq L] (a : L) {w : ℕ}

def atIndex (w : ℕ) (i : J) (z : J → K) := (support z).card = w ∧ z i ≠ 0

theorem index_probability (i : J) (hw : 0 < w) :
    (Law.uniform (J → K)).prob (atIndex w i) =
      ((Fintype.card J-1).choose (w-1):ℝ) * ((Fintype.card K-1:ℕ):ℝ)^w /
         (Fintype.card K:ℝ)^Fintype.card J := by
  simpa only [atIndex,card_singleton,singleton_subset_iff,support_mem]
    using shell_probability (K := K) {i} (show ({i} : Finset J).card ≤ w by simpa using hw)

theorem estimate_expected (i : J) (hw : 0 < w) (hk : w < Fintype.card J) :
    expectedFloor (Fintype.card K) (Fintype.card J) (Fintype.card L) w ≤
      (chart a K).card * (Law.uniform (J → K)).prob (atIndex w i) := by
  let k := Fintype.card J
  let q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hn : 0 < k := hw.trans hk
  have hh := (shell_bounds hq hk).1
  have hu : exp (k*qaryEntropy q (w/k)) / (k+1:ℝ) ≤
      k*(((k-1).choose (w-1):ℝ)*((q-1:ℕ):ℝ)^w) := by
    rw [← mul_assoc]
    exact hh.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast contains_index hw hn) (by positivity))
  rw [index_probability _ hw,expectedFloor,← chart_card a]
  have he := (div_le_iff₀ (by positivity)).mp hu
  change ((chart a K).card:ℝ) * q * exp (k*qaryEntropy q (w/k)) /
    (q*(k:ℝ)*(k+1:ℝ)*q^k) ≤ (chart a K).card *
      (((k-1).choose (w-1):ℝ) * ((q-1:ℕ):ℝ)^w / q^k)
  have hq' : 0 < q := by omega
  rw [div_le_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left he (by positivity)) (le_of_eq ?_)
  field_simp

end Juntas.Decoding
