import Juntas.TrialSets
import Juntas.Repeat
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Failure probabilities for the trial sets. All deletion tests on a
fixed set are covered by the same independence event. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Juntas.Decoding
variable {K N L D J O : Type} [Field K] [Fintype K] [DecidableEq K]
    [Fintype N] [Nonempty N] [DecidableEq N] [Fintype L] [DecidableEq L] [Fintype J]
    [Fintype D] [DecidableEq D]
    {m t w k : ℕ} [Nonempty (Weight N m)]

def columnFailure (Q d k m t : ℕ) := (t:ℝ)* ((Q:ℝ)^(m+k) / Q^d)
def hitFloor (n m w : ℕ) := (((m+1-w:ℕ):ℝ)/n)^w
def coverFailure (n k m w t : ℕ) := (k:ℝ)*exp (-(t:ℝ)*hitFloor n m w)

omit [Nonempty (Weight N m)] [Nonempty N] [DecidableEq L] in
theorem column_failure (Z : N → L → K) (hz : (active Z).card ≤ k)
    (U : Draws N m t) :
    (Law.uniform (N → D → K)).prob (fun A => ¬AllIndependent A Z U) ≤
      columnFailure (Fintype.card K) (Fintype.card D) k m t := by
  let P (j : Fin t) (A : N → D → K) :=
    ¬ IndependentOn K A ((U j).val ∪ active Z)
  have he (j) : (Law.uniform _).prob (P j) ≤
      (Fintype.card K:ℝ)^(m+k) / Fintype.card K ^ Fintype.card D := by
    refine le_trans (dependent_probability K (D → K) _) ?_
    rw [Fintype.card_fun,Nat.cast_pow]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    apply pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos)
    exact (card_union_le _ _).trans (Nat.add_le_add (weight_card _).le hz)
  refine le_trans (Law.prob_mono _ ?_) ((finite_union _ univ P (fun j _ => he j)).trans ?_)
  · intro A hn
    unfold AllIndependent at hn
    push Not at hn
    obtain ⟨j,hj⟩ := hn
    exact ⟨j,mem_univ _,hj⟩
  rw [card_univ,Fintype.card_fin,columnFailure]

omit [Fintype K] [DecidableEq L] in
theorem missed_failure (e : Arrangement J O N) {H : J → L → K} (hc : Covers H w)
    (hw : w ≤ m) (hz : (active (place e H)).card ≤ k) (t : ℕ) :
    ((Law.uniform (Weight N m)).iid t).prob (fun U => ¬Reached (place e H) U) ≤
      coverFailure (Fintype.card N) k m w t := by
  let Z := place e H
  let μ := Law.uniform (Weight N m)
  let P (i : N) (U : Draws N m t) := ¬∃ v : L → K, v ≠ 0 ∧ imageVector Z v i ≠ 0 ∧
    ∃ j, support (imageVector Z v) ⊆ (U j).val
  have he (i : N) (hi : i ∈ active Z) : (μ.iid t).prob (P i) ≤
      exp (-(t:ℝ)*hitFloor (Fintype.card N) m w) := by
    obtain ⟨v,hv,he,hn⟩ := Covers.exists_at e hc hi
    let S := support (imageVector Z v)
    let hit (u : Weight N m) := S ⊆ u.val
    have hp : hitFloor (Fintype.card N) m w ≤ μ.prob hit := by
      unfold hitFloor
      rw [← he]
      exact hit_probability _ (he.le.trans hw)
    refine le_trans ((μ.iid t).prob_mono (Q := fun U => ¬∃ j, hit (U j))
      (fun _ h hh => h ⟨v,hv,hn,hh⟩)) ?_
    rw [Law.prob_not,Law.exists_trials,sub_sub_cancel,neg_mul,← mul_neg,exp_nat_mul]
    refine pow_le_pow_left₀ (sub_nonneg.mpr (μ.prob_le_one hit)) ?_ _
    linarith [Real.add_one_le_exp (-hitFloor (Fintype.card N) m w)]
  refine le_trans (Law.prob_mono _ ?_) ((finite_union _ (active Z) P he).trans ?_)
  · intro U hu
    by_contra hn
    apply hu
    intro i hi
    exact of_not_not (fun h => hn ⟨i,hi,h⟩)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hz) (exp_pos _).le

end Juntas.Decoding
