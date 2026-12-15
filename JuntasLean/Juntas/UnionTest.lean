import Juntas.Condition
import Juntas.Bernoulli

/-! OR of randomized tests of the same data set. No independence of
the data or of the predictions across guesses is needed for the bounds. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas

variable {X I : Type} [Fintype I]
def orTest (p : I → X → ℝ) (x : X) := 1 - ∏ i, (1-p i x)

theorem orTest_valid {p : I → X → ℝ} (hp : ∀ i, Test (p i)) : Test (orTest p) := by
  intro x
  have hn (i) : 0 ≤ 1-p i x := sub_nonneg.mpr (hp i x).2
  have hu (i) : 1-p i x ≤ 1 := sub_le_self _ (hp i x).1
  exact ⟨sub_nonneg.mpr (prod_le_one (fun i _ => hn i) (fun i _ => hu i)),
    sub_le_self _ (prod_nonneg (fun i _ => hn i))⟩

theorem orTest_lower {p : I → X → ℝ} (hp : ∀ i, Test (p i)) (i : I) (x : X) :
    p i x ≤ orTest p x := by
  have hn (i) : 0 ≤ 1-p i x := sub_nonneg.mpr (hp i x).2
  have hu (i) : 1-p i x ≤ 1 := sub_le_self _ (hp i x).1
  have he : ∏ j ∈ univ.erase i, (1-p j x) ≤ 1 :=
    prod_le_one (fun j _ => hn j) (fun j _ => hu j)
  rw [orTest,← mul_prod_erase _ _ (mem_univ i)]
  linarith [mul_le_of_le_one_right (hn i) he]

theorem orTest_upper {p : I → X → ℝ} (hp : ∀ i, Test (p i)) (x : X) :
    orTest p x ≤ ∑ i, p i x := by
  suffices h : ∀ s : Finset I, 1 - ∏ i ∈ s, (1-p i x) ≤ ∑ i ∈ s, p i x from h univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    have hu : ∏ j ∈ s, (1-p j x) ≤ 1 := prod_le_one
      (fun j _ => sub_nonneg.mpr (hp j x).2) (fun j _ => sub_le_self _ (hp j x).1)
    nlinarith [(hp i x).1]

theorem orTest_mean [Fintype X] (μ : Law X) {p : I → X → ℝ} (hp : ∀ i, Test (p i))
    {ε : ℝ} (he : ∀ i, μ.mean (p i) ≤ ε) :
    μ.mean (orTest p) ≤ Fintype.card I * ε := by
  refine le_trans (μ.mean_mono (orTest_upper hp)) ?_
  rw [Law.mean_sum]
  exact (sum_le_sum (fun i _ => he i)).trans_eq (by simp)

end Juntas
