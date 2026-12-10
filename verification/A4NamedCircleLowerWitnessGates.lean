import A4NamedCircleAsymptotic
import A4NamedCircleLowerCutNegation

/-! Countably many local counterexamples to a uniform rational lower
bound can be selected with disjoint measurable guards at each threshold. -/

open Lattice A4SectionRisk
open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.MeasurableEventGerm
open MeasureTheory Set Filter
open scoped Flypitch bSet Classical

noncomputable section

namespace A4MarkedCircle
private abbrev B (I : Type) := RandomRealProbabilityAlgebra I
private abbrev Name (I : Type) := RandomRationalName I
private abbrev Sample (I : Type) := I → ℕ → Bool

/-- The uniform lower property needs only a positive rational constant
at most one. The constants and sample sizes are all checked indices. -/
def uniformCircleLowerValue {I : Type} (T : Name I) : B I :=
  ⨆ η : {e : ℚ // 0 < e ∧ e ≤ 1}, ⨅ n : ℕ,
    riskLowerValue (markedCircleRiskNames T (n+1))
      (rationalNameTag ((η.val/2) * isolatedCircleMass n))

private theorem measurable_lower_partition {I : Type} (A : Set (Sample I)) (hA : MeasurableSet A)
    (bad : ℕ → B I) (hCover : (ofSet A hA : B I) ≤ ⨆ n : ℕ, bad n) :
    ∃ part : ℕ → Set (Sample I), ∃ hP : ∀ n, MeasurableSet (part n),
      (∀ n, part n ⊆ A) ∧ (∀ n, (ofSet (part n) (hP n) : B I) ≤ bad n) ∧
      (∀ᵐ ω ∂randomRealProductMeasure I, ω ∈ A → ∃ n, ω ∈ part n) ∧
      Pairwise (fun a b => Disjoint (part a) (part b)) := by
  have hReps (n : ℕ) : ∃ S : Set (Sample I), ∃ hS : MeasurableSet S,
      (ofSet S hS : B I) = bad n := by
    obtain ⟨S,hS,h⟩ := (bad n).property
    exact ⟨S,hS,Subtype.ext h⟩
  choose S hS eqS using hReps
  let part (n : ℕ) := A ∩ (S n \ ⋃ k : Fin n, S k.val)
  have hP (n : ℕ) : MeasurableSet (part n) :=
    hA.inter ((hS n).diff (MeasurableSet.iUnion (fun (k : Fin n) => hS k.val)))
  refine ⟨part,hP,fun n => inter_subset_left,?_,?_,?_⟩
  · intro n
    rw [← eqS n]
    exact (ofSet_le_iff (hP n) (hS n)).mpr (ae_of_all _ fun _ h => h.2.1)
  · have hUnion : (ofSet (⋃ n : ℕ, S n) (MeasurableSet.iUnion hS) : B I) = ⨆ n : ℕ, bad n := by
      rw [ofSet_iUnion S hS]
      exact iSup_congr eqS
    have hAE := (ofSet_le_iff hA (MeasurableSet.iUnion hS)).mp (hCover.trans_eq hUnion.symm)
    filter_upwards [hAE] with ω hω hIn
    have hEx : ∃ n, ω ∈ S n := mem_iUnion.mp (hω hIn)
    let n := Nat.find hEx
    refine ⟨n,hIn,Nat.find_spec hEx,?_⟩
    intro h
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    exact Nat.find_min hEx k.isLt hk
  · intro a b hab
    have point (a b : ℕ) (hlt : a < b) : Disjoint (part a) (part b) := by
      apply Set.disjoint_left.mpr
      intro ω ha hb
      exact hb.2.2 (mem_iUnion.mpr ⟨⟨a,hlt⟩,ha.2.1⟩)
    rcases lt_or_gt_of_ne hab with h | h
    · exact point a b h
    · exact (point b a h).symm

/-- At any countable schedule of positive rational thresholds, negating
the uniform lower bound produces measurable disjoint gates, and a
whole admissible rule valid on each gate. -/
theorem markedCircle_lowerFailure_measurable_gates {I : Type} (T : Name I)
    (A : Set (Sample I)) (hA : MeasurableSet A)
    (η : ℕ → ℚ) (hη : ∀ k, 0 < η k ∧ η k ≤ 1)
    (hNeg : (ofSet A hA : B I) ≤ (uniformCircleLowerValue T)ᶜ) :
    ∃ part : ℕ → ℕ → Set (Sample I), ∃ hP : ∀ k n, MeasurableSet (part k n),
    ∃ rule : ℕ → ℕ → Name I,
      (∀ k n, part k n ⊆ A) ∧
      (∀ k, ∀ᵐ ω ∂randomRealProductMeasure I, ω ∈ A → ∃ n, ω ∈ part k n) ∧
      (∀ k, Pairwise (fun a b => Disjoint (part k a) (part k b))) ∧
      (∀ k n, (ofSet (part k n) (hP k n) : B I) ≤ (markedCircleRiskNames T (n+1)).admissible (rule k n)) ∧
      (∀ k n (t : Name I) (m : ℕ), 0 < m →
        let d := markedCircleRiskNames T (n+1)
        (ofSet (part k n) (hP k n) : B I) ⊓ (t ∈ᴮ d.targets) ≤
          (d.below (rule k n) t (bSet.of_nat m) (rationalNameTag (η k * isolatedCircleMass n)))ᶜ) := by
  let lower (k n : ℕ) := riskLowerValue (markedCircleRiskNames T (n+1))
    (rationalNameTag ((η k/2) * isolatedCircleMass n))
  have hCover (k : ℕ) : (ofSet A hA : B I) ≤ ⨆ n : ℕ, (lower k n)ᶜ := by
    have hb : (⨅ n : ℕ, lower k n) ≤ uniformCircleLowerValue T := le_iSup_of_le ⟨η k,hη k⟩ le_rfl
    exact (hNeg.trans (compl_le_compl hb)).trans_eq compl_iInf
  choose part hP hSub hBound hOn hDisj using fun k =>
    measurable_lower_partition A hA (fun n => (lower k n)ᶜ) (hCover k)
  have ruleAt (k n : ℕ) :
      ∃ r : Name I, (ofSet (part k n) (hP k n) : B I) ≤ (markedCircleRiskNames T (n+1)).admissible r ∧
        ∀ (t : Name I) (m : ℕ), 0 < m →
        let d := markedCircleRiskNames T (n+1)
        (ofSet (part k n) (hP k n) : B I) ⊓ (t ∈ᴮ d.targets) ≤
          (d.below r t (bSet.of_nat m) (rationalNameTag (η k * isolatedCircleMass n)))ᶜ := by
    have hMass : 0 < isolatedCircleMass n := by unfold isolatedCircleMass; positivity
    have hLt : (η k / 2) * isolatedCircleMass n < η k * isolatedCircleMass n :=
      mul_lt_mul_of_pos_right (by linarith [(hη k).1]) hMass
    exact markedCircle_admissible_noGrid_of_not_lower T (n+1) hLt (hBound k n)
  choose rule hRule hGrid using ruleAt
  exact ⟨part,hP,rule,hSub,hOn,hDisj,hRule,hGrid⟩

#print axioms markedCircle_lowerFailure_measurable_gates

end A4MarkedCircle


