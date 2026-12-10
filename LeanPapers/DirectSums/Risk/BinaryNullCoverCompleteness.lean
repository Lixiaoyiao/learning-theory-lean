import LeanPapers.DirectSums.Risk.BinaryNullCoverCode
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Metrizable.Basic

/-! Every outer-null subset of Cantor space admits the cylinder code. -/

namespace LeanPapers.DirectSums.Risk

open Set MeasureTheory
open scoped ENNReal Classical BigOperators

noncomputable section

private def streamPrefix (x : ℕ → Bool) (n : ℕ) : List Bool := List.ofFn (fun i : Fin n => x i.val)

@[simp] private theorem streamPrefix_length (x : ℕ → Bool) (n : ℕ) : (streamPrefix x n).length = n := by
  simp [streamPrefix]

private theorem mem_streamPrefix {x y : ℕ → Bool} {n : ℕ} :
    y ∈ binaryWordCylinder (streamPrefix x n) ↔ ∀ i : Fin n, y i.val = x i.val := by
  unfold binaryWordCylinder
  constructor
  · intro h i
    have hi : i.val < (streamPrefix x n).length := by simpa only [streamPrefix_length] using i.isLt
    have h' := h ⟨i.val,hi⟩
    simpa only [streamPrefix,List.get_eq_getElem,List.getElem_ofFn] using h'
  · intro h i
    have hi : i.val < n := by simpa only [streamPrefix_length] using i.isLt
    simpa only [streamPrefix,List.get_eq_getElem,List.getElem_ofFn] using h ⟨i.val,hi⟩

private theorem streamPrefix_self (x : ℕ → Bool) (n : ℕ) : x ∈ binaryWordCylinder (streamPrefix x n) :=
  mem_streamPrefix.mpr (fun _ => rfl)

private theorem eq_streamPrefix {x : ℕ → Bool} {p : List Bool} (h : x ∈ binaryWordCylinder p) :
    p = streamPrefix x p.length := by
  apply List.ext_get (by simp only [streamPrefix_length])
  intro i hi hj
  refine (h ⟨i,hi⟩).symm.trans ?_
  simp only [streamPrefix,List.get_eq_getElem,List.getElem_ofFn]

private theorem streamPrefix_basis {U : Set (ℕ → Bool)} (ho : IsOpen U) {x : ℕ → Bool} (hx : x ∈ U) :
    ∃ n, binaryWordCylinder (streamPrefix x n) ⊆ U := by
  obtain ⟨F,u,hu,hU⟩ := isOpen_pi_iff.mp ho x hx
  let n := F.sup Nat.succ
  refine ⟨n,fun y hy => hU ?_⟩
  intro i hi
  have hiF : i ∈ F := hi
  have hin : i < n := Finset.le_sup (f := Nat.succ) hiF
  have hEq := (mem_streamPrefix.mp hy) ⟨i,hin⟩
  exact hEq.symm ▸ (hu i hiF).2

/-- The words of shortest length whose cylinders lie in the chosen open set. -/
private def minimalCylinderWords (U : Set (ℕ → Bool)) : Set (List Bool) :=
  {p | binaryWordCylinder p ⊆ U ∧ ∀ x ∈ binaryWordCylinder p,
    ∀ n < p.length, ¬ binaryWordCylinder (streamPrefix x n) ⊆ U}

private theorem minimalCylinderWords_cover {U : Set (ℕ → Bool)} (ho : IsOpen U) (x : ℕ → Bool) (hx : x ∈ U) :
    ∃ p ∈ minimalCylinderWords U, x ∈ binaryWordCylinder p := by
  have hn := streamPrefix_basis ho hx
  let n := Nat.find hn
  let p := streamPrefix x n
  have hp : x ∈ binaryWordCylinder p := streamPrefix_self x n
  refine ⟨p,⟨Nat.find_spec hn,?_⟩,hp⟩
  intro y hy m hm hSub
  have hmn : m < n := by simpa only [p,streamPrefix_length] using hm
  have hEq : streamPrefix x m = streamPrefix y m := by
    apply List.ext_get (by simp only [streamPrefix_length])
    intro i hi _
    have him : i < m := by simpa only [streamPrefix_length] using hi
    simp only [streamPrefix,List.get_eq_getElem,List.getElem_ofFn]
    exact ((mem_streamPrefix.mp hy) (⟨i,him.trans hmn⟩ : Fin n)).symm
  rw [← hEq] at hSub
  exact (Nat.find_min' hn hSub).not_gt hmn

private theorem minimalCylinderWords_disjoint (U : Set (ℕ → Bool)) :
    Set.PairwiseDisjoint (minimalCylinderWords U) binaryWordCylinder := by
  intro p hp q hq hpq
  apply Set.disjoint_left.mpr
  intro x hpx hqx
  change x ∈ binaryWordCylinder p at hpx
  change x ∈ binaryWordCylinder q at hqx
  have heP := eq_streamPrefix hpx
  have heQ := eq_streamPrefix hqx
  have hn : p.length ≠ q.length := by
    intro hel
    apply hpq
    exact heP.trans (hel ▸ heQ.symm)
  rcases lt_or_gt_of_ne hn with hlt|hgt
  · exact hq.2 x hqx p.length hlt (heP ▸ hp.1)
  · exact hp.2 x hpx q.length hgt (heQ ▸ hq.1)

/-- An open set is a disjoint union of prefix cylinders. Every finite
subfamily of those cylinders costs at most the measure of the open set. -/
theorem fairBinaryRealMeasure_open_prefix_cover {U : Set (ℕ → Bool)} (ho : IsOpen U) :
    ∃ A : Set (List Bool), (∀ x ∈ U, ∃ p ∈ A, x ∈ binaryWordCylinder p) ∧
      ∀ F : Finset (List Bool), (↑F : Set (List Bool)) ⊆ A → binaryCoverCost F ≤ fairBinaryRealMeasure U := by
  refine ⟨minimalCylinderWords U,fun x hx => minimalCylinderWords_cover ho x hx,fun F hF => ?_⟩
  have hd : Set.PairwiseDisjoint (↑F : Set (List Bool)) binaryWordCylinder :=
    fun _ hp _ hq hpq => minimalCylinderWords_disjoint U (hF hp) (hF hq) hpq
  have he := measure_biUnion_finset (μ := fairBinaryRealMeasure) hd
    (fun p _ => measurableSet_binaryWordCylinder p)
  simp_rw [fairBinaryRealMeasure_wordCylinder] at he
  unfold binaryCoverCost
  rw [← he]
  exact measure_mono (iUnion₂_subset fun p hp => (hF hp).1)

/-- The cylinder representation is complete for the fair Cantor null ideal,
including outer-null sets which are only given as arbitrary subsets. -/
theorem fairBinaryRealMeasure_null_iff_exists_code (N : Set (ℕ → Bool)) :
    fairBinaryRealMeasure N = 0 ↔ ∃ c, BinaryCoverValid c ∧ N ⊆ binaryCoveredSet c := by
  constructor
  · intro hN
    have hOuter (k : ℕ) : ∃ U : Set (ℕ → Bool), N ⊆ U ∧ IsOpen U ∧
        fairBinaryRealMeasure U < (1/2:ℝ≥0∞)^k :=
      N.exists_isOpen_lt_of_lt _ (by
        rw [hN]
        exact ENNReal.pow_pos (ENNReal.div_pos one_ne_zero ENNReal.ofNat_ne_top) _)
    choose U hNU hUO hUM using hOuter
    choose A hA hCost using fun k => fairBinaryRealMeasure_open_prefix_cover (hUO k)
    obtain ⟨c,hc⟩ := exists_binaryCover_code A
    refine ⟨c,?_,fun x hx => mem_iInter.mpr (fun k => ?_)⟩
    · intro k F hgt hEvery
      have hF : (↑F : Set (List Bool)) ⊆ A k := fun p hp => (hc k p).mp (hEvery p hp)
      exact hgt.not_ge ((hCost k F hF).trans (hUM k).le)
    · obtain ⟨p,hp,hx'⟩ := hA k x (hNU k hx)
      exact ⟨p,(hc k p).mpr hp,hx'⟩
  · rintro ⟨c,hc,hNC⟩
    exact measure_mono_null hNC (measure_binaryCoveredSet_eq_zero_of_valid hc)

end
end LeanPapers.DirectSums.Risk
