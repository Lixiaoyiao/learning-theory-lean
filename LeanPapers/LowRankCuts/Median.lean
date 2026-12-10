import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sort
import LeanPapers.LowRankCuts.Amplification

/-! Median-of-means with a finite-product probability bound. -/

namespace LeanPapers.LowRankCuts

def median {A : Type*} [LinearOrder A] (fallback : A) (xs : List A) : A :=
  (xs.mergeSort (fun a b => decide (a ≤ b))).getD (xs.length / 2) fallback

def sampleValues {Ω A : Type*} (f : Ω → A) : (n : ℕ) → Samples Ω n → List A
  | 0, _ => []
  | k + 1, z => f z.1 :: sampleValues f k z.2

noncomputable section

theorem sampleValues_length {Ω A : Type*} (f : Ω → A) (b : ℕ) (z : Samples Ω b) :
    (sampleValues f b z).length = b := by
  induction b with
  | zero => rfl
  | succ k ih =>
    change (f z.1 :: sampleValues f k z.2).length = _
    simp [ih]

theorem sampleSum_congr_on {X : Type*} (f g : X → ℝ) (n : ℕ) (z : Samples X n)
    (h : ∀ x ∈ sampleValues id n z, f x = g x) : sampleSum f n z = sampleSum g n z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f z.1 + sampleSum f n z.2 = g z.1 + sampleSum g n z.2
    have hz : f z.1 = g z.1 := h z.1 List.mem_cons_self
    rw [hz, ih z.2 (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem sampleValues_countP {Ω A : Type*} (f : Ω → A) (p : A → Prop) (b : ℕ)
    (z : Samples Ω b) :
    (by classical exact (sampleValues f b z).countP (fun a => decide (p a))) =
      failureCount (fun q => p (f q)) b z := by
  classical
  induction b with
  | zero => rfl
  | succ k ih =>
    change (f z.1 :: sampleValues f k z.2).countP (fun a => decide (p a)) =
      (if p (f z.1) then 1 else 0) + failureCount (fun q => p (f q)) k z.2
    rw [List.countP_cons, ih]
    simp [Nat.add_comm]

theorem median_failure_implies_many {xs : List ℝ} (hn : xs ≠ []) {μ t : ℝ}
    (hbad : t < |median 0 xs - μ|) :
    xs.length ≤ 2 * (xs.countP fun a => decide (t < |a - μ|)) := by
  let order := xs.mergeSort (fun a b => decide (a ≤ b))
  let p (a : ℝ) := decide (t < |a - μ|)
  let k := xs.length / 2
  have perm : order.Perm xs := List.mergeSort_perm _ _
  have hlen : order.length = xs.length := perm.length_eq
  have hn' : 0 < xs.length := List.length_pos_iff.mpr hn
  have hk : k < order.length := by dsimp [k]; omega
  have hsort : List.Pairwise (fun a b : ℝ => a ≤ b) order :=
    List.pairwise_mergeSort' _ _
  have hmono (i j : ℕ) (hi : i < order.length) (hj : j < order.length) (hij : i ≤ j) :
      order[i] ≤ order[j] := by
    rcases hij.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.mp hsort) i j hi hj h
  change t < |order.getD k 0 - μ| at hbad
  rw [List.getD_eq_getElem _ _ hk] at hbad
  have hcnt {ys : List ℝ} (hsub : List.Sublist ys order) (h : ∀ a ∈ ys, p a) :
      ys.length ≤ order.countP p := by
    have hcount : ys.countP p = ys.length := by
      rw [List.countP_eq_length_filter, List.filter_eq_self.mpr h]
    rw [← hcount]
    exact hsub.countP_le
  have hperm : order.countP p = xs.countP p := perm.countP_eq p
  change xs.length ≤ 2 * xs.countP p
  rw [← hperm, ← hlen]
  by_cases hlo : order[k] - μ < -t
  · have hl : (order.take (k + 1)).length ≤ order.countP p := by
      apply hcnt (List.take_sublist _ _)
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      simp only [List.length_take, Nat.lt_min] at hi
      rw [List.getElem_take]
      have ht := hmono i k hi.2 hk (by omega)
      unfold p
      exact decide_eq_true (by linarith [neg_le_abs (order[i]'hi.2 - μ)])
    simp only [List.length_take] at hl
    dsimp [k] at *
    omega
  · have hhi : t < order[k] - μ := by
      by_contra h
      exact (not_lt.mpr (abs_le.mpr ⟨le_of_not_gt hlo, le_of_not_gt h⟩)) hbad
    have hl : (order.drop k).length ≤ order.countP p := by
      apply hcnt (List.drop_sublist _ _)
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      have hi' : k + i < order.length := by simp only [List.length_drop] at hi; omega
      rw [List.getElem_drop]
      have ht := hmono k (k + i) hk hi' (by omega)
      unfold p
      exact decide_eq_true (by linarith [le_abs_self (order[k+i]'hi' - μ)])
    simp only [List.length_drop] at hl
    dsimp [k] at *
    omega

def medianOfMeans {Ω : Type*} (f : Ω → ℝ) (m b : ℕ)
    (z : Samples (Samples Ω m) b) : ℝ :=
  median 0 (sampleValues (sampleMean f m) b z)

theorem medianOfMeans_failure {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℝ) (hf : l2Sq f ≤ 1) {m b : ℕ} (hm : 0 < m) (hb : 0 < b)
    {t : ℝ} (ht : 0 < t) (hsize : 64 / t ^ 2 ≤ (m : ℝ)) :
    eventMass (fun z => t / 2 < |medianOfMeans f m b z - average f|) ≤ (19 / 32 : ℝ) ^ b := by
  classical
  refine (average_mono ?_).trans (covariance_block_majority_bound f hf hm ht hsize b)
  intro z
  unfold indicator
  by_cases h : t / 2 < |medianOfMeans f m b z - average f|
  · have hne : sampleValues (sampleMean f m) b z ≠ [] :=
      List.length_pos_iff.mp (by rwa [sampleValues_length])
    have hh := median_failure_implies_many hne h
    rw [sampleValues_length, sampleValues_countP] at hh
    simp [h, hh]
  · simp only [if_neg h]
    split_ifs <;> norm_num

end

end LeanPapers.LowRankCuts
