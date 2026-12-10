import LeanPapers.DirectSums.DSFiberProduct
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Weighted strict fiber bound

To bound average failures after projecting a product witness, give each marginal
row its multiplicity in that witness. In each directional fiber keep its
heaviest `k` rows. Applying Lemma D.1 to the nonempty weight layers proves
the required average bound directly.
-/

namespace LeanPapers.DirectSums.DS
open scoped BigOperators Classical

private theorem exists_heaviest {U : Type*} (S : Finset U) (w : U → ℕ) (k : ℕ) :
    ∃ T : Finset U, T ⊆ S ∧ T.card = min k S.card ∧
      ∀ x ∈ S, x ∉ T → ∀ y ∈ T, w x ≤ w y := by
  classical
  induction k generalizing S with
  | zero => exact ⟨∅, by simp⟩
  | succ k ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨m, hm, hw⟩ := Finset.exists_mem_eq_sup S hS w
      obtain ⟨T, hT, hc, hb⟩ := ih (S.erase m)
      refine ⟨insert m T, Finset.insert_subset hm (hT.trans (Finset.erase_subset _ _)), ?_, ?_⟩
      · have hmt : m ∉ T := fun h => Finset.notMem_erase _ _ (hT h)
        rw [Finset.card_insert_of_notMem hmt, hc, Finset.card_erase_of_mem hm]
        have hh := hS.card_pos
        omega
      · intro x hx hxm y hy
        have hxne : x ≠ m := fun he => hxm (by simp [he])
        have hxT : x ∉ T := fun h => hxm (Finset.mem_insert_of_mem h)
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hw ▸ Finset.le_sup hx
        · exact hb x (Finset.mem_erase.mpr ⟨hxne, hx⟩) hxT y hy
    · have hs := Finset.not_nonempty_iff_eq_empty.mp hS
      exact ⟨∅, by simp [hs]⟩

/-- The number of rejected rows above a threshold equals the excess of that
same thresholded fiber above its capacity. -/
private theorem card_heaviest_tail {U : Type*} [DecidableEq U] (S T : Finset U) (w : U → ℕ)
    (k t : ℕ) (hT : T ⊆ S) (hc : T.card = min k S.card)
    (hb : ∀ x ∈ S, x ∉ T → ∀ y ∈ T, w x ≤ w y) :
    ((S.filter fun x => t < w x) \ T).card = (S.filter fun x => t < w x).card - k := by
  classical
  let H := S.filter fun x => t < w x
  by_cases h : H ⊆ T
  · have hct : H.card ≤ k := (Finset.card_le_card h).trans (by omega)
    rw [Nat.sub_eq_zero_of_le hct]
    exact Finset.card_eq_zero.mpr (Finset.sdiff_eq_empty_iff_subset.mpr h)
  · obtain ⟨x, hx, hxT⟩ := Finset.not_subset.mp h
    have hhi := Finset.mem_filter.mp hx
    have hincl : T ⊆ H := fun y hy => Finset.mem_filter.mpr
      ⟨hT hy, hhi.2.trans_le (hb x hhi.1 hxT y hy)⟩
    have hproper : T ⊂ S :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hT, fun he => hxT (he ▸ hhi.1)⟩
    have hclt := Finset.card_lt_card hproper
    have heq : T.card = k := by omega
    rw [Finset.card_sdiff_of_subset hincl, heq]

variable {Y : Type*} {n : ℕ}

/-- A choice of the heaviest rows in every directional fiber. -/
structure FiberSelection (V : Finset (Fin (n + 1) → Y)) (w : (Fin (n + 1) → Y) → ℕ)
    (k : ℕ) where
  keep : Fin (n + 1) → (Fin n → Y) → Finset (Fin (n + 1) → Y)
  subset_fiber : ∀ i z, keep i z ⊆ deletionFiber V i z
  card_keep : ∀ i z, (keep i z).card = min k (deletionFiber V i z).card
  dominates : ∀ i z, ∀ x ∈ deletionFiber V i z, x ∉ keep i z →
    ∀ y ∈ keep i z, w x ≤ w y

noncomputable def heaviestFiberSelection (V : Finset (Fin (n + 1) → Y))
    (w : (Fin (n + 1) → Y) → ℕ) (k : ℕ) : FiberSelection V w k := by
  classical
  choose keep hs hc hd using fun i z => exists_heaviest (deletionFiber V i z) w k
  exact ⟨keep, hs, hc, hd⟩

private theorem sum_weight_layers {U : Type*} (V : Finset U) (w : U → ℕ) (T : ℕ)
    (hT : ∀ x ∈ V, w x ≤ T) :
    (∑ j ∈ Finset.range T, (V.filter (fun x => j < w x)).card) = ∑ x ∈ V, w x := by
  classical
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
  have heq : (Finset.range T).filter (fun j => j < w x) = Finset.range (w x) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun h => ⟨h.trans_le (hT x hx), h⟩⟩
  simp [heq]

private theorem rejected_count_eq_excess [DecidableEq (Fin (n + 1) → Y)] {V : Finset (Fin (n + 1) → Y)}
    {w : (Fin (n + 1) → Y) → ℕ} {k : ℕ}
    (s : FiberSelection V w k) (i : Fin (n + 1)) (t : ℕ) :
    (V.filter fun x => t < w x ∧ x ∉ s.keep i (deleteCoord i x)).card =
      directionExcess (V.filter fun x => t < w x) i k := by
  classical
  let H := V.filter fun x => t < w x
  let Q := V.filter fun x => t < w x ∧ x ∉ s.keep i (deleteCoord i x)
  have hUH (x : Fin (n + 1) → Y) (hx : x ∈ Q) :
      deleteCoord i x ∈ H.image (deleteCoord i) :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.1⟩)
  change Q.card = directionExcess H i k
  rw [Finset.card_eq_sum_card_fiberwise hUH, directionExcess]
  apply Finset.sum_congr rfl
  intro z _
  have heq₁ : Q.filter (fun x => deleteCoord i x = z) =
      (deletionFiber V i z).filter (fun x => t < w x) \ s.keep i z := by
    ext x
    by_cases hx : deleteCoord i x = z <;>
      simp [hx, Q, and_comm, and_left_comm, and_assoc]
  have heq₂ : deletionFiber H i z = (deletionFiber V i z).filter (fun x => t < w x) := by
    ext x
    simp [H, and_comm, and_left_comm]
  rw [heq₁, heq₂]
  exact card_heaviest_tail _ _ w k t (s.subset_fiber i z) (s.card_keep i z) (s.dominates i z)

/-- For nonzero weighted mass the average total rejected mass is strictly
below the dimension bound, written without fractions. -/
theorem weighted_strict_fiber_bound [DecidableEq (Fin (n + 1) → Y)] {V : Finset (Fin (n + 1) → Y)}
    {w : (Fin (n + 1) → Y) → ℕ} {k a : ℕ}
    (s : FiberSelection V w k) (hk : 0 < k)
    (hV : AtMost (↑V : Set (Fin (n + 1) → Y)) k a)
    (hw : ∃ x ∈ V, 0 < w x) :
    (∑ i, ∑ x ∈ V, if x ∈ s.keep i (deleteCoord i x) then 0 else w x) + a ≤
      a * ∑ x ∈ V, w x := by
  classical
  let T := V.sup w
  let H (t : ℕ) := V.filter fun x => t < w x
  have hT : ∀ x ∈ V, w x ≤ T := fun _ hx => Finset.le_sup hx
  have htpos : 0 < T := by
    obtain ⟨x, hx, h⟩ := hw
    exact h.trans_le (hT x hx)
  have reject (i : Fin (n + 1)) :
      (∑ x ∈ V, if x ∈ s.keep i (deleteCoord i x) then 0 else w x) =
        ∑ t ∈ Finset.range T, directionExcess (H t) i k := by
    let S := V.filter fun x => x ∉ s.keep i (deleteCoord i x)
    have hu : ∑ x ∈ S, w x = ∑ x ∈ V, if x ∈ s.keep i (deleteCoord i x) then 0 else w x := by
      simp [S, Finset.sum_filter, ite_not]
    rw [← hu, ← sum_weight_layers S w T (fun x hx => hT x (Finset.mem_filter.mp hx).1)]
    apply Finset.sum_congr rfl
    intro t _
    rw [← rejected_count_eq_excess s]
    have heq : S.filter (fun x => t < w x) =
        V.filter (fun x => t < w x ∧ x ∉ s.keep i (deleteCoord i x)) := by
      ext x
      simp [S, and_comm, and_left_comm]
    rw [heq]
  simp_rw [reject]
  rw [Finset.sum_comm, ← sum_weight_layers V w T hT, Finset.mul_sum]
  have hterm (t : ℕ) : (∑ i, directionExcess (H t) i k) + (if t = 0 then a else 0)
      ≤ a * (H t).card := by
    by_cases hN : (H t).Nonempty
    · have hb := strict_fiber_bound (H t) hN hk
        (fun m h => hV m (h.mono (fun _ hx => (Finset.mem_filter.mp hx).1)))
      have hc := Nat.sub_add_cancel (Finset.card_pos.mpr hN)
      calc
        _ ≤ a * ((H t).card - 1) + a := Nat.add_le_add hb (by split <;> omega)
        _ = _ := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, hc]
    · have he := Finset.not_nonempty_iff_eq_empty.mp hN
      have h0 : t ≠ 0 := by
        rintro rfl
        obtain ⟨x, hx, hxw⟩ := hw
        exact hN ⟨x, Finset.mem_filter.mpr ⟨hx, hxw⟩⟩
      simp [he, h0, directionExcess]
  have hsum := Finset.sum_le_sum (s := Finset.range T) (fun t _ => hterm t)
  rw [Finset.sum_add_distrib] at hsum
  have h0 : (∑ t ∈ Finset.range T, if t = 0 then a else 0) = a := by
    rw [Finset.sum_eq_single 0]
    · simp
    · exact fun _ _ ht => if_neg ht
    · simp [htpos]
  rw [h0] at hsum
  exact hsum

end LeanPapers.DirectSums.DS






