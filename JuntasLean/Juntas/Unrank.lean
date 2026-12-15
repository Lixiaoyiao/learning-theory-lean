import Juntas.Hypergeom
import Juntas.BoundedDraw
import Juntas.FairSampling

/-! Uniform support sampling without listing all subsets. The index
is a single bounded draw and is decoded by a walk down Pascal's
triangle. The binomial update has one multiplication and one exact
division at each step. -/
open Finset
namespace Juntas.Sampling

def binom (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => binom n k * (n-k) / (k+1)

theorem binom_eq (n k : ℕ) : binom n k = n.choose k := by
  induction k with
  | zero => simp [binom]
  | succ k ih =>
    rw [binom,ih,← Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (by omega)]

variable {X : Type} [DecidableEq X]

def unrank : List X → ℕ → ℕ → Finset X
  | [],_,_ => ∅
  | a::xs,k,i =>
    let b := binom xs.length k
    if i < b then unrank xs k i else insert a (unrank xs (k-1) (i-b))

theorem valid {xs : List X} (hs : xs.Nodup) {k i : ℕ} (h : i < xs.length.choose k) :
    (∀ x ∈ unrank xs k i, x ∈ xs) ∧ (unrank xs k i).card = k := by
  induction xs generalizing i k with
  | nil =>
    have hk := Nat.choose_ne_zero_iff.mp (show ([] : List X).length.choose k ≠ 0 from
      (lt_of_le_of_lt (Nat.zero_le i) h).ne')
    simp at hk
    simp [unrank,hk]
  | cons a xs ih =>
    obtain ⟨ha,hx⟩ := List.nodup_cons.mp hs
    rw [List.length_cons] at h
    simp only [unrank,binom_eq]
    split
    · rename_i hi
      obtain ⟨h₁,h₂⟩ := ih hx hi
      exact ⟨fun x h => List.mem_cons_of_mem _ (h₁ x h),h₂⟩
    rename_i hi
    cases k with
    | zero => simp at h hi; omega
    | succ k =>
      rw [Nat.choose_succ_succ'] at h
      have ht : i-xs.length.choose (k+1) < xs.length.choose k := by omega
      obtain ⟨h₁,h₂⟩ := ih hx ht
      rw [Nat.succ_sub_one]
      constructor
      · intro x hh
        rcases mem_insert.mp hh with rfl|hh
        · simp
        exact List.mem_cons_of_mem _ (h₁ x hh)
      rw [card_insert_of_notMem (fun hm => ha (h₁ _ hm)),h₂]

theorem unrank_inj {xs : List X} (hs : xs.Nodup) (k i j : ℕ)
    (hi : i < xs.length.choose k) (hj : j < xs.length.choose k)
    (he : unrank xs k i = unrank xs k j) : i = j := by
  induction xs generalizing k i j with
  | nil =>
    have hh : ([] : List X).length.choose k ≤ 1 := by simpa using Nat.choose_le_two_pow 0 k
    omega
  | cons a xs ih =>
    obtain ⟨ha,hx⟩ := List.nodup_cons.mp hs
    rw [List.length_cons] at hi hj
    cases k with
    | zero => simp only [Nat.choose_zero_right] at hi hj; omega
    | succ k =>
      rw [Nat.choose_succ_succ'] at hi hj
      let b := xs.length.choose (k+1)
      have omitA (i) (h : i < b) : a ∉ unrank xs (k+1) i :=
        fun h' => ha ((valid hx h).1 a h')
      have incA (i) (h : i-b < xs.length.choose k) : a ∉ unrank xs k (i-b) :=
        fun h' => ha ((valid hx h).1 a h')
      simp only [unrank,binom_eq,Nat.succ_sub_one] at he
      split_ifs at he with hi' hj' hj'
      · exact ih hx _ _ _ hi' hj' he
      · exact (omitA i hi' (by rw [he]; simp)).elim
      · exact (omitA j hj' (by rw [← he]; simp)).elim
      have hi'₁ : i-b < xs.length.choose k := by unfold b; omega
      have hj'₁ : j-b < xs.length.choose k := by unfold b; omega
      have he' : unrank xs k (i-b) = unrank xs k (j-b) := by
        have hh := congrArg (fun z : Finset X => z.erase a) he
        change (insert a (unrank xs k (i-b))).erase a = (insert a (unrank xs k (j-b))).erase a at hh
        simpa only [erase_insert (incA i hi'₁),erase_insert (incA j hj'₁)] using hh
      have hh := ih hx _ _ _ hi'₁ hj'₁ he'
      unfold b at hh
      omega

end Juntas.Sampling
