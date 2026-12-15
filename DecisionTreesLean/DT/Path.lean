import DT.Tree

/-! COLT Lemmas 4 and 15. Counts are unnormalised. The ambient measure is
the uniform measure on the *entire* Boolean cube. -/
namespace DT
open Finset

variable {I E M : Type}

structure Term (I : Type) where
  dom : Finset I
  val : Cube I

def Term.holds (a : Term I) (x : Cube I) := ∀ i ∈ a.dom, x i = a.val i

def Covers (hit : E → M → Prop) (s : Finset M) := ∀ e, ∃ m ∈ s, hit e m

structure Encoding (I E M : Type) where
  term : E → Term I
  hit : E → M → Prop
  charge : I → Bool → M
  conflict : ∀ e i, i ∈ (term e).dom → ∀ b, b ≠ (term e).val i → hit e (charge i b)

namespace Encoding

variable (d : Encoding I E M)

noncomputable def target (x : Cube I) : Bool := by
  classical
  exact decide (∃ e, (d.term e).holds x)

@[simp] theorem target_iff {x : Cube I} : d.target x = true ↔ ∃ e, (d.term e).holds x := by
  classical
  simp [target]

variable [DecidableEq I] [DecidableEq M]

def markers (t : Tree I Bool) (x : Cube I) :=
  (t.path x).image fun i => d.charge i (x i)

theorem markers_le (t : Tree I Bool) (x : Cube I) :
    (d.markers t x).card ≤ (t.path x).card := card_image_le

theorem no_cover {t : Tree I Bool} {x : Cube I} (h : ¬ Covers d.hit (d.markers t x)) :
    ∃ e, ∀ i ∈ t.path x, i ∈ (d.term e).dom → x i = (d.term e).val i := by
  by_contra! bad
  apply h
  intro e
  obtain ⟨i, hi, hi', hn⟩ := bad e
  exact ⟨_, mem_image_of_mem (fun j => d.charge j (x j)) hi, d.conflict e i hi' (x i) hn⟩

end Encoding

variable [DecidableEq I] [Fintype I]

def ones (f : Cube I → Bool) : ℕ := (univ.filter (fun x => f x = true)).card

def errors (f : Cube I → Bool) (t : Tree I Bool) : ℕ :=
  (univ.filter (fun x => t.eval x ≠ f x)).card

theorem box_union_le (s u : Finset I) (x y : Cube I) {W : ℕ} (hw : u.card ≤ W) :
    (box s x).card ≤ (box (s ∪ u) y).card * 2 ^ W := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 ^ s.card by positivity)
  rw [card_box, ← card_box (s ∪ u) y, mul_assoc, ← pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    ((card_union_le ..).trans (by omega)))

variable [DecidableEq M] (d : Encoding I E M) (t : Tree I Bool) {W : ℕ}

/-- A term still compatible at a zero leaf costs at least a 2⁻ᵂ fraction
of that leaf in errors. There is no union bound over terms here. -/
theorem compatible_cost (hw : ∀ e, (d.term e).dom.card ≤ W) (x : Cube I)
    (hz : t.eval x = false) (hc : ¬ Covers d.hit (d.markers t x)) :
    (cell t (t.trace x)).card ≤
      ((cell t (t.trace x)).filter fun y => t.eval y ≠ d.target y).card * 2 ^ W := by
  obtain ⟨e, he⟩ := d.no_cover hc
  let a := d.term e
  let z : Cube I := fun i => if i ∈ t.path x then x i else a.val i
  have hs : box (t.path x ∪ a.dom) z ⊆
      (cell t (t.trace x)).filter (fun y => t.eval y ≠ d.target y) := by
    intro y hy
    have hxy : t.trace y = t.trace x := by
      apply (t.trace_iff x y).mpr
      intro i hi
      exact (mem_box.mp hy i (mem_union_left _ hi)).trans (if_pos hi)
    have ht : d.target y = true := by
      apply d.target_iff.mpr
      refine ⟨e, ?_⟩
      intro i hi
      rw [mem_box.mp hy i (mem_union_right _ hi)]
      by_cases h : i ∈ t.path x
      · exact (if_pos h).trans (he i h hi)
      · exact if_neg h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hxy⟩,
      by rw [(t.same x y hxy).1, hz, ht]; decide⟩
  calc
    _ = (box (t.path x) x).card := by rw [cell_eq]
    _ ≤ _ := (box_union_le (t.path x) a.dom x z (hw e)).trans
      (Nat.mul_le_mul_right _ (card_le_card hs))

private theorem sum_cell_count (p : Cube I → Prop) [DecidablePred p] :
    (∑ z ∈ univ.image t.trace, ((cell t z).filter p).card) = (univ.filter p).card := by
  simp_rw [card_filter]
  exact sum_cells t _

/-- Absence of a short covering zero leaf forces the quantitative mass inequality. -/
theorem path_count (hw : ∀ e, (d.term e).dom.card ≤ W) (k : ℕ)
    (no : ∀ x, t.eval x = false → Covers d.hit (d.markers t x) → k ≤ (t.path x).card) :
    Fintype.card (Cube I) * 2^k ≤
      (ones d.target + (1 + 2^W) * errors d.target t) * 2^k +
      t.leaves * Fintype.card (Cube I) := by
  let N := Fintype.card (Cube I)
  let pos := fun z => ((cell t z).filter fun y => d.target y = true).card
  let err := fun z => ((cell t z).filter fun y => t.eval y ≠ d.target y).card
  let Z := univ.image t.trace
  have localBound (z) (hz : z ∈ Z) :
      (cell t z).card * 2^k ≤ (pos z + (1 + 2^W) * err z) * 2^k + N := by
    obtain ⟨x, _, rfl⟩ := mem_image.mp hz
    by_cases h : t.eval x = false
    · by_cases hc : Covers d.hit (d.markers t x)
      · apply le_add_left
        rw [cell_eq]
        exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
          (no x h hc))).trans_eq (card_box _ _)
      · apply le_add_right
        apply Nat.mul_le_mul_right
        apply le_trans (compatible_cost d t hw x h hc)
        change err _ * 2^W ≤ _
        rw [mul_comm, add_mul, one_mul]
        omega
    · have hs : cell t (t.trace x) ⊆
          ((cell t (t.trace x)).filter fun y => d.target y = true) ∪
          ((cell t (t.trace x)).filter fun y => t.eval y ≠ d.target y) := by
        intro y hy
        have he := (t.same x y (mem_filter.mp hy).2).1
        by_cases hp : d.target y = true
        · exact mem_union_left _ (mem_filter.mpr ⟨hy, hp⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hy, by
            rw [he, Bool.eq_true_of_not_eq_false h, Bool.eq_false_iff.mpr hp]; decide⟩)
      apply le_add_right
      apply Nat.mul_le_mul_right
      have hle : (cell t (t.trace x)).card ≤ pos (t.trace x) + err (t.trace x) :=
        (card_le_card hs).trans (card_union_le ..)
      rw [add_mul, one_mul]
      omega
  have hsum := sum_le_sum localBound
  have ht : (∑ z ∈ Z, (cell t z).card) = N := by
    simpa [N, Z] using sum_cells t (fun _ => 1)
  rw [← sum_mul, ht, sum_add_distrib, ← sum_mul, sum_add_distrib, ← mul_sum,
    sum_const, nsmul_eq_mul, Nat.cast_id] at hsum
  have hp : ∑ z ∈ Z, pos z = ones d.target := sum_cell_count t _
  have he : ∑ z ∈ Z, err z = errors d.target t := sum_cell_count t _
  rw [hp, he] at hsum
  exact hsum.trans (Nat.add_le_add_left (Nat.mul_le_mul_right N t.trace_card) _)

/-- Lemma 4, with the denominator 2^τ cleared. -/
theorem lemma4 (hw : ∀ e, (d.term e).dom.card ≤ W) (τ : ℕ)
    (minimal : ∀ s, Covers d.hit s → τ ≤ s.card) :
    Fintype.card (Cube I) * 2^τ ≤
      (ones d.target + (1 + 2^W) * errors d.target t) * 2^τ +
      t.leaves * Fintype.card (Cube I) :=
  path_count d t hw τ fun x _ h => (minimal _ h).trans (d.markers_le t x)

/-- Lemma 15. The witness is an actual input and its zero transcript. -/
theorem lemma15 (hw : ∀ e, (d.term e).dom.card ≤ W)
    (mass : 8 * ones d.target ≤ Fintype.card (Cube I))
    (err : 2 ^ (W+3) * errors d.target t ≤ Fintype.card (Cube I)) :
    ∃ x, t.eval x = false ∧ Covers d.hit (d.markers t x) ∧
      (t.path x).card ≤ Nat.clog 2 t.leaves + 3 := by
  by_contra! no
  let b := Nat.clog 2 t.leaves
  let N := Fintype.card (Cube I)
  have bad := path_count d t hw (b+3) fun x h hc => (no x h hc).le
  have hn : 0 < N := Fintype.card_pos
  have hb : t.leaves ≤ 2^b := Nat.le_pow_clog (by decide) _
  have hw' : 1 ≤ 2^W := Nat.one_le_two_pow
  have he : errors d.target t ≤ 2^W * errors d.target t := Nat.le_mul_of_pos_left _ hw'
  rw [pow_add, show (2:ℕ)^3 = 8 by decide] at err bad
  have ha : 8 * (ones d.target + (1 + 2^W) * errors d.target t) ≤ 3 * N := by
    dsimp [N]
    rw [add_mul, one_mul]
    rw [mul_right_comm] at err
    omega
  have hp : 0 < 2^b * N := by positivity
  change N * (2^b * 8) ≤ _ + t.leaves * N at bad
  nlinarith only [bad, hp, Nat.mul_le_mul_right N hb, Nat.mul_le_mul_right (2^b) ha]

end DT
