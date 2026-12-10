import LeanPapers.LowRankCuts.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Analysis.Complex.Basic

/-! Rank accounting for total-width truncation at a fixed cut (B.14–B.15). -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical Matrix

noncomputable section

variable {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J] [DecidableEq J]

omit [Fintype X] in
theorem rank_le_index {R K : Type*} [Field R] [Fintype K]
    (M : Matrix X Y R) (L : K → X → R) (U : K → Y → R)
    (h : ∀ x y, M x y = ∑ k, L k x * U k y) : M.rank ≤ Fintype.card K := by
  let A : Matrix X K R := fun x k => L k x
  let B : Matrix K Y R := fun k y => U k y
  have he : M = A * B := by ext x y; exact h x y
  rw [he]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

omit [Fintype X] in
theorem rank_factor {R : Type*} [Field R] (M : Matrix X Y R) :
    ∃ L : Fin M.rank → X → R, ∃ U : Fin M.rank → Y → R,
      ∀ x y, M x y = ∑ k, L k x * U k y := by
  classical
  let V := LinearMap.range M.mulVecLin
  let b : Module.Basis (Fin M.rank) R V := Module.finBasis R V
  let col (y : Y) : V := ⟨M.col y, by
    change M.col y ∈ LinearMap.range M.mulVecLin
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span (Set.mem_range_self y)⟩
  refine ⟨fun k x => (b k : X → R) x, fun k y => b.repr (col y) k, ?_⟩
  intro x y
  have hrev : (∑ k, b.repr (col y) k • b k : V) = col y := b.sum_repr _
  have hpt := congrArg (fun z : V => (z : X → R) x) hrev
  change ((↑(∑ k, b.repr (col y) k • b k) : X → R) x) = M x y at hpt
  rw [Submodule.coe_sum, Finset.sum_apply] at hpt
  exact hpt.symm.trans (Finset.sum_congr rfl (fun k _ => mul_comm _ _))

/-- A complex matrix depending on only a specified set of left coordinates
has at most one independent row per possible restricted input. -/
theorem complex_rank_le_left_support {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix (Cube I) Y ℂ) (S : Finset I)
    (h : ∀ x x', (∀ i ∈ S, x i = x' i) → ∀ y, M x y = M x' y) :
    M.rank ≤ 2^S.card := by
  let K := ↥S → Bool
  let rep (k : K) : Cube I := fun v => if hv : v ∈ S then k ⟨v,hv⟩ else false
  let key (x : Cube I) (v : ↥S) := x v.1
  refine (rank_le_index M (fun k x => if k = key x then 1 else 0) (fun k y => M (rep k) y) ?_).trans ?_
  · intro x y
    have hx : ∀ i ∈ S, x i = rep (key x) i := by
      intro i hi
      simp [rep, key, hi]
    have hs : (∑ k : K, (if k = key x then (1:ℂ) else 0) * M (rep k) y) = M (rep (key x)) y := by
      rw [Finset.sum_eq_single (key x)]
      · simp
      · intro k _ hk
        rw [if_neg hk, zero_mul]
      · simp
    rw [hs]
    exact h x _ hx y
  · simp

omit [Fintype X] in
/-- The real part of a complex separated representation has at most twice
as many summands. -/
theorem rank_real_part_le (M : Matrix X Y ℂ) : (M.map Complex.re).rank ≤ 2 * M.rank := by
  obtain ⟨L, U, h⟩ := rank_factor M
  let f (k : Bool × Fin M.rank) (x : X) := if k.1 then (L k.2 x).re else -(L k.2 x).im
  let g (k : Bool × Fin M.rank) (y : Y) := if k.1 then (U k.2 y).re else (U k.2 y).im
  refine (rank_le_index (M.map Complex.re) f g ?_).trans ?_
  · intro x y
    have hh := congrArg Complex.re (h x y)
    change (M x y).re = ∑ k, f k x * g k y
    rw [hh, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [f, g, if_true, Bool.false_eq_true, if_false, Complex.re_sum, Complex.mul_re, neg_mul]
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    ring
  · simp

/-- The truncated expansion of the cut factors `Qᵢ + Dᵢ`, with each
`Qᵢ = leftᵢ · rightᵢ` separated at the cut. -/
def widthCutTruncation {R : Type*} [Field R] (D : J → Matrix X Y R)
    (left : J → X → R) (right : J → Y → R) (w : J → ℝ) (T : ℝ) : Matrix X Y R :=
  fun x y => ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset J => (∑ i ∈ S, w i) ≤ T),
    (∏ i ∈ S, D i x y) * (∏ i ∈ Finset.univ \ S, left i x * right i y)

omit [Fintype X] in
theorem widthCutTruncation_rank_le_sum {R : Type*} [Field R] (D : J → Matrix X Y R)
    (left : J → X → R) (right : J → Y → R) (w : J → ℝ) (T : ℝ) :
    (widthCutTruncation D left right w T).rank ≤
      ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset J => (∑ i ∈ S, w i) ≤ T), ∏ i ∈ S, (D i).rank := by
  classical
  choose L U hLU using fun i => rank_factor (D i)
  let F := Finset.univ.powerset.filter (fun S : Finset J => (∑ i ∈ S, w i) ≤ T)
  let K := Σ S : ↥F, (i : ↥S.1) → Fin (D i.1).rank
  let A (k : K) (x : X) := (∏ i : ↥k.1.1, L i.1 (k.2 i) x) * (∏ i ∈ Finset.univ \ k.1.1, left i x)
  let B (k : K) (y : Y) := (∏ i : ↥k.1.1, U i.1 (k.2 i) y) * (∏ i ∈ Finset.univ \ k.1.1, right i y)
  refine (rank_le_index (widthCutTruncation D left right w T) A B ?_).trans ?_
  · intro x y
    change (∑ S ∈ F, (∏ i ∈ S, D i x y) * (∏ i ∈ Finset.univ \ S, left i x * right i y)) = _
    change _ = ∑ k : Sigma (fun S : ↥F => (i : ↥S.1) → Fin (D i.1).rank), A k x * B k y
    rw [Fintype.sum_sigma, ← Finset.sum_attach F]
    apply Finset.sum_congr rfl
    intro S _
    have hprod : (∏ i ∈ S.1, D i x y) = ∑ k : ((i : ↥S.1) → Fin (D i.1).rank),
        ∏ i : ↥S.1, L i.1 (k i) x * U i.1 (k i) y := by
      rw [← Finset.prod_attach, Finset.attach_eq_univ]
      simp_rw [hLU]
      exact Fintype.prod_sum (fun (i : ↥S.1) (k : Fin (D i.1).rank) => L i.1 k x * U i.1 k y)
    rw [hprod, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    simp only [A, B, Finset.prod_mul_distrib]
    ring
  · have hcard : Fintype.card K = ∑ S : ↥F, ∏ i : ↥S.1, (D i.1).rank := by
      dsimp only [K]
      rw [Fintype.card_sigma]
      simp only [Fintype.card_pi, Fintype.card_fin]
    rw [hcard, Finset.univ_eq_attach F]
    have hproducts : (∑ S ∈ F.attach, ∏ i : ↥S.1, (D i.1).rank) =
        ∑ S ∈ F.attach, ∏ i ∈ S.1, (D i).rank := by
      apply Finset.sum_congr rfl
      intro S _
      rw [Finset.univ_eq_attach]
      exact Finset.prod_attach S.1 (fun i => (D i).rank)
    rw [hproducts]
    exact (Finset.sum_attach F (fun S => ∏ i ∈ S, (D i).rank)).le

omit [Fintype X] in
/-- The total-width rank bound. An exponential tilt on each correction
rank leaves only its mass budget in the final product. -/
theorem widthCutTruncation_rank_le_exp {R : Type*} [Field R] (D : J → Matrix X Y R)
    (left : J → X → R) (right : J → Y → R) (w : J → ℝ) (T : ℝ) {b μ : ℝ}
    (hb : 0 ≤ b) (hμ : (∑ i, Real.exp (-b*w i) * ((D i).rank : ℝ)) ≤ μ) :
    ((widthCutTruncation D left right w T).rank : ℝ) ≤ Real.exp (b*T + μ) := by
  let F := Finset.univ.powerset.filter (fun S : Finset J => (∑ i ∈ S, w i) ≤ T)
  let a (i : J) := Real.exp (-b*w i) * ((D i).rank : ℝ)
  have ha (i) : 0 ≤ a i := by unfold a; positivity
  have h : ((widthCutTruncation D left right w T).rank : ℝ) ≤ ∑ S ∈ F, ∏ i ∈ S, ((D i).rank : ℝ) := by
    exact_mod_cast widthCutTruncation_rank_le_sum D left right w T
  refine h.trans ?_
  calc
    _ ≤ ∑ S ∈ F, Real.exp (b*T) * ∏ i ∈ S, a i := by
      apply Finset.sum_le_sum
      intro S hS
      have ht := (Finset.mem_filter.mp hS).2
      have he : (∏ i ∈ S, ((D i).rank : ℝ)) =
          Real.exp (b*∑ i ∈ S, w i) * ∏ i ∈ S, a i := by
        rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i _
        dsimp [a]
        rw [← mul_assoc, ← Real.exp_add, show b*w i + -b*w i = 0 by ring, Real.exp_zero, one_mul]
      rw [he]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hb))
        (Finset.prod_nonneg (fun i _ => ha i))
    _ ≤ Real.exp (b*T) * ∏ i, (1+a i) := by
      rw [← Finset.mul_sum, Finset.prod_one_add]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun S _ _ =>
        Finset.prod_nonneg (fun i _ => ha i))
    _ ≤ _ := by
      rw [Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      refine le_trans ?_ (Real.exp_le_exp.mpr hμ)
      rw [Real.exp_sum]
      exact Finset.prod_le_prod (fun i _ => by linarith [ha i])
        (fun i _ => by linarith [Real.add_one_le_exp (a i)])

end
end LeanPapers.LowRankCuts
