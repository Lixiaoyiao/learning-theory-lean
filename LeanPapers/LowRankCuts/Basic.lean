import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform finite spaces and prefix unfoldings

Definition 2.1 of *Agnostic Learning Through Low-Rank Cuts*. A bit is represented
by a Boolean and its real value is either `-1` or `1`. A cut layout specifies
exactly which original coordinates go on each side and in what order.
-/

namespace LeanPapers.LowRankCuts

open scoped BigOperators

noncomputable section

abbrev Cube (I : Type*) := I → Bool

def bitValue (b : Bool) : ℝ := if b then 1 else -1

def signed (v : ℝ) : ℝ := if 0 ≤ v then 1 else -1

def IsSigned {Ω : Type*} (f : Ω → ℝ) : Prop := ∀ z, f z = 1 ∨ f z = -1

def IsBounded {Ω : Type*} (f : Ω → ℝ) : Prop := ∀ z, |f z| ≤ 1

theorem signed_isSigned {Ω : Type*} (f : Ω → ℝ) : IsSigned (signed ∘ f) := by
  intro z
  by_cases h : 0 ≤ f z <;> simp [signed, h]

theorem IsSigned.isBounded {Ω : Type*} {f : Ω → ℝ} (hf : IsSigned f) :
    IsBounded f := by
  intro z
  rcases hf z with h | h <;> simp [h]

def average {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (Fintype.card Ω : ℝ)⁻¹ * ∑ z, f z

section Average

variable {Ω : Type*} [Fintype Ω]

theorem average_mono {f g : Ω → ℝ} (h : ∀ z, f z ≤ g z) :
    average f ≤ average g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => h z)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

theorem average_nonneg {f : Ω → ℝ} (h : ∀ z, 0 ≤ f z) : 0 ≤ average f :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun z _ => h z)

theorem average_const [Nonempty Ω] (a : ℝ) : average (fun _ : Ω => a) = a := by
  have h : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [average, nsmul_eq_mul, h]

theorem average_add (f g : Ω → ℝ) :
    average (fun z => f z + g z) = average f + average g := by
  simp only [average, Finset.sum_add_distrib, mul_add]

theorem average_sub (f g : Ω → ℝ) :
    average (fun z => f z - g z) = average f - average g := by
  simp only [average, Finset.sum_sub_distrib, mul_sub]

theorem average_mul_const (f : Ω → ℝ) (a : ℝ) :
    average (fun z => f z * a) = average f * a := by
  simp only [average, Finset.sum_mul, mul_assoc]

theorem average_const_mul (f : Ω → ℝ) (a : ℝ) :
    average (fun z => a * f z) = a * average f := by
  simp only [average, ← Finset.mul_sum]
  ring

theorem average_neg (f : Ω → ℝ) : average (fun z => -f z) = -average f := by
  simp only [average, Finset.sum_neg_distrib, mul_neg]

theorem abs_average_le (f : Ω → ℝ) : |average f| ≤ average (fun z => |f z|) := by
  apply abs_le.mpr
  constructor
  · have h : -average f ≤ average (fun z => |f z|) := by
      rw [← average_neg]
      exact average_mono fun z => neg_le_abs (f z)
    linarith
  · exact average_mono fun z => le_abs_self (f z)

end Average

section Product

variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem average_prod (f : X × Y → ℝ) :
    average f = average (fun x => average (fun y => f (x, y))) := by
  simp only [average, Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type]
  rw [← Finset.mul_sum]
  ring

theorem average_equiv {Z : Type*} [Fintype Z] (e : X ≃ Z) (f : Z → ℝ) :
    average (fun x => f (e x)) = average f := by
  unfold average
  rw [Fintype.card_congr e, e.sum_comp f]

theorem average_prod_mul (f : X → ℝ) (g : Y → ℝ) :
    average (fun p : X × Y => f p.1 * g p.2) = average f * average g := by
  rw [average_prod]
  simp_rw [average_const_mul, average_mul_const]

end Product

def correlation {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) : ℝ :=
  average (fun z => f z * g z)

def l2Sq {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  average (fun z => f z ^ 2)

def l2Norm {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ := Real.sqrt (l2Sq f)

def signedError {Ω : Type*} [Fintype Ω] (f h : Ω → ℝ) : ℝ :=
  (1 - correlation f h) / 2

def disagreement {Ω : Type*} [Fintype Ω] (f h : Ω → ℝ) : ℝ :=
  average (fun z => if f z = h z then 0 else 1)

theorem signedError_eq_disagreement {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {f h : Ω → ℝ} (hf : IsSigned f) (hh : IsSigned h) :
    signedError f h = disagreement f h := by
  have heq : (fun z => if f z = h z then (0 : ℝ) else 1) =
      (fun z => (1 - f z * h z) * (1 / 2)) := by
    funext z
    rcases hf z with h₁ | h₁ <;> rcases hh z with h₂ | h₂ <;> norm_num [h₁, h₂]
  rw [disagreement, heq, average_mul_const, average_sub, average_const]
  unfold signedError correlation
  ring

theorem l2Sq_nonneg {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : 0 ≤ l2Sq f :=
  average_nonneg fun z => sq_nonneg (f z)

theorem l2Norm_sq {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : l2Norm f ^ 2 = l2Sq f :=
  Real.sq_sqrt (l2Sq_nonneg f)

theorem abs_correlation_le {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    |correlation f g| ≤ l2Norm f * l2Norm g := by
  have hfg : 0 ≤ l2Norm f * l2Norm g := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  apply (sq_le_sq₀ (abs_nonneg _) hfg).mp
  rw [sq_abs, mul_pow, l2Norm_sq, l2Norm_sq]
  unfold correlation l2Sq average
  rw [mul_pow]
  calc
    _ ≤ (Fintype.card Ω : ℝ)⁻¹ ^ 2 * ((∑ z, f z ^ 2) * ∑ z, g z ^ 2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g) (sq_nonneg _)
    _ = _ := by ring

def joinCube {I J K : Type*} (layout : I ⊕ J ≃ K) (x : Cube I) (y : Cube J) :
    Cube K := fun k => Sum.elim x y (layout.symm k)

def joinCubeEquiv {I J K : Type*} (layout : I ⊕ J ≃ K) :
    Cube I × Cube J ≃ Cube K where
  toFun p := joinCube layout p.1 p.2
  invFun z := (fun i => z (layout (.inl i)), fun j => z (layout (.inr j)))
  left_inv p := by
    rcases p with ⟨x, y⟩
    apply Prod.ext <;> funext k <;> simp [joinCube]
  right_inv z := by
    funext k
    cases hk : layout.symm k with
    | inl i =>
      have h : layout (Sum.inl i) = k := by rw [← hk, layout.apply_symm_apply]
      simp [joinCube, hk, h]
    | inr j =>
      have h : layout (Sum.inr j) = k := by rw [← hk, layout.apply_symm_apply]
      simp [joinCube, hk, h]

def prefixLayout {n j : ℕ} (hj : j ≤ n) (order : Equiv.Perm (Fin n)) :
    Fin j ⊕ Fin (n - j) ≃ Fin n :=
  finSumFinEquiv.trans ((finCongr (by omega)).trans order)

def unfoldCut {I J K : Type*} (layout : I ⊕ J ≃ K) (v : Cube K → ℝ) :
    Matrix (Cube I) (Cube J) ℝ :=
  fun x y => v (joinCube layout x y)

def cutRank {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ) : ℕ := by
  classical
  exact Matrix.rank M

def cutL2 {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ) : ℝ :=
  l2Norm (fun p : X × Y => M p.1 p.2)

def applyUnfolding {X Y : Type*} [Fintype Y] (M : Matrix X Y ℝ) (v : Y → ℝ) (x : X) : ℝ :=
  average (fun y => M x y * v y)

def HasLowRankCuts {n : ℕ} (order : Equiv.Perm (Fin n)) (v : Cube (Fin n) → ℝ)
    (R : ℕ) (ζ : ℝ) : Prop :=
  ∀ j : ℕ, ∀ _ : 0 < j, ∀ hj : j < n,
    ∃ M : Matrix (Cube (Fin j)) (Cube (Fin (n - j))) ℝ,
      cutRank M ≤ R ∧ cutL2 (unfoldCut (prefixLayout hj.le order) v - M) ≤ ζ

def halfspace {K : Type*} [Fintype K] (w : K → ℝ) (θ : ℝ) (z : Cube K) : ℝ :=
  signed ((∑ k, w k * bitValue (z k)) - θ)

theorem unfoldCut_halfspace {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (layout : I ⊕ J ≃ K) (w : K → ℝ) (θ : ℝ) (x : Cube I) (y : Cube J) :
    unfoldCut layout (halfspace w θ) x y =
      signed ((∑ i, w (layout (.inl i)) * bitValue (x i)) +
              (∑ j, w (layout (.inr j)) * bitValue (y j)) - θ) := by
  unfold unfoldCut halfspace
  rw [← layout.sum_comp (fun k => w k * bitValue (joinCube layout x y k))]
  simp [Fintype.sum_sum_type, joinCube]

end

end LeanPapers.LowRankCuts
