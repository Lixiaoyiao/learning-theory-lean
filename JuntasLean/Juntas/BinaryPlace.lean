import Juntas.Layout
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! A fixed little-endian binary bijection, including the case b = 0. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Arithmetic

def value {b : ℕ} (x : Cube (Fin b)) : ℕ := ∑ j, if x j then 2^j.val else 0

theorem value_cons {b : ℕ} (a : Bool) (x : Cube (Fin b)) :
    value (Fin.cons a x) = (if a then 1 else 0) + 2*value x := by
  unfold value
  rw [Fin.sum_univ_succ,mul_sum]
  simp [pow_succ',mul_ite]

theorem binary_value (b : ℕ) (n : ℕ) (hn : n < 2^b) : ∃ x : Cube (Fin b), value x = n := by
  induction b generalizing n with
  | zero =>
    have he : n = 0 := by simpa using hn
    exact ⟨fun _ => false,by simp [value,he]⟩
  | succ b ih =>
    rw [pow_succ] at hn
    obtain ⟨x,hx⟩ := ih (n/2) (by omega)
    refine ⟨Fin.cons (decide (n%2=1)) x,?_⟩
    rw [value_cons,hx]
    simp only [decide_eq_true_eq]
    split <;> omega

abbrev Cyclic (b : ℕ) := ZMod (2^b)
def read {b : ℕ} (x : Cube (Fin b)) : Cyclic b := value x

theorem read_surj (b : ℕ) : Function.Surjective (read (b := b)) := by
  intro a
  obtain ⟨x,hx⟩ := binary_value b a.val (ZMod.val_lt a)
  exact ⟨x,by rw [read,hx,ZMod.natCast_zmod_val]⟩

def binaryEquiv (b : ℕ) : Cube (Fin b) ≃ Cyclic b :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨read_surj b,by simp [Cube,Cyclic,ZMod.card]⟩)

def binaryVec (b : ℕ) (D : Type) : Cube (D × Fin b) ≃ (D → Cyclic b) where
  toFun x i := binaryEquiv b fun j => x (i,j)
  invFun y p := (binaryEquiv b).symm (y p.1) p.2
  left_inv x := by funext p; simp
  right_inv y := by funext i; simp

end Juntas.Arithmetic
