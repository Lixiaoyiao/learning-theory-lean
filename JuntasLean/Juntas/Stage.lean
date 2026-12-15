import Juntas.Circuit

noncomputable section
open Finset
namespace Juntas.Formula
variable {X I : Type} {a : I → X → ℝ} {q r s : ℕ} {f g : I → ℝ}

def Builds (a : I → X → ℝ) (q r : ℕ) (f : I → ℝ) :=
  ∃ e : Expr X, e.cost ≤ q^r ∧ ∀ i, e.eval (a i) = f i

namespace Builds

theorem mono (h : Builds a q r f) (hq : 1 ≤ q) (h' : r ≤ s) : Builds a q s f :=
  h.imp fun _ h => ⟨h.1.trans (Nat.pow_le_pow_right hq h'),h.2⟩

theorem congr (h : Builds a q r f) (hf : ∀ i, f i = g i) : Builds a q r g :=
  (funext hf) ▸ h

theorem atom (x : X) : Builds a q 0 (fun i => a i x) :=
  ⟨.input x,by simp [Expr.cost],fun _ => rfl⟩

theorem nat {n : ℕ} (hn : n < q) : Builds a q 1 (fun _ => (n:ℝ)) :=
  ⟨.num n,by simpa only [Expr.cost,pow_one] using hn,fun _ => rfl⟩

theorem zero : Builds a q 0 (fun _ => 0) :=
  ⟨.num 0,by simp [Expr.cost],fun _ => by simp [Expr.eval]⟩

theorem one (hq : 1 < q) : Builds a q 1 (fun _ => 1) := by
  simpa only [Nat.cast_one] using (nat (a := a) hq)

theorem shrink {b c : ℕ} (hb : b ≤ q^r) (hc : c ≤ q^s) (hq : 3 ≤ q) :
    b+c+1 ≤ q^(max r s+1) := by
  have ht := Nat.pow_le_pow_right (by omega : 0 < q) (le_max_left r s)
  have hu := Nat.pow_le_pow_right (by omega : 0 < q) (le_max_right r s)
  have hh : 1 ≤ q^(max r s) := one_le_pow₀ (by omega)
  rw [pow_succ]
  exact le_trans (by omega : b+c+1 ≤ q^(max r s)*3) (Nat.mul_le_mul_left _ hq)

theorem add (h : Builds a q r f) (k : Builds a q s g) (hq : 3 ≤ q) :
    Builds a q (max r s+1) (fun i => f i + g i) := by
  obtain ⟨x,hx,ex⟩ := h
  obtain ⟨y,hy,ey⟩ := k
  exact ⟨.plus x y,shrink hx hy hq,fun i => by rw [Expr.eval,ex,ey]⟩

theorem sub (h : Builds a q r f) (k : Builds a q s g) (hq : 3 ≤ q) :
    Builds a q (max r s+1) (fun i => f i - g i) := by
  obtain ⟨x,hx,ex⟩ := h
  obtain ⟨y,hy,ey⟩ := k
  exact ⟨.minus x y,shrink hx hy hq,fun i => by rw [Expr.eval,ex,ey]⟩

theorem mul (h : Builds a q r f) (k : Builds a q s g) (hq : 3 ≤ q) :
    Builds a q (max r s+1) (fun i => f i * g i) := by
  obtain ⟨x,hx,ex⟩ := h
  obtain ⟨y,hy,ey⟩ := k
  exact ⟨.times x y,shrink hx hy hq,fun i => by rw [Expr.eval,ex,ey]⟩

theorem div (h : Builds a q r f) (k : Builds a q s g) (hq : 3 ≤ q) :
    Builds a q (max r s+1) (fun i => f i / g i) := by
  obtain ⟨x,hx,ex⟩ := h
  obtain ⟨y,hy,ey⟩ := k
  exact ⟨.over x y,shrink hx hy hq,fun i => by rw [Expr.eval,ex,ey]⟩

theorem pow (h : Builds a q r f) (hq : 3 ≤ q) (m : ℕ) :
    Builds a q (1+r+m) (fun i => f i ^ m) := by
  induction m with
  | zero =>
    simp only [pow_zero]
    exact (one (a := a) (by omega : 1 < q)).mono (by omega) (by omega)
  | succ m ih =>
    simp only [pow_succ]
    exact (ih.mul h hq).mono (by omega) (by omega)

theorem choose {P : Prop} [Decidable P] (h : Builds a q r f) (k : Builds a q r g) :
    Builds a q r (fun i => if P then f i else g i) := by
  by_cases hp : P
  · simpa only [if_pos hp] using h
  simpa only [if_neg hp] using k

theorem finite_sum {Y : Type} (S : Finset Y) (g : Y → I → ℝ) (h : ∀ y, Builds a q r (g y)) :
    ∃ e : Expr X, e.cost ≤ 1+S.card*(q^r+1) ∧ ∀ i, e.eval (a i) = ∑ y ∈ S, g y i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨.num 0,by simp [Expr.cost],fun _ => by simp [Expr.eval]⟩
  | insert y S hy ih =>
    obtain ⟨x,hx,ex⟩ := h y
    obtain ⟨z,hz,ez⟩ := ih
    refine ⟨.plus x z,?_,fun i => by rw [Expr.eval,ex,ez,sum_insert hy]⟩
    rw [Expr.cost,card_insert_of_notMem hy,Nat.succ_mul]
    omega

theorem sum {Y : Type} [Fintype Y] {g : Y → I → ℝ} (hq : 3 ≤ q)
    (hy : Fintype.card Y ≤ q) (h : ∀ y, Builds a q r (g y)) :
    Builds a q (r+2) (fun i => ∑ y, g y i) := by
  obtain ⟨z,hz,ez⟩ := finite_sum univ g h
  refine ⟨z,hz.trans ?_,ez⟩
  rw [card_univ]
  have hh : 1 ≤ q^r := one_le_pow₀ (by omega)
  have hu : 1 ≤ q*(q^r) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc
    _ ≤ 1+q*(q^r+1) := by gcongr
    _ ≤ q*q^r*3 := by rw [mul_add,mul_one]; nlinarith
    _ ≤ q*q^r*q := Nat.mul_le_mul_left _ hq
    _ = q^(r+2) := by ring

end Builds
end Juntas.Formula
end
