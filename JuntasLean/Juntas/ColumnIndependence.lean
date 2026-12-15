import Juntas.SparseColumns

/-! Relations supported on one fixed subset. The probability bound
does not pay for all subsets: the trial sets are independent of A. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding
variable {K N Y : Type} [Field K] [DecidableEq K] [Fintype N] [DecidableEq N]
    [AddCommGroup Y] [Module K Y] {A : N → Y} {S T : Finset N}

def extendByZero (u : ↥S → K) (i : N) := if h : i ∈ S then u ⟨i,h⟩ else 0

omit [DecidableEq K] [Fintype N] in
@[simp] theorem extend_at (u : ↥S → K) (i : ↥S) : extendByZero u i.val = u i := by
  simp [extendByZero]

theorem extend_support (u : ↥S → K) : support (extendByZero u) ⊆ S := by
  intro i hi
  by_contra hn
  simp [extendByZero,hn] at hi

theorem extend_restrict {x : N → K} (h : support x ⊆ S) :
    extendByZero (fun i : S => x i.val) = x := by
  funext i
  by_cases hi : i ∈ S
  · simp [extendByZero,hi]
  have hx : x i = 0 := by
    by_contra hn
    exact hi (h (support_mem.mpr hn))
  simp [extendByZero,hi,hx]

def IndependentOn (K : Type) [Field K] [DecidableEq K] {Y : Type}
    [AddCommGroup Y] [Module K Y] (A : N → Y) (T : Finset N) :=
  ∀ x : N → K, support x ⊆ T → applyRows A x = 0 → x = 0

theorem IndependentOn.unique {x y : N → K} (h : IndependentOn K A T)
    (hx : support x ⊆ T) (hy : support y ⊆ T) (he : applyRows A x = applyRows A y) :
    x = y := by
  apply sub_eq_zero.mp
  apply h
  · intro i hi
    by_contra hn
    have hx' : x i = 0 := by simpa using mt (@hx i) hn
    have hy' : y i = 0 := by simpa using mt (@hy i) hn
    simp [hx',hy'] at hi
  rw [← sub_eq_zero] at he
  simpa [applyRows,sub_smul,sum_sub_distrib] using he

variable [Fintype K] [Fintype Y]
theorem dependent_probability (K Y : Type) [Field K] [DecidableEq K] [Fintype K]
    [AddCommGroup Y] [Module K Y] [Fintype Y] (S : Finset N) :
    (Law.uniform (N → Y)).prob (fun A => ¬IndependentOn K A S) ≤
      (Fintype.card K:ℝ)^S.card / Fintype.card Y := by
  let Q (x : ↥S → K) (A : N → Y) :=
    extendByZero x ≠ 0 ∧ applyRows A (extendByZero x) = 0
  have hh (x) : (Law.uniform _).prob (Q x) ≤ 1 / (Fintype.card Y:ℝ) := by
    by_cases h : extendByZero x = 0
    · simp [Q,h,Law.prob]
    exact le_trans (Law.prob_mono _ (fun _ hx => hx.2)) (relation_probability _ h _).le
  refine le_trans (Law.prob_mono _ ?_) ((finite_union _ univ Q (fun x _ => hh x)).trans ?_)
  · intro A hn
    unfold IndependentOn at hn
    push Not at hn
    obtain ⟨x,hx,he,hn⟩ := hn
    refine ⟨_,mem_univ (fun i : S => x i.val),?_⟩
    unfold Q
    rw [extend_restrict hx]
    exact ⟨hn,he⟩
  rw [card_univ,Fintype.card_fun,Fintype.card_coe,Nat.cast_pow,mul_one_div]

end Juntas.Decoding
