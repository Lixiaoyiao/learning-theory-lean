import LeanPapers.LowRankCuts.CertifiedSweep
import LeanPapers.LowRankCuts.PrefixGeometry

/-! The prefix/suffix views used by successive sampled sweep stages. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix

noncomputable section

def cutView {n : ℕ} (order : Equiv.Perm (Fin n)) (j : ℕ) (hj : j ≤ n) :
    Cube (Fin j) × Cube (Fin (n - j)) ≃ Cube (Fin n) :=
  joinCubeEquiv (prefixLayout hj order)

def snocCubeEquiv (j : ℕ) : Cube (Fin j) × Bool ≃ Cube (Fin (j + 1)) :=
  (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ => Bool))

def suffixCons {n j : ℕ} (hj : j < n) (b : Bool) (y : Cube (Fin (n - (j + 1)))) :
    Cube (Fin (n - j)) := fun k => Fin.cons (α := fun _ => Bool) b y
      (k.cast (show n - j = n - (j + 1) + 1 by omega))

theorem cutView_step {n j : ℕ} (order : Equiv.Perm (Fin n)) (hj : j < n) (x : Cube (Fin j))
    (b : Bool) (y : Cube (Fin (n - (j + 1)))) :
    cutView order (j + 1) hj (snocCubeEquiv j (x, b), y) =
      cutView order j hj.le (x, suffixCons hj b y) := by
  let old := prefixLayout hj.le order
  let new := prefixLayout hj order
  have hLeft (i : Fin j) : new (.inl i.castSucc) = old (.inl i) := by
    apply order.symm.injective
    apply Fin.ext
    simp [old, new, prefixLayout, finSumFinEquiv_apply_left]
  have hLast (i : Fin (n - j)) (hi : i.val = 0) :
      new (.inl (Fin.last j)) = old (.inr i) := by
    apply order.symm.injective
    apply Fin.ext
    simp [old, new, prefixLayout, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, hi]
  have hRight (i : Fin (n - j)) (q : Fin (n - (j + 1))) (hi : i.val = q.val + 1) :
      new (.inr q) = old (.inr i) := by
    apply order.symm.injective
    apply Fin.ext
    simp [old, new, prefixLayout, finSumFinEquiv_apply_right, hi]
    omega
  funext u
  obtain ⟨k, rfl⟩ := old.surjective u
  change joinCube new (snocCubeEquiv j (x, b)) y (old k) =
    joinCube old x (suffixCons hj b y) (old k)
  simp only [joinCube, Equiv.symm_apply_apply]
  rcases k with i | i
  · rw [← hLeft]
    simp [snocCubeEquiv, Fin.snocEquiv]
  · by_cases hi : i.val = 0
    · rw [← hLast i hi]
      have hz : i.cast (show n - j = n - (j + 1) + 1 by omega) = 0 := Fin.ext hi
      simp [snocCubeEquiv, Fin.snocEquiv, suffixCons, hz]
    · let q : Fin (n - (j + 1)) := ⟨i.val - 1, by omega⟩
      have hi' : i.val = q.val + 1 := by dsimp [q]; omega
      rw [← hRight i q hi']
      have hz : i.cast (show n - j = n - (j + 1) + 1 by omega) = q.succ := Fin.ext hi'
      simp [suffixCons, hz]

def projectAt {n j : ℕ} {I : Type*} [Fintype I] (order : Equiv.Perm (Fin n)) (hj : j ≤ n)
    (g : Cube (Fin n) → ℝ) (φ : I → Cube (Fin j) → ℝ) (z : Cube (Fin n)) : ℝ :=
  rowProjection φ (g ∘ cutView order j hj) ((cutView order j hj).symm z)

def extendPrefixFamily {j : ℕ} {I : Type*} (φ : I → Cube (Fin j) → ℝ) :
    I × Bool → Cube (Fin (j + 1)) → ℝ :=
  fun i x => tensorFamily φ bitBasis i ((snocCubeEquiv j).symm x)

theorem extendPrefixFamily_ON {j : ℕ} {I : Type*} [DecidableEq I]
    (φ : I → Cube (Fin j) → ℝ) (hφ : UniformON φ) :
    UniformON (extendPrefixFamily φ) := by
  intro i k
  change correlation (tensorFamily φ bitBasis i ∘ (snocCubeEquiv j).symm)
    (tensorFamily φ bitBasis k ∘ (snocCubeEquiv j).symm) = _
  rw [correlation_equiv]
  exact tensorFamily_orthonormal φ bitBasis hφ bitBasis_orthonormal i k

theorem rowProjection_equiv_left {X X' Y I : Type*} [Fintype X] [Fintype X'] [Fintype I]
    (e : X ≃ X') (φ : I → X' → ℝ) (g : X' × Y → ℝ) (x : X) (y : Y) :
    rowProjection (fun i => φ i ∘ e) (fun p : X × Y => g (e p.1, p.2)) (x, y) =
      rowProjection φ g (e x, y) := by
  unfold rowProjection projectedCoordinate
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  exact average_equiv e (fun z => g (z, y) * φ i z)

theorem projectAt_extend {n j : ℕ} {I : Type*} [Fintype I]
    (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → ℝ) (φ : I → Cube (Fin j) → ℝ) :
    projectAt order hj g (extendPrefixFamily φ) = projectAt order hj.le g φ := by
  funext z
  obtain ⟨⟨u, y⟩, rfl⟩ := (cutView order (j + 1) hj).surjective z
  obtain ⟨⟨x, b⟩, rfl⟩ := (snocCubeEquiv j).surjective u
  conv_rhs => rw [cutView_step order hj x b y]
  unfold projectAt
  simp only [Equiv.symm_apply_apply]
  let h : (Cube (Fin j) × Bool) × Cube (Fin (n - (j + 1))) → ℝ :=
    fun p => g (cutView order (j + 1) hj (snocCubeEquiv j p.1, p.2))
  calc
    _ = rowProjection (tensorFamily φ bitBasis) h ((x, b), y) := by
      symm
      have hh := rowProjection_equiv_left (snocCubeEquiv j) (extendPrefixFamily φ)
        (g ∘ cutView order (j + 1) hj) (x, b) y
      simpa [h, extendPrefixFamily, Function.comp_def] using hh
    _ = rowProjection φ (fun p => h ((p.1, b), p.2)) (x, y) := tensor_bit_projection _ _ _ _ _
    _ = _ := by
      unfold rowProjection projectedCoordinate
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      congr 1
      funext x'
      dsimp only [h, Function.comp_apply]
      rw [cutView_step order hj x' b y]

theorem projectAt_zero {n : ℕ} (order : Equiv.Perm (Fin n)) (g : Cube (Fin n) → ℝ) :
    projectAt order (Nat.zero_le n) g (fun _ : Fin 1 => fun _ => 1) = g := by
  funext z
  obtain ⟨⟨x, y⟩, rfl⟩ := (cutView order 0 (Nat.zero_le n)).surjective z
  unfold projectAt rowProjection projectedCoordinate
  simp only [Equiv.symm_apply_apply, Fin.sum_univ_one, mul_one]
  have h : (fun u : Cube (Fin 0) => (g ∘ cutView order 0 (Nat.zero_le n)) (u, y)) =
      fun _ => g (cutView order 0 (Nat.zero_le n) (x, y)) := by
    funext u
    have he : u = x := funext fun i => Fin.elim0 i
    rw [he]
    rfl
  rw [h, average_const]

def fullPrefixEquiv {n : ℕ} (order : Equiv.Perm (Fin n)) : Cube (Fin n) ≃ Cube (Fin n) where
  toFun x := cutView order n le_rfl (x, fun _ => false)
  invFun z := ((cutView order n le_rfl).symm z).1
  left_inv x := by simp
  right_inv z := by
    let e := cutView order n (le_rfl : n ≤ n)
    have h : (fun _ : Fin (n - n) => false) = (e.symm z).2 := by
      funext k
      have hk := k.isLt
      omega
    change e ((e.symm z).1, fun _ => false) = z
    rw [h]
    exact e.apply_symm_apply _

theorem projectAt_full {n : ℕ} {I : Type*} [Fintype I]
    (order : Equiv.Perm (Fin n)) (g : Cube (Fin n) → ℝ) (φ : I → Cube (Fin n) → ℝ) :
    projectAt order (le_rfl : n ≤ n) g φ =
      orthogonalExpansion g (fun i => φ i ∘ (fullPrefixEquiv order).symm) := by
  funext z
  unfold projectAt rowProjection orthogonalExpansion
  apply Finset.sum_congr rfl
  intro i _
  let e := fullPrefixEquiv order
  have hy : ((cutView order n le_rfl).symm z).2 = fun _ => false := by
    funext k
    have hk := k.isLt
    omega
  change projectedCoordinate (g ∘ cutView order n le_rfl) (φ i) ((cutView order n le_rfl).symm z).2 *
    φ i (e.symm z) = correlation g (φ i ∘ e.symm) * φ i (e.symm z)
  rw [hy]
  congr 1
  unfold projectedCoordinate correlation
  rw [← average_equiv e (fun x => g x * (φ i ∘ e.symm) x)]
  simp [e, fullPrefixEquiv]

end

end LeanPapers.LowRankCuts
