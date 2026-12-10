import LeanPapers.LowRankCuts.ClusterTrees
import Mathlib.Analysis.Complex.Exponential

/-! The weighted rooted-tree bound used in Lemma B.7(2). -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical

noncomputable section

namespace ClusterTree

variable {J : Type*} [Fintype J] [DecidableEq J] (R : J → J → Prop)

private theorem children_factor_le (q : J → ℝ) (d : ℕ) (u : J)
    (h : ∀ v, total R (fun x => q x ^ 2) d v ≤ q v) :
    (∏ v : {v // R u v}, (1 + total R (fun x => q x ^ 2) d v.1)) ≤
      Real.exp (∑ v : {v // R u v}, q v.1) := by
  rw [Real.exp_sum]
  apply Finset.prod_le_prod
  · intro v _
    have h₀ : 0 ≤ total R (fun x => q x ^ 2) d v.1 :=
      Finset.sum_nonneg (fun t _ => weight_nonneg R _ (fun _ => sq_nonneg _) d v.1 t)
    linarith
  · intro v _
    linarith [h v.1, Real.add_one_le_exp (q v.1)]

/-- A pointwise majorant for the tree recurrence. -/
theorem total_le_of_children_exp (q : J → ℝ) (hq : ∀ v, 0 ≤ q v)
    (hc : ∀ u, q u * Real.exp (∑ v : {v // R u v}, q v.1) ≤ 1) (d : ℕ) (u : J) :
    total R (fun x => q x ^ 2) d u ≤ q u := by
  induction d generalizing u with
  | zero =>
    rw [total_zero]
    have hsum : 0 ≤ ∑ v : {v // R u v}, q v.1 := Finset.sum_nonneg (fun v _ => hq v.1)
    have h₁ : q u ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr hsum) (hq u)
      simpa using h.trans (hc u)
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left h₁ (hq u)
  | succ d ih =>
    rw [total_succ]
    calc
      _ ≤ q u ^ 2 * Real.exp (∑ v : {v // R u v}, q v.1) :=
        mul_le_mul_of_nonneg_left (children_factor_le R q d u ih) (sq_nonneg _)
      _ = q u * (q u * Real.exp (∑ v : {v // R u v}, q v.1)) := by ring
      _ ≤ q u := by simpa using mul_le_mul_of_nonneg_left (hc u) (hq u)

def widerNeighbors (w : J → ℝ) (root : J) (x y : J) : Prop :=
  R x y ∧ w root ≤ w y

omit [DecidableEq J] in
private theorem wider_card_le (w : J → ℝ) (root x : J) :
    Fintype.card {v // widerNeighbors R w root x v} ≤ Fintype.card {v // R x v} :=
  Fintype.card_le_of_injective (fun v => ⟨v.1, v.2.1⟩)
    (fun _ _ h => Subtype.ext (congrArg (fun z : {v // R x v} => z.1) h))

omit [DecidableEq J] in
private theorem wider_sum_le (w : J → ℝ) (root x : J)
    {A b D : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hdeg : ∀ x, (Fintype.card {v // R x v} : ℝ) ≤ D * w x) :
    (∑ v : {v // widerNeighbors R w root x v}, A * Real.exp (-b * w v.1)) ≤
      (D * A) * Real.exp (-b * w root) * w x := by
  have hcard : (Fintype.card {v // widerNeighbors R w root x v} : ℝ) ≤ D * w x :=
    (by exact_mod_cast wider_card_le R w root x :
      (Fintype.card {v // widerNeighbors R w root x v} : ℝ) ≤ Fintype.card {v // R x v}).trans (hdeg x)
  calc
    _ ≤ ∑ _v : {v // widerNeighbors R w root x v}, A * Real.exp (-b * w root) :=
      Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left v.2.2 (neg_nonpos.mpr hb))) hA)
    _ = (Fintype.card {v // widerNeighbors R w root x v} : ℝ) * (A * Real.exp (-b * w root)) := by
      simp [nsmul_eq_mul]
    _ ≤ (D * w x) * (A * Real.exp (-b * w root)) :=
      mul_le_mul_of_nonneg_right hcard (mul_nonneg hA (Real.exp_pos _).le)
    _ = _ := by ring

theorem mul_exp_neg_le (x : ℝ) : x * Real.exp (-x) ≤ 1 := by
  calc
    _ ≤ Real.exp x * Real.exp (-x) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp x]) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- Sum of the trees with a nonempty set of descendants. It is bounded
uniformly in the depth. The root can be assigned a different weight by
scaling this estimate, as the root occurs once in each term. -/
theorem total_sub_le_width (w : J → ℝ) (root : J) (d : ℕ)
    {A b D W : ℝ} (hA : 0 ≤ A) (hb : 0 < b) (hD : 0 ≤ D) (hW : 0 ≤ W)
    (hwidth : ∀ x, W ≤ w x)
    (hdeg : ∀ x, (Fintype.card {v // R x v} : ℝ) ≤ D * w x)
    (hsmall : D * A * Real.exp (-(b / 2) * W) ≤ b / 2)
    (hcap : A * Real.exp (-(b / 2) * W) ≤ 1) :
    let q := fun x => A * Real.exp (-b * w x)
    total (widerNeighbors R w root) (fun x => q x ^ 2) (d+1) root - q root ^ 2 ≤
      q root ^ 2 * (2 * ((2/b) * (D*A) * Real.exp (-(b/2) * W))) := by
  let q (x : J) := A * Real.exp (-b * w x)
  let Q := widerNeighbors R w root
  let κ := (2/b) * (D*A) * Real.exp (-(b/2) * W)
  let s (x : J) := ∑ v : {v // Q x v}, q v.1
  have hq (x : J) : 0 ≤ q x := mul_nonneg hA (Real.exp_pos _).le
  have hw₀ (x : J) : 0 ≤ w x := hW.trans (hwidth x)
  have hs (x : J) : s x ≤ (D*A) * Real.exp (-b * w root) * w x :=
    wider_sum_le R w root x hA hb.le hdeg
  have hδ : (D*A) * Real.exp (-b * w root) ≤ b/2 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      nlinarith [mul_nonneg hb.le (sub_nonneg.mpr (hwidth root)), mul_nonneg hb.le hW]))
      (mul_nonneg hD hA)).trans hsmall
  have hchild (x : J) : q x * Real.exp (s x) ≤ 1 := by
    unfold q
    rw [mul_assoc, ← Real.exp_add]
    have hx := (hs x).trans (mul_le_mul_of_nonneg_right hδ (hw₀ x))
    apply le_trans _ hcap
    apply mul_le_mul_of_nonneg_left _ hA
    apply Real.exp_le_exp.mpr
    have hy := mul_le_mul_of_nonpos_left (hwidth x) (neg_nonpos.mpr (half_pos hb).le)
    linarith
  have ht (x : J) := total_le_of_children_exp Q q hq hchild d x
  have hroot : s root ≤ κ := by
    have hsx : w root * Real.exp (-(b/2) * w root) ≤ 2/b := by
      apply (le_div_iff₀ hb).mpr
      have hx := mul_exp_neg_le ((b/2) * w root)
      rw [show -(b/2*w root) = -(b/2)*w root by ring] at hx
      nlinarith
    refine (hs root).trans ?_
    calc
      _ = (w root * Real.exp (-(b/2) * w root)) * ((D*A) * Real.exp (-(b/2) * w root)) := by
        rw [show -b * w root = -(b/2) * w root + -(b/2) * w root by ring, Real.exp_add]
        ring
      _ ≤ (2/b) * ((D*A) * Real.exp (-(b/2) * W)) :=
        mul_le_mul hsx (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left (hwidth root) (neg_nonpos.mpr (half_pos hb).le)))
          (mul_nonneg hD hA)) (by positivity) (by positivity)
      _ = κ := by unfold κ; ring
  have hκ : κ ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ 2/b)
    have he : 2/b * (b/2) = 1 := by field_simp
    simpa only [κ, mul_assoc, he] using hh
  have hs₀ : 0 ≤ s root := Finset.sum_nonneg (fun v _ => hq v.1)
  have hexp : Real.exp (s root) - 1 ≤ 2 * κ := by
    have h := Real.abs_exp_sub_one_le (show |s root| ≤ 1 by
      rw [abs_of_nonneg hs₀]; exact hroot.trans hκ)
    rw [abs_of_nonneg hs₀] at h
    linarith [le_abs_self (Real.exp (s root) - 1)]
  change total Q (fun x => q x ^ 2) (d+1) root - q root ^ 2 ≤ q root ^ 2 * (2*κ)
  rw [total_succ]
  calc
    _ ≤ q root ^ 2 * Real.exp (s root) - q root ^ 2 :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left (children_factor_le Q q d root ht) (sq_nonneg _)) _
    _ = q root ^ 2 * (Real.exp (s root) - 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (sq_nonneg _)

/-- Summing the connected-set weights in (15). For each set the assigned
root has minimum width and the selected vertices are reachable from it
inside the set. The descendant envelope is `(A * exp (-b * width))^2`.
The root has its own weight `base`, whose total is the mass budget. -/
theorem connected_component_sum_le (w base : J → ℝ) (C : Finset (Finset J))
    (root : Finset J → J) (weightC : Finset J → ℝ)
    {A b D W : ℝ} (hA : 0 < A) (hb : 0 < b) (hD : 0 ≤ D) (hW : 0 ≤ W)
    (hbase : ∀ u, 0 ≤ base u) (hwidth : ∀ x, W ≤ w x)
    (hdeg : ∀ x, (Fintype.card {v // R x v} : ℝ) ≤ D * w x)
    (hsmall : D * A * Real.exp (-(b / 2) * W) ≤ b / 2)
    (hcap : A * Real.exp (-(b / 2) * W) ≤ 1)
    (hroot : ∀ S ∈ C, 2 ≤ S.card ∧ root S ∈ S ∧ ∀ v ∈ S, w (root S) ≤ w v)
    (hreach : ∀ S ∈ C, ∀ v ∈ S,
      Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ R a b) (root S) v)
    (hweight : ∀ S ∈ C, weightC S ≤ (base (root S)) *
      ∏ v ∈ S.erase (root S), (A * Real.exp (-b * w v)) ^ 2) :
    (∑ S ∈ C, weightC S) ≤
      (2 * ((2/b) * (D*A) * Real.exp (-(b/2) * W))) * ∑ u, base u := by
  let q (x : J) := A * Real.exp (-b * w x)
  let κ := (2/b) * (D*A) * Real.exp (-(b/2) * W)
  let d := Fintype.card J
  let F (u : J) := C.filter (fun S => root S = u)
  have hq (u : J) : 0 < q u := mul_pos hA (Real.exp_pos _)
  have hgroup (u : J) : (∑ S ∈ F u, weightC S) ≤ (2*κ) * base u := by
    let Q := widerNeighbors R w u
    have hF (S : Finset J) (hS : S ∈ F u) : 2 ≤ S.card ∧ S.card - 1 ≤ d+1 ∧ u ∈ S ∧
        ∀ v ∈ S, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ Q a b) u v := by
      obtain ⟨hc, hr⟩ := Finset.mem_filter.mp hS
      obtain ⟨hn, hm, hmin⟩ := hroot S hc
      have hd := Finset.card_le_univ S
      refine ⟨hn, by dsimp [d]; omega, hr ▸ hm, ?_⟩
      intro v hv
      have h := hreach S hc v hv
      rw [hr] at h
      exact Relation.ReflTransGen.mono (fun _ y hp =>
        ⟨hp.1, hp.2.1, hp.2.2, by rw [← hr]; exact hmin y hp.2.1⟩) h
    have ht := connected_sum_le Q (fun v => q v ^ 2) (fun _ => sq_nonneg _) u (F u) (d+1) hF
    have hbound := total_sub_le_width R w u d hA.le hb hD hW hwidth hdeg hsmall hcap
    change total Q (fun x => q x ^ 2) (d+1) u - q u^2 ≤ q u^2*(2*κ) at hbound
    apply le_of_mul_le_mul_left _ (pow_pos (hq u) 2)
    calc
      q u^2 * (∑ S ∈ F u, weightC S) ≤ base u * (∑ S ∈ F u, ∏ v ∈ S, q v^2) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro S hS
        obtain ⟨hc, hr⟩ := Finset.mem_filter.mp hS
        have hh := hweight S hc
        rw [hr] at hh
        have huS := (hF S hS).2.2.1
        rw [← Finset.mul_prod_erase S (fun v => q v^2) huS]
        exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq (by ring)
      _ ≤ base u * (q u^2 * (2*κ)) := mul_le_mul_of_nonneg_left (ht.trans hbound) (hbase u)
      _ = q u^2 * ((2*κ) * base u) := by ring
  calc
    _ = ∑ u, ∑ S ∈ F u, weightC S := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset J))
        (fun S _ => Finset.mem_univ (root S)) _
    _ ≤ ∑ u, (2*κ) * base u := Finset.sum_le_sum (fun u _ => hgroup u)
    _ = _ := by rw [← Finset.mul_sum]

end ClusterTree

end
end LeanPapers.LowRankCuts
