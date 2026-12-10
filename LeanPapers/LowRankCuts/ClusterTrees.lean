import LeanPapers.LowRankCuts.ReadClusters
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Weighted embedded trees used in the connected-component estimate of B.7. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical

noncomputable section

namespace ClusterTree

universe u
variable {J : Type u} [Fintype J] [DecidableEq J] (R : J → J → Prop)

/-- A tree with one optional child per allowed neighbor. Vertices may be
reused in distinct branches. The depth bound makes the type finite. -/
def Shape : ℕ → J → Type u
  | 0, _ => PUnit
  | d + 1, u => (v : {v // R u v}) → Option (Shape d v.1)

noncomputable instance shapeFintype (d : ℕ) (u : J) : Fintype (Shape R d u) := by
  induction d generalizing u with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ d ih =>
    classical
    letI (v : {v // R u v}) : Fintype (Shape R d v.1) := ih v.1
    exact inferInstanceAs (Fintype ((v : {v // R u v}) → Option (Shape R d v.1)))

/-- The vertices used by the tree, forgetting multiplicities. -/
def support : (d : ℕ) → (u : J) → Shape R d u → Finset J
  | 0, u, _ => {u}
  | d + 1, u, f => insert u (Finset.univ.biUnion fun v =>
      (f v).elim ∅ (support d v.1))

/-- Product of vertex weights, including a factor for each repeated vertex. -/
def weight (a : J → ℝ) : (d : ℕ) → (u : J) → Shape R d u → ℝ
  | 0, u, _ => a u
  | d + 1, u, f => a u * ∏ v, (f v).elim 1 (weight a d v.1)

theorem mem_support_root (d : ℕ) (u : J) (t : Shape R d u) : u ∈ support R d u t := by
  cases d <;> simp [support]

omit [DecidableEq J] in
theorem weight_nonneg (a : J → ℝ) (ha : ∀ u, 0 ≤ a u) (d : ℕ) (u : J)
    (t : Shape R d u) : 0 ≤ weight R a d u t := by
  induction d generalizing u with
  | zero => exact ha u
  | succ d ih =>
    apply mul_nonneg (ha u) (Finset.prod_nonneg (fun v _ => ?_))
    change 0 ≤ (t v).elim 1 (weight R a d v.1)
    cases h : t v with
    | none => exact zero_le_one
    | some b => exact ih v.1 b

/-- Increase the available depth by one, preserving the realized tree. -/
def extend : (d : ℕ) → (u : J) → Shape R d u → Shape R (d+1) u
  | 0, _, _ => fun _ => none
  | d+1, _, t => fun v => (t v).map (extend d v.1)

@[simp] theorem support_extend (d : ℕ) (u : J) (t : Shape R d u) :
    support R (d+1) u (extend R d u t) = support R d u t := by
  induction d generalizing u with
  | zero => ext v; simp [support, extend, Finset.mem_biUnion]
  | succ d ih =>
    have h (v : {v // R u v}) :
        ((t v).map (extend R d v.1)).elim ∅ (support R (d+1) v.1) =
          (t v).elim ∅ (support R d v.1) := by
      cases t v with
      | none => rfl
      | some b => exact ih v.1 b
    change insert u (Finset.univ.biUnion _) = insert u (Finset.univ.biUnion _)
    exact congrArg (fun f => insert u (Finset.univ.biUnion f)) (funext h)

omit [DecidableEq J] in
@[simp] theorem weight_extend (a : J → ℝ) (d : ℕ) (u : J) (t : Shape R d u) :
    weight R a (d+1) u (extend R d u t) = weight R a d u t := by
  induction d generalizing u with
  | zero => simp [weight, extend]
  | succ d ih =>
    have h (v : {v // R u v}) :
        ((t v).map (extend R d v.1)).elim 1 (weight R a (d+1) v.1) =
          (t v).elim 1 (weight R a d v.1) := by
      cases t v with
      | none => rfl
      | some b => exact ih v.1 b
    change a u * (∏ v : {v // R u v}, _) = a u * (∏ v : {v // R u v}, _)
    exact congrArg (fun f => a u * ∏ v : {v // R u v}, f v) (funext h)

/-- Total mass of rooted trees of depth at most `d`. -/
def total (a : J → ℝ) (d : ℕ) (u : J) : ℝ := ∑ t : Shape R d u, weight R a d u t

@[simp] theorem total_zero (a : J → ℝ) (u : J) : total R a 0 u = a u := by
  change (∑ _ : PUnit, a u) = a u
  simp

set_option maxHeartbeats 1000000 in
theorem total_succ (a : J → ℝ) (d : ℕ) (u : J) :
    total R a (d+1) u = a u * ∏ v : {v // R u v}, (1 + total R a d v.1) := by
  classical
  letI (v : {v // R u v}) : Fintype (Shape R d v.1) := shapeFintype R d v.1
  change (∑ t : (v : {v // R u v}) → Option (Shape R d v.1),
    a u * ∏ v, (t v).elim 1 (weight R a d v.1)) = _
  rw [← Finset.mul_sum]
  congr 1
  calc
    _ = ∏ v : {v // R u v}, ∑ t : Option (Shape R d v.1), t.elim 1 (weight R a d v.1) :=
      (Fintype.prod_sum (fun (v : {v // R u v}) (t : Option (Shape R d v.1)) =>
        t.elim 1 (weight R a d v.1))).symm
    _ = _ := by simp [total, Fintype.sum_option]

def leaf : (d : ℕ) → (u : J) → Shape R d u
  | 0, _ => PUnit.unit
  | _+1, _ => fun _ => none

@[simp] theorem support_leaf (d : ℕ) (u : J) : support R d u (leaf R d u) = {u} := by
  cases d
  · rfl
  · ext v; simp [support, leaf, Finset.mem_biUnion]

omit [DecidableEq J] in
@[simp] theorem weight_leaf (a : J → ℝ) (d : ℕ) (u : J) : weight R a d u (leaf R d u) = a u := by
  cases d <;> simp [weight, leaf]

private theorem univ_biUnion_split {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]
    (f : A → Finset B) (j : A) :
    Finset.univ.biUnion f = f j ∪ (Finset.univ.erase j).biUnion f := by
  calc
    _ = (insert j (Finset.univ.erase j)).biUnion f := by simp
    _ = _ := Finset.biUnion_insert

private theorem replace_child_add (a : J → ℝ) (d : ℕ) (u v : J)
    (t : Shape R (d+1) u) (j : {j // R u j}) (b : Shape R d j.1)
    (hs : support R d j.1 b = insert v ((t j).elim ∅ (support R d j.1)))
    (hw : weight R a d j.1 b = a v * (t j).elim 1 (weight R a d j.1)) :
    ∃ t' : Shape R (d+1) u, support R (d+1) u t' = insert v (support R (d+1) u t) ∧
      weight R a (d+1) u t' = a v * weight R a (d+1) u t := by
  classical
  let t' : Shape R (d+1) u := Function.update t j (some b)
  refine ⟨t', ?_, ?_⟩
  · let s (k : {k // R u k}) := (t k).elim ∅ (support R d k.1)
    let s' (k : {k // R u k}) := (t' k).elim ∅ (support R d k.1)
    change insert u (Finset.univ.biUnion s') = insert v (insert u (Finset.univ.biUnion s))
    have hpart : (Finset.univ.erase j).biUnion s' = (Finset.univ.erase j).biUnion s := by
      apply Finset.biUnion_congr rfl
      intro k hk
      simp [s, s', t', Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    have hhead : s' j = insert v (s j) := by simpa [s', t', s] using hs
    rw [univ_biUnion_split s' j, univ_biUnion_split s j, hpart, hhead]
    simp [Finset.insert_union, Finset.insert_comm]
  · let w (k : {k // R u k}) := (t k).elim 1 (weight R a d k.1)
    let w' (k : {k // R u k}) := (t' k).elim 1 (weight R a d k.1)
    change a u * (∏ k, w' k) = a v * (a u * (∏ k, w k))
    have hpart : (∏ k ∈ Finset.univ.erase j, w' k) = ∏ k ∈ Finset.univ.erase j, w k := by
      apply Finset.prod_congr rfl
      intro k hk
      simp [w', t', w, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    have hhead : w' j = a v * w j := by simpa [w', t', w] using hw
    rw [← Finset.mul_prod_erase Finset.univ w' (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ w (Finset.mem_univ j), hpart, hhead]
    ring

private theorem add_child_at_root (a : J → ℝ) (d : ℕ) (u v : J)
    (t : Shape R (d+1) u) (huv : R u v) (hv : v ∉ support R (d+1) u t) :
    ∃ t' : Shape R (d+1) u, support R (d+1) u t' = insert v (support R (d+1) u t) ∧
      weight R a (d+1) u t' = a v * weight R a (d+1) u t := by
  let j : {j // R u j} := ⟨v, huv⟩
  have hj : t j = none := by
    cases h : t j with
    | none => rfl
    | some b =>
      exfalso
      apply hv
      apply Finset.mem_insert_of_mem
      apply Finset.mem_biUnion.mpr
      exact ⟨j, Finset.mem_univ _, by simpa only [h, Option.elim_some] using mem_support_root R d v b⟩
  refine replace_child_add R a d u v t j (leaf R d v) ?_ ?_
  · simp [hj, j]
  · simp [hj, j]

/-- A fresh vertex adjacent to a tree can be added as a leaf. Its weight is
introduced exactly once. -/
theorem attach (a : J → ℝ) (d : ℕ) (u p v : J)
    (t : Shape R d u) (hp : p ∈ support R d u t) (hpv : R p v)
    (hv : v ∉ support R d u t) :
    ∃ t' : Shape R (d+1) u, support R (d+1) u t' = insert v (support R d u t) ∧
      weight R a (d+1) u t' = a v * weight R a d u t := by
  induction d generalizing u p with
  | zero =>
    have h : p = u := Finset.mem_singleton.mp hp
    subst p
    have hh := add_child_at_root R a 0 u v (extend R 0 u t) hpv (by simpa using hv)
    simpa only [support_extend, weight_extend] using hh
  | succ d ih =>
    by_cases hroot : p = u
    · subst p
      have hh := add_child_at_root R a (d+1) u v (extend R (d+1) u t) hpv (by simpa using hv)
      simpa only [support_extend, weight_extend] using hh
    let new := extend R (d+1) u t
    obtain ⟨j, hj, hm⟩ := Finset.mem_biUnion.mp (Finset.mem_insert.mp hp |>.resolve_left hroot)
    cases h : t j with
    | none => simp [h] at hm
    | some b =>
      have hsub : support R d j.1 b ⊆ support R (d+1) u t := by
        intro x hx
        apply Finset.mem_insert_of_mem
        exact Finset.mem_biUnion.mpr ⟨j, hj, by simpa [h] using hx⟩
      obtain ⟨t', hs, hw⟩ := ih j.1 p b (by simpa [h] using hm) hpv (fun hx => hv (hsub hx))
      have hnew : new j = some (extend R d j.1 b) := by simp [new, extend, h]
      have hh := replace_child_add R a (d+1) u v new j t'
        (by simpa only [hnew, Option.elim_some, support_extend] using hs)
        (by simpa only [hnew, Option.elim_some, weight_extend] using hw)
      simpa only [new, support_extend, weight_extend] using hh

private theorem anchored_subtree (a : J → ℝ) (S : Finset J) (u : J) (hu : u ∈ S)
    (hreach : ∀ v ∈ S, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ R a b) u v)
    (d : ℕ) (hd : d + 1 ≤ S.card) :
    ∃ t : Shape R d u, support R d u t ⊆ S ∧ (support R d u t).card = d+1 ∧
      weight R a d u t = ∏ v ∈ support R d u t, a v := by
  induction d with
  | zero =>
    refine ⟨leaf R 0 u, by simpa using hu, by simp, by simp⟩
  | succ d ih =>
    obtain ⟨t, ht, hc, hw⟩ := ih (by omega)
    let T := support R d u t
    have hn : ¬ S ⊆ T := fun h => by
      have hle := Finset.card_le_card h
      change S.card ≤ (support R d u t).card at hle
      omega
    obtain ⟨v, hv, hvT⟩ := Finset.not_subset.mp hn
    obtain ⟨p, q, hp, hq, _, hqS, hpq⟩ := crossing_edge_of_reach (fun x => x ∈ T)
      (hreach v hv) (mem_support_root R d u t) hvT
    obtain ⟨t', hs', hw'⟩ := attach R a d u p q t hp hpq hq
    refine ⟨t', ?_, ?_, ?_⟩
    · rw [hs']; exact Finset.insert_subset hqS ht
    · rw [hs', Finset.card_insert_of_notMem hq, hc]
    · rw [hw', hs', Finset.prod_insert hq, hw]

/-- Every connected finite vertex set has a tree with its own support and
with each vertex counted exactly once in the weight. -/
theorem realize (a : J → ℝ) (S : Finset J) (u : J) (hu : u ∈ S)
    (hreach : ∀ v ∈ S, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ R a b) u v)
    (d : ℕ) (hd : S.card - 1 ≤ d) :
    ∃ t : Shape R d u, support R d u t = S ∧ weight R a d u t = ∏ v ∈ S, a v := by
  have hpos := Finset.card_pos.mpr (show S.Nonempty from ⟨u, hu⟩)
  induction d, hd using Nat.le_induction with
  | base =>
    obtain ⟨t, hs, hc, hw⟩ := anchored_subtree R a S u hu hreach (S.card-1) (by omega)
    have heq := Finset.eq_of_subset_of_card_le hs (by omega)
    exact ⟨t, heq, by rwa [heq] at hw⟩
  | succ d _ ih =>
    obtain ⟨t, hs, hw⟩ := ih
    exact ⟨extend R d u t, by simpa using hs, by simpa using hw⟩

/-- The spanning-tree overcount, with the one-vertex tree excluded. -/
theorem connected_sum_le (a : J → ℝ) (ha : ∀ u, 0 ≤ a u) (u : J)
    (F : Finset (Finset J)) (d : ℕ)
    (hF : ∀ S ∈ F, 2 ≤ S.card ∧ S.card - 1 ≤ d ∧ u ∈ S ∧
      ∀ v ∈ S, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ R a b) u v) :
    (∑ S ∈ F, ∏ v ∈ S, a v) ≤ total R a d u - a u := by
  classical
  have hchoose (S : ↥F) := realize R a S.1 u (hF S.1 S.2).2.2.1
    (hF S.1 S.2).2.2.2 d (hF S.1 S.2).2.1
  choose f hs hw using hchoose
  let e : ↥F ↪ Shape R d u := ⟨f, fun x y h => Subtype.ext (by rw [← hs x, ← hs y, h])⟩
  have he : F.attach.map e ⊆ Finset.univ.erase (leaf R d u) := by
    intro t ht
    obtain ⟨S, _, rfl⟩ := Finset.mem_map.mp ht
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h
    have hsize := (hF S.1 S.2).1
    have heq : S.1 = {u} := by rw [← hs S]; exact (congrArg (support R d u) h).trans (support_leaf R d u)
    simp [heq] at hsize
  calc
    _ = ∑ t ∈ F.attach.map e, weight R a d u t := by
      rw [Finset.sum_map, ← Finset.sum_attach F (fun S => ∏ v ∈ S, a v)]
      exact Finset.sum_congr rfl (fun s _ => (hw s).symm)
    _ ≤ ∑ t ∈ Finset.univ.erase (leaf R d u), weight R a d u t :=
      Finset.sum_le_sum_of_subset_of_nonneg he (fun t _ _ => weight_nonneg R a ha d u t)
    _ = _ := by
      have hh := Finset.sum_erase_add Finset.univ (weight R a d u) (Finset.mem_univ (leaf R d u))
      rw [weight_leaf] at hh
      dsimp [total]
      linarith

end ClusterTree

end
end LeanPapers.LowRankCuts
