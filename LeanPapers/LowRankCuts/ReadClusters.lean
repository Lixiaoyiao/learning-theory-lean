import LeanPapers.LowRankCuts.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Relation
import Mathlib.Analysis.SpecialFunctions.Exp

/-! The finite support combinatorics of Claim B.4 and Lemma B.7(1). -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical

noncomputable section

/-- Double counting the incidences of a read-bounded family of supports. -/
theorem sum_support_card_le_read {I J : Type*} [DecidableEq I] [Fintype J]
    (S : J → Finset I) (r : ℕ)
    (hr : ∀ x, (Finset.univ.filter (fun j => x ∈ S j)).card ≤ r) :
    (∑ j, (S j).card) ≤ r * (Finset.univ.biUnion S).card := by
  classical
  let U := Finset.univ.biUnion S
  have hs (j : J) : U.filter (fun x => x ∈ S j) = S j := by
    ext x
    simp only [U, Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, h⟩, h⟩⟩
  calc
    _ = ∑ j, ∑ x ∈ U, if x ∈ S j then (1 : ℕ) else 0 := by
      simp only [← Finset.sum_filter, ← Finset.card_eq_sum_ones, hs]
    _ = ∑ x ∈ U, (Finset.univ.filter (fun j => x ∈ S j)).card := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    _ ≤ ∑ _x ∈ U, r := Finset.sum_le_sum (fun x _ => hr x)
    _ = _ := by simp [U, Nat.mul_comm]

/-- The two-support separation converts to a lower bound on their union. The
symmetric difference is written as two disjoint directed differences. -/
theorem separated_pair_union_gain {I : Type*} [DecidableEq I] (S T : Finset I)
    {a u : ℝ} (huS : u ≤ S.card) (huT : u ≤ T.card)
    (hsep : a * u ≤ ((S \ T).card : ℝ) + (T \ S).card) :
    (1+a/2)*u ≤ (S ∪ T).card := by
  have h₁ : ((S \ T).card : ℝ) + T.card = (S ∪ T).card := by
    exact_mod_cast Finset.card_sdiff_add_card S T
  have h₂ : ((T \ S).card : ℝ) + S.card = (S ∪ T).card := by
    exact_mod_cast (Finset.card_sdiff_add_card T S).trans (congrArg Finset.card (Finset.union_comm T S))
  nlinarith

/-- The minimum-width component root keeps its full contribution, with a
fixed positive fraction of all the other widths. This is (14). -/
theorem component_union_gain {r a u v W : ℝ} (hr : 0 < r) (ha : 0 ≤ a)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hpair : (1+a/2)*u ≤ W) (hread : u+v ≤ r*W) :
    u + min (a/(4*r)) (1/(2*r)) * v ≤ W := by
  by_cases h : v ≤ 2*r*u
  · have ha' : 0 ≤ a/(4*r) := by positivity
    have hmul : (a/(4*r))*v ≤ (a/(4*r))*(2*r*u) :=
      mul_le_mul_of_nonneg_left h ha'
    have heq : a/(4*r)*(2*r*u) = a/2*u := by
      field_simp [hr.ne']
      ring
    calc
      _ ≤ u + (a/(4*r))*v := add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hv)
      _ ≤ (1+a/2)*u := by rw [heq] at hmul; linarith
      _ ≤ _ := hpair
  · have hru : u ≤ v/(2*r) := (le_div_iff₀ (by positivity)).2 (by nlinarith)
    have hvW : v/r ≤ W := (div_le_iff₀ hr).2 (by linarith)
    have he : (1/(2*r))*v + v/(2*r) = v/r := by
      field_simp [hr.ne']
      ring
    calc
      _ ≤ u + (1/(2*r))*v := add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hv)
      _ ≤ _ := by rw [← he] at hvW; linarith

/-- As a rooted tree is traversed in parent-before-child order, every variable
in the root which is absent anywhere is lost across a parent edge. -/
theorem root_support_lost_subset {I : Type*} [DecidableEq I] {r : ℕ}
    (S : Fin (r+1) → Finset I) (parent : Fin r → Fin (r+1))
    (hp : ∀ i, (parent i).val < i.succ.val) {x : I} (hx : x ∈ S 0)
    (hmiss : ∃ i, x ∉ S i) :
    x ∈ Finset.univ.biUnion (fun i : Fin r => S (parent i) \ S i.succ) := by
  classical
  let M := Finset.univ.filter (fun i : Fin (r+1) => x ∉ S i)
  have hM : M.Nonempty := by
    obtain ⟨i, hi⟩ := hmiss
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let m := M.min' hM
  have hxm : x ∉ S m := (Finset.mem_filter.mp (M.min'_mem hM)).2
  have hne : m ≠ 0 := fun eq => hxm (eq.symm ▸ hx)
  have hmpos : 0 < m.val := Nat.pos_of_ne_zero (fun eq => hne (Fin.ext eq))
  let j : Fin r := m.pred hne
  have hj : j.succ = m := Fin.succ_pred _ _
  have hpar : x ∈ S (parent j) := by
    by_contra hn
    have hmem : parent j ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
    have hle := M.min'_le _ hmem
    have hlt : (parent j).val < m.val := by simpa [hj] using hp j
    exact (not_lt_of_ge hle) hlt
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
    Finset.mem_sdiff.mpr ⟨hpar, by simpa [hj] using hxm⟩⟩

/-- With relative symmetric difference small on every edge, a read-`r)
family cannot support a rooted connected traversal on `r+1` terms.
This is the counting contradiction in Claim B.4. -/
theorem no_read_rooted_cluster {I : Type*} [DecidableEq I] {r : ℕ}
    (S : Fin (r+1) → Finset I) (parent : Fin r → Fin (r+1))
    (hp : ∀ i, (parent i).val < i.succ.val) (hr₀ : (S 0).Nonempty)
    {a : ℝ} (ha : 0 ≤ a) (hsmall : (r : ℝ)*a*(1+a)^r < 1)
    (hclose : ∀ i : Fin r,
      ((S (parent i) \ S i.succ).card : ℝ) + (S i.succ \ S (parent i)).card ≤
        a * min ((S (parent i)).card : ℝ) ((S i.succ).card : ℝ))
    (hread : ∀ x, (Finset.univ.filter (fun j => x ∈ S j)).card ≤ r) :
    False := by
  classical
  let u : ℝ := (S 0).card
  have hu : 0 < u := by
    dsimp [u]
    exact_mod_cast hr₀.card_pos
  have hc (i : Fin r) : ((S i.succ).card : ℝ) ≤ (1+a)*((S (parent i)).card : ℝ) := by
    have hd := hclose i
    have hmin := mul_le_mul_of_nonneg_left
      (min_le_left ((S (parent i)).card : ℝ) ((S i.succ).card : ℝ)) ha
    have hcard : ((S i.succ).card : ℝ) ≤
        ((S i.succ \ S (parent i)).card : ℝ) + (S (parent i)).card := by
      exact_mod_cast Finset.card_le_card_sdiff_add_card (s := S i.succ) (t := S (parent i))
    nlinarith
  have hwidth (i : Fin (r+1)) : ((S i).card : ℝ) ≤ (1+a)^i.val * u := by
    generalize hn : i.val = n
    induction n using Nat.strong_induction_on generalizing i with
    | h n ih =>
      by_cases hi : i = 0
      · subst i
        simp [u, ← hn]
      · let j : Fin r := i.pred hi
        have hj : j.succ = i := Fin.succ_pred _ _
        have hp' : (parent j).val < n := by simpa [hj, hn] using hp j
        calc
          _ = ((S j.succ).card : ℝ) := by rw [hj]
          _ ≤ (1+a)*((S (parent j)).card : ℝ) := hc j
          _ ≤ (1+a)*((1+a)^(parent j).val*u) :=
            mul_le_mul_of_nonneg_left (ih _ hp' _ rfl) (by positivity)
          _ = (1+a)^((parent j).val+1)*u := by rw [pow_succ']; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by linarith) (by omega)) hu.le
  let lost (i : Fin r) := S (parent i) \ S i.succ
  let U := Finset.univ.biUnion lost
  have hLost (i : Fin r) : ((lost i).card : ℝ) ≤ a * (1+a)^r * u := by
    have hpar : (parent i).val ≤ r := by have := (parent i).isLt; omega
    have hw := (hwidth (parent i)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hpar) hu.le)
    have hd := hclose i
    have hmin := mul_le_mul_of_nonneg_left
      (min_le_left ((S (parent i)).card : ℝ) ((S i.succ).card : ℝ)) ha
    have hb := mul_le_mul_of_nonneg_left hw ha
    change ((S (parent i) \ S i.succ).card : ℝ) ≤ _
    linarith [show (0 : ℝ) ≤ ((S i.succ \ S (parent i)).card : ℝ) from Nat.cast_nonneg _]
  have hcover : (U.card : ℝ) < u := by
    calc
      _ ≤ ∑ i, ((lost i).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin r))) (t := lost)
      _ ≤ ∑ _i : Fin r, a*(1+a)^r*u := Finset.sum_le_sum (fun i _ => hLost i)
      _ = ((r : ℝ)*a*(1+a)^r)*u := by simp [nsmul_eq_mul, mul_assoc]
      _ < u := by simpa using mul_lt_mul_of_pos_right hsmall hu
  have hsome : ∃ x ∈ S 0, x ∉ U := by
    by_contra! hh
    have hh' : S 0 ⊆ U := hh
    exact (not_le_of_gt hcover) (by dsimp [u]; exact_mod_cast Finset.card_le_card hh')
  obtain ⟨x, hx, hxU⟩ := hsome
  have hAll (i : Fin (r+1)) : x ∈ S i := by
    by_contra hm
    exact hxU (root_support_lost_subset S parent hp hx ⟨i, hm⟩)
  have hz := hread x
  simp [hAll] at hz


theorem crossing_edge_of_reach {J : Type*} {R : J → J → Prop}
    (inside : J → Prop) {x y : J} (hh : Relation.ReflTransGen R x y)
    (hx : inside x) (hy : ¬inside y) :
    ∃ a b, inside a ∧ ¬inside b ∧ R a b := by
  induction hh with
  | refl => exact (hy hx).elim
  | @tail a b _ hh ih =>
    by_cases ha : inside a
    · exact ⟨a, b, ha, hy, hh⟩
    · exact ih ha

/-- Traverse any finite connected set in parent-before-child order, stopping at
a prescribed cardinality. Reachability uses only edges inside the set. -/
theorem exists_connected_traversal {J : Type*} [DecidableEq J] (F : Finset J) (R : J → J → Prop)
    (hR : ∀ x ∈ F, ∀ y ∈ F, Relation.ReflTransGen
      (fun a b => a ∈ F ∧ b ∈ F ∧ R a b) x y)
    (n : ℕ) (hn : n ≤ F.card) :
    ∃ v : Fin n ↪ J, (∀ i, v i ∈ F) ∧
      ∀ i, 0 < i.val → ∃ j, j.val < i.val ∧ R (v j) (v i) := by
  classical
  induction n with
  | zero =>
    exact ⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i⟩
  | succ n ih =>
    cases n with
    | zero =>
      have hF : F.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := hF
      exact ⟨⟨fun _ => x, fun i j _ => Fin.ext (by omega)⟩,
        fun _ => hx, fun i hi => (show False by omega).elim⟩
    | succ n =>
      obtain ⟨v, hv, hvp⟩ := ih (by omega)
      let S := Finset.univ.map v
      have hS : S ⊆ F := fun x hx => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
        exact hv i
      have hcard : S.card = n+1 := by simp [S]
      have hnot : ¬ F ⊆ S := fun ht => by
        have := Finset.card_le_card ht
        omega
      obtain ⟨y, hy, hyS⟩ := Finset.not_subset.mp hnot
      have hreach := hR (v 0) (hv 0) y hy
      obtain ⟨a, b, haS, hbS, _, hbF, hab⟩ :=
        crossing_edge_of_reach (fun x => x ∈ S) hreach
          (Finset.mem_map.mpr ⟨0, Finset.mem_univ _, rfl⟩) hyS
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp haS
      have hbr : b ∉ Set.range v := fun h => by
        obtain ⟨i, hi⟩ := h
        exact hbS (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi⟩)
      let w : Fin (n + 2) ↪ J :=
        ⟨Fin.snoc v b, Fin.snoc_injective_of_injective v.injective hbr⟩
      have hcast (i : Fin (n+1)) : w i.castSucc = v i := @Fin.snoc_castSucc (n+1) (fun _ => J) b (fun k => v k) i
      have hlast : w (Fin.last (n+1)) = b :=
        @Fin.snoc_last (n+1) (fun _ => J) b (fun k => v k)
      refine ⟨w, ?_, ?_⟩
      · intro i
        cases i using Fin.lastCases with
        | last => rw [hlast]; exact hbF
        | cast i => rw [hcast]; exact hv i
      · intro i hi
        cases i using Fin.lastCases with
        | last =>
          refine ⟨j.castSucc, by simpa only [Fin.val_castSucc, Fin.val_last] using j.isLt, ?_⟩
          rw [hcast, hlast]
          exact hab
        | cast i =>
          obtain ⟨k, hk, hkR⟩ := hvp i hi
          refine ⟨k.castSucc, hk, ?_⟩
          rw [hcast, hcast]
          exact hkR

/-- The static cluster bound of Claim B.4 for a connected family of
nonempty long-term supports in the read-r graph. -/
theorem staticCluster_card_le {I J : Type*} [DecidableEq I] [DecidableEq J] [Fintype J]
    (F : Finset J) (S : J → Finset I) (r : ℕ) {a : ℝ}
    (ha : 0 ≤ a) (hsmall : (r : ℝ)*a*(1+a)^r < 1)
    (hnonempty : ∀ j ∈ F, (S j).Nonempty)
    (hR : ∀ x ∈ F, ∀ y ∈ F, Relation.ReflTransGen (fun s t => s ∈ F ∧ t ∈ F ∧
      ((S s \ S t).card : ℝ) + (S t \ S s).card ≤ a * min ((S s).card : ℝ) ((S t).card : ℝ)) x y)
    (hread : ∀ x, (Finset.univ.filter (fun j => x ∈ S j)).card ≤ r) :
    F.card ≤ r := by
  classical
  by_contra hF
  let R (s t : J) := ((S s \ S t).card : ℝ) + (S t \ S s).card ≤
    a * min ((S s).card : ℝ) ((S t).card : ℝ)
  obtain ⟨v, hv, hvp⟩ := exists_connected_traversal F R hR (r+1) (by omega)
  have hp (i : Fin r) : ∃ j, j.val < i.succ.val ∧ R (v j) (v i.succ) :=
    hvp i.succ (by simp)
  choose parent hparent hclose using hp
  have hvr (x : I) : (Finset.univ.filter (fun i => x ∈ S (v i))).card ≤ r := by
    have hc : (Finset.univ.filter (fun i => x ∈ S (v i))).card ≤
        (Finset.univ.filter (fun j => x ∈ S j)).card := by
      apply Finset.card_le_card_of_injOn v
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · exact v.injective.injOn
    exact hc.trans (hread x)
  exact no_read_rooted_cluster (S ∘ v) parent hparent (hnonempty _ (hv 0))
    ha hsmall hclose hvr


private theorem subsetWeights_le_exp {J : Type*} (S : Finset J) (w : J → ℝ)
    (h : ∀ j ∈ S, 0 ≤ w j) :
    (∑ U ∈ S.powerset, ∏ j ∈ U, w j) ≤ Real.exp (∑ j ∈ S, w j) := by
  rw [← Finset.prod_one_add, Real.exp_sum]
  refine Finset.prod_le_prod (fun j hj => by linarith [h j hj]) ?_
  intro j _
  linarith [Real.add_one_le_exp (w j)]

/-- Dropping disjointness constraints in the sum over component unions.
`S` indexes singleton components, `T` indexes nonsingletons, and `A` is
any admissible family with at least one nonsingleton. This is B.7(3). -/
theorem marked_component_sum_le {J : Type*} [DecidableEq J]
    (S T : Finset J) (A : Finset (Finset J × Finset J)) (w : J → ℝ)
    (hw : ∀ j, 0 ≤ w j)
    (hA : ∀ p ∈ A, p.1 ⊆ S ∧ p.2 ⊆ T ∧ p.2.Nonempty) :
    (∑ p ∈ A, (∏ j ∈ p.1, w j) * ∏ j ∈ p.2, w j) ≤
      Real.exp (∑ j ∈ S, w j) * (Real.exp (∑ j ∈ T, w j) - 1) := by
  classical
  let B := T.powerset.erase ∅
  have hsub : A ⊆ S.powerset ×ˢ B := by
    intro p hp
    have ht := hA p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr ht.1,
      Finset.mem_erase.mpr ⟨ht.2.2.ne_empty, Finset.mem_powerset.mpr ht.2.1⟩⟩
  have hnonneg (U : Finset J) : 0 ≤ ∏ j ∈ U, w j :=
    Finset.prod_nonneg (fun j _ => hw j)
  have hb : (∑ U ∈ B, ∏ j ∈ U, w j) + 1 =
      ∑ U ∈ T.powerset, ∏ j ∈ U, w j := by
    simpa only [B, Finset.prod_empty] using
      (Finset.sum_erase_add _ (fun U => ∏ j ∈ U, w j) (Finset.empty_mem_powerset T))
  have hT : (∑ U ∈ B, ∏ j ∈ U, w j) ≤ Real.exp (∑ j ∈ T, w j) - 1 := by
    linarith [subsetWeights_le_exp T w (fun j _ => hw j)]
  calc
    _ ≤ ∑ p ∈ S.powerset ×ˢ B, (∏ j ∈ p.1, w j) * ∏ j ∈ p.2, w j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun p _ _ => mul_nonneg (hnonneg p.1) (hnonneg p.2))
    _ = (∑ U ∈ S.powerset, ∏ j ∈ U, w j) * (∑ U ∈ B, ∏ j ∈ U, w j) := by
      rw [Finset.sum_product]
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ ≤ _ := mul_le_mul (subsetWeights_le_exp S w (fun j _ => hw j)) hT
      (Finset.sum_nonneg (fun U _ => hnonneg U)) (Real.exp_pos _).le

end
end LeanPapers.LowRankCuts
