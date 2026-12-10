import LeanPapers.DirectSums.DSWeighted

/-! The strict cross-rank upper bound from Theorem 7.2(b). -/

namespace LeanPapers.DirectSums.DS
open scoped BigOperators Classical

variable {X Y Z L : Type*} {n : ℕ}

private def multiplicity {U V : Type*} (rows : Finset U)
    (p : U → V) [DecidableEq V] (v : V) : ℕ :=
  (rows.filter (fun x => p x = v)).card

private theorem sum_multiplicity {U V : Type*} (rows : Finset U) (p : U → V)
    [DecidableEq V] :
    ∑ v ∈ rows.image p, multiplicity rows p v = rows.card := by
  classical
  exact (Finset.card_eq_sum_card_image p rows).symm

private theorem sum_where_project {U V : Type*} (rows : Finset U) (p : U → V)
    [DecidableEq V] (P : V → Prop) [DecidablePred P] :
    (∑ x ∈ rows, if P (p x) then (0 : ℕ) else 1) =
      (∑ v ∈ rows.image p, if P v then 0
        else multiplicity rows p v) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem p hx)]
  apply Finset.sum_congr rfl
  intro v _
  let F := rows.filter (fun x => p x = v)
  calc
    _ = ∑ _x ∈ F, if P v then 0 else 1 := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    _ = _ := by
      by_cases h : P v <;> simp [h, F, multiplicity]

set_option maxHeartbeats 1000000 in
private theorem kept_failure_le {U V : Type*} (rows : Finset U)
    (p : U → (Fin (n + 1) → V)) [DecidableEq (Fin (n + 1) → V)] {k a : ℕ}
    (hn : rows.Nonempty) (hk : 0 < k)
    (hV : AtMost (↑(rows.image p) : Set (Fin (n + 1) → V)) k a)
    (s : FiberSelection (rows.image p) (multiplicity rows p) k) :
    (∑ i, ∑ x ∈ rows, if p x ∈ s.keep i (deleteCoord i (p x)) then 0 else 1) + a
      ≤ a * rows.card := by
  classical
  have hp : ∃ v ∈ rows.image p, 0 < multiplicity rows p v := by
    obtain ⟨x, hx⟩ := hn
    exact ⟨p x, Finset.mem_image_of_mem p hx,
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩⟩
  have hb := weighted_strict_fiber_bound s hk hV hp
  have hmass := sum_multiplicity rows p
  have hsum (i : Fin (n + 1)) :
      (∑ x ∈ rows, if p x ∈ s.keep i (deleteCoord i (p x)) then 0 else 1) =
        ∑ v ∈ rows.image p, if v ∈ s.keep i (deleteCoord i v) then 0
          else multiplicity rows p v := by
    exact
      sum_where_project rows p (fun v => v ∈ s.keep i (deleteCoord i v))
  have hs : (∑ i : Fin (n + 1), ∑ x ∈ rows,
      if p x ∈ s.keep i (deleteCoord i (p x)) then 0 else 1) =
      ∑ i : Fin (n + 1), ∑ v ∈ rows.image p,
        if v ∈ s.keep i (deleteCoord i v) then 0 else multiplicity rows p v :=
    Finset.sum_congr rfl (fun i _ => hsum i)
  exact (congrArg (fun z : ℕ => z + a) hs).le.trans
    (hb.trans_eq (congrArg (fun z : ℕ => a * z) hmass))

private theorem product_fiber_count {q k l : ℕ}
    {rows : Finset (Fin (n + 1) → Y × L)} (hc : Cube q rows)
    (p : (Fin (n + 1) → Y × L) → (Fin (n + 1) → Y))
    (r : (Fin (n + 1) → Y × L) → (Fin (n + 1) → L))
    (hp : ∀ x i, p x i = (x i).1) (hr : ∀ x i, r x i = (x i).2)
    [DecidableEq Y] [DecidableEq L]
    (sl : FiberSelection (rows.image p) (multiplicity rows p) k)
    (sr : FiberSelection (rows.image r) (multiplicity rows r) l) (i : Fin (n + 1)) :
    (q + 1 - k * l) * rows.card ≤ (q + 1) *
      (∑ x ∈ rows, if p x ∈ sl.keep i (deleteCoord i (p x)) ∧
        r x ∈ sr.keep i (deleteCoord i (r x)) then (0 : ℕ) else 1) := by
  classical
  let U := rows.image (deleteCoord i)
  let Good (x : Fin (n + 1) → Y × L) :=
    p x ∈ sl.keep i (deleteCoord i (p x)) ∧ r x ∈ sr.keep i (deleteCoord i (r x))
  change (q + 1 - k*l) * rows.card ≤
    (q+1) * (∑ x ∈ rows, if Good x then 0 else 1)
  conv_lhs => rw [Finset.card_eq_sum_card_image (deleteCoord i) rows, Finset.mul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (t := U)
    (fun x hx => Finset.mem_image_of_mem (deleteCoord i) hx), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z hz
  let F := deletionFiber rows i z
  let G := F.filter Good
  have hlarge : q + 1 ≤ F.card := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have heq : F = directionFiber rows i x := by
      ext y
      change y ∈ deletionFiber rows i (deleteCoord i x) ↔ _
      simp [directionFiber, deleteCoord_eq_iff]
    rw [heq]
    exact (cube_iff_fiber_card.mp hc).2 x hx i
  have hgood : G.card ≤ k * l := by
    let LP := sl.keep i (Prod.fst ∘ z)
    let RP := sr.keep i (Prod.snd ∘ z)
    have hmaps : ∀ x ∈ G, (p x, r x) ∈ LP ×ˢ RP := by
      intro x hx
      obtain ⟨hxF, hg⟩ := Finset.mem_filter.mp hx
      have hdel := (mem_deletionFiber.mp hxF).2
      have e₁ : deleteCoord i (p x) = Prod.fst ∘ z := by
        ext a
        simp [deleteCoord, hp, ← hdel]
      have e₂ : deleteCoord i (r x) = Prod.snd ∘ z := by
        ext a
        simp [deleteCoord, hr, ← hdel]
      apply Finset.mem_product.mpr
      change p x ∈ sl.keep i (Prod.fst ∘ z) ∧ r x ∈ sr.keep i (Prod.snd ∘ z)
      rw [← e₁, ← e₂]
      exact hg
    have hinj : Set.InjOn (fun x => (p x, r x)) (G : Set (Fin (n + 1) → Y × L)) := by
      intro x _ x' _ he
      funext j
      exact Prod.ext (by simpa [hp] using congrFun (congrArg Prod.fst he) j)
        (by simpa [hr] using congrFun (congrArg Prod.snd he) j)
    refine (Finset.card_le_card_of_injOn _ hmaps hinj).trans ?_
    rw [Finset.card_product, sl.card_keep, sr.card_keep]
    exact Nat.mul_le_mul (min_le_left _ _) (min_le_left _ _)
  have hsub : G ⊆ F := Finset.filter_subset _ _
  have hsum : (∑ x ∈ F, if Good x then (0 : ℕ) else 1) = F.card - G.card := by
    have heq : F.filter (fun x => ¬ Good x) = F \ G := by
      ext x
      by_cases hx : x ∈ F <;> simp [G, hx]
    rw [← Finset.card_sdiff_of_subset hsub, ← heq, Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : Good x <;> simp [h]
  have heqF : rows.filter (fun a => deleteCoord i a = z) = F := by
    ext x
    simp [F]
  rw [heqF]
  change (q + 1 - k * l) * F.card ≤ (q + 1) * (∑ x ∈ F, if Good x then 0 else 1)
  rw [hsum, Nat.sub_mul, Nat.mul_sub]
  have hc' : (q + 1) * G.card ≤ (k * l) * F.card :=
    (Nat.mul_le_mul_left _ hgood).trans
      (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left (k * l) hlarge)
  omega

/-- Integral form of the strict cross-rank bound, including zero marginal
dimensions. The correction term is positive whenever a marginal bound is. -/
theorem crossRank_product_count {F : Set (X → Y)} {G : Set (Z → L)}
    {k l q a b : ℕ} (hk : 0 < k) (hl : 0 < l) (hkl : k*l ≤ q)
    (hF : AtMost F k a) (hG : AtMost G l b)
    (h : HasDim (product F G) q (n + 1)) :
    (n + 1) * (q + 1 - k*l) < (q + 1) * (a + b) := by
  classical
  obtain ⟨x, rows, hc, hrep⟩ := h
  let p (v : Fin (n + 1) → Y × L) (j : Fin (n + 1)) := (v j).1
  let r (v : Fin (n + 1) → Y × L) (j : Fin (n + 1)) := (v j).2
  let V := rows.image p
  let W := rows.image r
  have hV : AtMost (↑V : Set (Fin (n+1) → Y)) k a :=
    atMost_of_indexed_trace k a hk hF (Prod.fst ∘ x) (by
      intro v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨_, ⟨f, hf, g, hg, rfl⟩, he⟩ := hrep u hu
      exact ⟨f, hf, funext fun j => congrArg Prod.fst (he j)⟩)
  have hW : AtMost (↑W : Set (Fin (n+1) → L)) l b :=
    atMost_of_indexed_trace l b hl hG (Prod.snd ∘ x) (by
      intro v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨_, ⟨f, hf, g, hg, rfl⟩, he⟩ := hrep u hu
      exact ⟨g, hg, funext fun j => congrArg Prod.snd (he j)⟩)
  let sl := heaviestFiberSelection V (multiplicity rows p) k
  let sr := heaviestFiberSelection W (multiplicity rows r) l
  let failL (i : Fin (n+1)) := ∑ u ∈ rows, if p u ∈ sl.keep i (deleteCoord i (p u)) then 0 else 1
  let failR (i : Fin (n+1)) := ∑ u ∈ rows, if r u ∈ sr.keep i (deleteCoord i (r u)) then 0 else 1
  have hL : (∑ i, failL i) + a ≤ a * rows.card := kept_failure_le rows p hc.nonempty hk hV sl
  have hR : (∑ i, failR i) + b ≤ b * rows.card := kept_failure_le rows r hc.nonempty hl hW sr
  have hLR : (∑ i, (failL i + failR i)) + (a+b) ≤ (a+b) * rows.card := by
    rw [Finset.sum_add_distrib, Nat.add_mul]
    omega
  have hlocal (i : Fin (n+1)) :
      (q+1-k*l) * rows.card ≤ (q+1) * (failL i + failR i) := by
    refine (product_fiber_count hc p r
      (fun _ _ => rfl) (fun _ _ => rfl) sl sr i).trans ?_
    apply Nat.mul_le_mul_left
    unfold failL failR
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro u _
    by_cases h1 : p u ∈ sl.keep i (deleteCoord i (p u)) <;>
      by_cases h2 : r u ∈ sr.keep i (deleteCoord i (r u)) <;> simp [h1, h2]
  have htotal : (n+1) * (q+1-k*l) * rows.card ≤ (q+1) * ∑ i, (failL i + failR i) := by
    rw [Finset.mul_sum]
    simpa [Nat.nsmul_eq_mul, Nat.mul_assoc] using
      (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlocal i))
  let d := a+b
  have hn := Finset.card_pos.mpr hc.nonempty
  change (∑ i, (failL i + failR i)) + d ≤ d * rows.card at hLR
  by_cases hd : 0 < d
  · have hlt : (∑ i, (failL i + failR i)) < d * rows.card := by omega
    have hmul := htotal.trans_lt (Nat.mul_lt_mul_of_pos_left hlt (Nat.succ_pos q))
    rw [← Nat.mul_assoc] at hmul
    exact Nat.lt_of_mul_lt_mul_right hmul
  · have hd0 : d = 0 := by omega
    have hf : (∑ i, (failL i + failR i)) = 0 := by
      rw [hd0, Nat.zero_mul] at hLR
      omega
    have hleft : 0 < (n+1) * (q+1-k*l) * rows.card :=
      Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (by omega)) hn
    rw [hf, Nat.mul_zero] at htotal
    omega

/-- A product witness above the threshold obeys the strict bound whenever
the sum of the marginal ranks is positive. -/
theorem crossRank_product_strict_upper {F : Set (X → Y)} {G : Set (Z → L)}
    {k l q a b m : ℕ} (hk : 0 < k) (hl : 0 < l) (hkl : k*l ≤ q)
    (hF : AtMost F k a) (hG : AtMost G l b) (hab : 0 < a+b)
    (h : HasDim (product F G) q m) :
    m * (q + 1 - k*l) < (q + 1) * (a+b) := by
  cases m with
  | zero => simpa using Nat.mul_pos (Nat.succ_pos q) hab
  | succ n =>
    exact crossRank_product_count hk hl hkl hF hG h

theorem crossRank_product_zero {F : Set (X → Y)} {G : Set (Z → L)}
    {k l q : ℕ} (hk : 0 < k) (hl : 0 < l) (hkl : k*l ≤ q)
    (hF : AtMost F k 0) (hG : AtMost G l 0) :
    AtMost (product F G) q 0 := by
  intro m hm
  cases m with
  | zero => exact le_rfl
  | succ n =>
    have h := crossRank_product_count hk hl hkl hF hG hm
    simp at h

end LeanPapers.DirectSums.DS





