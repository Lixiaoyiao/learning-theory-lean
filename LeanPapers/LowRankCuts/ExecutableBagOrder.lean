import LeanPapers.LowRankCuts.FiniteReachability
import LeanPapers.LowRankCuts.BagComponents

/-! Executable bag layout, ordered by the smallest center in each component. -/

namespace LeanPapers.LowRankCuts

variable {n : ℕ}

def selectedBagEdgeBool (bag : Fin n → Finset (Fin n)) (sel : Finset (Fin n)) (u v : ↥sel) : Bool :=
  decide (u.val ≠ v.val ∧ (bag u.val ∩ bag v.val).Nonempty)

theorem selectedBagEdgeBool_spec (bag : Fin n → Finset (Fin n)) (sel : Finset (Fin n)) (u v : ↥sel) :
    selectedBagEdgeBool bag sel u v = true ↔ selectedBagEdge bag sel u v := by
  unfold selectedBagEdgeBool selectedBagEdge bagIntersects
  exact decide_eq_true_iff

/-- The selected centers reachable from a selected bag containing the variable. -/
def centersOfVariable (bag : Fin n → Finset (Fin n)) (sel : Finset (Fin n)) (x : Fin n) : Finset (Fin n) :=
  (Finset.univ : Finset ↥sel).biUnion fun u =>
    if x ∈ bag u.val then
      (finiteReachable (selectedBagEdgeBool bag sel) u).map ⟨Subtype.val, Subtype.val_injective⟩
    else ∅

private theorem mem_centersOfVariable (bag : Fin n → Finset (Fin n)) (sel : Finset (Fin n)) (x y : Fin n) :
    y ∈ centersOfVariable bag sel x ↔ ∃ u v : ↥sel, x ∈ bag u.val ∧ v.val = y ∧
      bagComponentOf bag sel u = bagComponentOf bag sel v := by
  have hr (u v : ↥sel) :
      v ∈ finiteReachable (selectedBagEdgeBool bag sel) u ↔
        Relation.ReflTransGen (selectedBagEdge bag sel) u v := by
    rw [mem_finiteReachable]
    exact ⟨fun h => h.mono (fun _ _ he => (selectedBagEdgeBool_spec bag sel _ _).mp he),
      fun h => h.mono (fun _ _ he => (selectedBagEdgeBool_spec bag sel _ _).mpr he)⟩
  constructor
  · intro hy
    obtain ⟨u,_,hu⟩ := Finset.mem_biUnion.mp hy
    by_cases hx : x ∈ bag u.val
    · rw [if_pos hx] at hu
      obtain ⟨v,hv,hvy⟩ := Finset.mem_map.mp hu
      exact ⟨u,v,hx,hvy,Quotient.sound ((hr u v).mp hv)⟩
    · rw [if_neg hx] at hu
      exact (Finset.notMem_empty _ hu).elim
  · rintro ⟨u,v,hx,rfl,huv⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨u, Finset.mem_univ _, ?_⟩
    rw [if_pos hx]
    exact Finset.mem_map.mpr ⟨v, (hr u v).mpr (Quotient.exact huv), rfl⟩

theorem centersOfVariable_eq_component (bag : Fin n → Finset (Fin n)) (sel : Finset (Fin n))
    (b : BagComponent bag sel) (x : Fin n) (hx : x ∈ componentBagUnion bag sel b) :
    centersOfVariable bag sel x = bagComponentCenters bag sel b := by
  classical
  ext y
  constructor
  · intro hy
    obtain ⟨u,v,hu,rfl,he⟩ := (mem_centersOfVariable bag sel x y).mp hy
    have hb : bagComponentOf bag sel u = b := by
      by_contra hn
      exact Finset.disjoint_left.mp (componentBagUnion_disjoint bag sel _ _ hn)
        (memberBag_subset_component bag sel u hu) hx
    exact (mem_componentCenters bag sel b v).mpr (he.symm.trans hb)
  · intro hy
    obtain ⟨u,hu,hxu⟩ := Finset.mem_biUnion.mp hx
    let v : ↥sel := ⟨y, (Finset.mem_filter.mp hy).1⟩
    let u' : ↥sel := ⟨u, (Finset.mem_filter.mp hu).1⟩
    exact (mem_centersOfVariable bag sel x y).mpr ⟨u',v,hxu,rfl,
      ((mem_componentCenters bag sel b u').mp hu).trans ((mem_componentCenters bag sel b v).mp hy).symm⟩

private theorem componentCenters_nonempty (bag : Fin n → Finset (Fin n)) (sel : Finset (Fin n))
    (b : BagComponent bag sel) : (bagComponentCenters bag sel b).Nonempty := by
  induction b using Quotient.inductionOn with
  | h u => exact ⟨u.val, (mem_componentCenters bag sel _ u).mpr rfl⟩

def selectedBagGroup (bag : Fin n → Finset (Fin n)) (sel : Finset (Fin n)) (x : Fin n) : ℕ :=
  let C := centersOfVariable bag sel x
  if h : C.Nonempty then (C.min' h).val else n

private theorem selectedBagGroup_eq_component (bag : Fin n → Finset (Fin n)) (sel : Finset (Fin n))
    (b : BagComponent bag sel) (x : Fin n) :
    selectedBagGroup bag sel x = ((bagComponentCenters bag sel b).min' (componentCenters_nonempty bag sel b)).val ↔
      x ∈ componentBagUnion bag sel b := by
  constructor
  · intro he
    unfold selectedBagGroup at he
    dsimp only at he
    split at he
    · rename_i hx
      have hy := Finset.min'_mem (centersOfVariable bag sel x) hx
      rw [Fin.ext he] at hy
      obtain ⟨u,v,hu,hy,hvu⟩ := (mem_centersOfVariable bag sel x _).mp hy
      let y := (bagComponentCenters bag sel b).min' (componentCenters_nonempty bag sel b)
      have hv : v.val ∈ bagComponentCenters bag sel b := hy ▸ Finset.min'_mem _ _
      rw [← (mem_componentCenters bag sel b v).mp hv, ← hvu]
      exact memberBag_subset_component bag sel u hu
    · exact (((bagComponentCenters bag sel b).min' (componentCenters_nonempty bag sel b)).isLt.ne he.symm).elim
  · intro hx
    unfold selectedBagGroup
    simp only [centersOfVariable_eq_component bag sel b x hx, dif_pos (componentCenters_nonempty bag sel b)]

private def bagKey (bag : Fin n → Finset (Fin n)) (sel : Finset (Fin n)) (x : Fin n) : ℕ :=
  selectedBagGroup bag sel x * n + x.val

private theorem bagKey_lt (bag : Fin n → Finset (Fin n)) (sel : Finset (Fin n)) {x y : Fin n}
    (h : selectedBagGroup bag sel x < selectedBagGroup bag sel y) : bagKey bag sel x < bagKey bag sel y := by
  unfold bagKey
  calc
    _ < selectedBagGroup bag sel x * n + n := Nat.add_lt_add_left x.isLt _
    _ = (selectedBagGroup bag sel x+1)*n := by rw [Nat.add_mul, one_mul]
    _ ≤ selectedBagGroup bag sel y*n := Nat.mul_le_mul_right n h
    _ ≤ _ := Nat.le_add_right _ _

private theorem bagKey_injective (bag : Fin n → Finset (Fin n)) (sel : Finset (Fin n)) :
    Function.Injective (bagKey bag sel) := by
  intro x y he
  have hg : selectedBagGroup bag sel x = selectedBagGroup bag sel y := by
    rcases lt_trichotomy (selectedBagGroup bag sel x) (selectedBagGroup bag sel y) with h | h | h
    · exact ((bagKey_lt bag sel h).ne he).elim
    · exact h
    · exact ((bagKey_lt bag sel h).ne he.symm).elim
  unfold bagKey at he
  rw [hg] at he
  exact Fin.ext (Nat.add_left_cancel he)

private def bagRank (bag : Fin n → Finset (Fin n)) (sel : Finset (Fin n)) (x : Fin n) : Fin n :=
  ⟨(Finset.univ.filter fun y => bagKey bag sel y < bagKey bag sel x).card, by
    let T := Finset.univ.filter (fun y => bagKey bag sel y < bagKey bag sel x)
    have hlt : T.card < (Finset.univ : Finset (Fin n)).card := by
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
      intro h
      have hx : x ∈ T := by rw [h]; exact Finset.mem_univ _
      exact lt_irrefl _ (Finset.mem_filter.mp hx).2
    simpa only [Finset.card_univ, Fintype.card_fin] using hlt⟩

private theorem bagRank_lt (bag : Fin n → Finset (Fin n)) (sel : Finset (Fin n)) {x y : Fin n}
    (h : bagKey bag sel x < bagKey bag sel y) : (bagRank bag sel x).val < (bagRank bag sel y).val := by
  change (Finset.univ.filter fun z => bagKey bag sel z < bagKey bag sel x).card <
    (Finset.univ.filter fun z => bagKey bag sel z < bagKey bag sel y).card
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.trans h⟩
  · intro he
    have hx : x ∈ Finset.univ.filter (fun z => bagKey bag sel z < bagKey bag sel y) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩
    rw [← he] at hx
    exact lt_irrefl _ (Finset.mem_filter.mp hx).2

private theorem bagRank_bijective (bag : Fin n → Finset (Fin n)) (sel : Finset (Fin n)) :
    Function.Bijective (bagRank bag sel) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  intro x y he
  apply bagKey_injective bag sel
  have hv := congrArg Fin.val he
  rcases lt_trichotomy (bagKey bag sel x) (bagKey bag sel y) with h | h | h
  · exact ((bagRank_lt bag sel h).ne hv).elim
  · exact h
  · exact ((bagRank_lt bag sel h).ne hv.symm).elim

private theorem bagRankPreimages_nonempty (bag : Fin n → Finset (Fin n)) (sel : Finset (Fin n)) (x : Fin n) :
    (Finset.univ.filter (fun y => bagRank bag sel y = x)).Nonempty := by
  obtain ⟨y,hy⟩ := (bagRank_bijective bag sel).2 x
  exact ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩⟩

/-- A computable permutation from coordinates to positions. Components
are ordered by their least center, then by original coordinate index. -/
def executableBagOrder (bag : Fin n → Finset (Fin n)) (sel : Finset (Fin n)) : Equiv.Perm (Fin n) where
  toFun := bagRank bag sel
  invFun := fun x => (Finset.univ.filter (fun y => bagRank bag sel y = x)).min' (bagRankPreimages_nonempty bag sel x)
  left_inv := by
    intro x
    apply (bagRank_bijective bag sel).1
    let r := bagRank bag sel x
    exact (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter (fun y => bagRank bag sel y = r))
      (bagRankPreimages_nonempty bag sel r))).2
  right_inv := by
    intro x
    exact (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter (fun y => bagRank bag sel y = x))
      (bagRankPreimages_nonempty bag sel x))).2

theorem executableBagOrder_contiguous (bag : Fin n → Finset (Fin n)) (sel : Finset (Fin n)) :
    ∀ b : BagComponent bag sel,
      contiguousBlock (fun x => (executableBagOrder bag sel x).val) (componentBagUnion bag sel b) := by
  intro b u hu v hv x hux hxv
  have hgu := (selectedBagGroup_eq_component bag sel b u).mpr hu
  have hgv := (selectedBagGroup_eq_component bag sel b v).mpr hv
  apply (selectedBagGroup_eq_component bag sel b x).mp
  apply le_antisymm
  · rw [← hgv]
    exact le_of_not_gt (fun h => (not_lt_of_ge hxv) (bagRank_lt bag sel (bagKey_lt bag sel h)))
  · rw [← hgu]
    exact le_of_not_gt (fun h => (not_lt_of_ge hux) (bagRank_lt bag sel (bagKey_lt bag sel h)))

end LeanPapers.LowRankCuts
