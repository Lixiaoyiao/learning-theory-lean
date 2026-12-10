import LeanPapers.LowRankCuts.BagBlockLayout

/-! Selected components, disjoint bag unions, and the induced order. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical
open LeanPapers.DirectSums.Risk (Law)

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def selectedBagEdge (bag : I → Finset I) (sel : Finset I) (u v : ↥sel) : Prop :=
  bagIntersects bag u.1 v.1

omit [Fintype I] in
private theorem selectedBagEdge_symm (bag : I → Finset I) (sel : Finset I) :
    Symmetric (selectedBagEdge bag sel) := by
  intro x y h
  exact ⟨h.1.symm, (Finset.inter_comm (bag x.1) (bag y.1)) ▸ h.2⟩

def selectedBagSetoid (bag : I → Finset I) (sel : Finset I) : Setoid ↥sel where
  r := Relation.ReflTransGen (selectedBagEdge bag sel)
  iseqv := ⟨fun _ => .refl, fun h => Relation.ReflTransGen.symmetric (selectedBagEdge_symm bag sel) h,
    fun h h' => h.trans h'⟩

abbrev BagComponent (bag : I → Finset I) (sel : Finset I) := Quotient (selectedBagSetoid bag sel)

noncomputable instance (bag : I → Finset I) (sel : Finset I) : Fintype (BagComponent bag sel) :=
  Fintype.ofFinite _

def bagComponentOf (bag : I → Finset I) (sel : Finset I) (v : ↥sel) : BagComponent bag sel :=
  Quotient.mk (selectedBagSetoid bag sel) v

def bagComponentCenters (bag : I → Finset I) (sel : Finset I) (b : BagComponent bag sel) : Finset I :=
  sel.filter (fun v => ∃ h : v ∈ sel, bagComponentOf bag sel ⟨v,h⟩ = b)

omit [Fintype I] in
theorem mem_componentCenters (bag : I → Finset I) (sel : Finset I) (b : BagComponent bag sel)
    (v : ↥sel) : v.1 ∈ bagComponentCenters bag sel b ↔ bagComponentOf bag sel v = b := by
  constructor
  · intro h
    obtain ⟨hv, h⟩ := (Finset.mem_filter.mp h).2
    exact h
  · intro h
    exact Finset.mem_filter.mpr ⟨v.2, v.2, h⟩

def componentBagUnion (bag : I → Finset I) (sel : Finset I) (b : BagComponent bag sel) : Finset I :=
  (bagComponentCenters bag sel b).biUnion bag

omit [Fintype I] in
theorem componentBagUnion_disjoint (bag : I → Finset I) (sel : Finset I) (b b' : BagComponent bag sel)
    (h : b ≠ b') : Disjoint (componentBagUnion bag sel b) (componentBagUnion bag sel b') := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨v, hv, hxv⟩ := Finset.mem_biUnion.mp hy
  let u' : ↥sel := ⟨u, (Finset.mem_filter.mp hu).1⟩
  let v' : ↥sel := ⟨v, (Finset.mem_filter.mp hv).1⟩
  have hu' : bagComponentOf bag sel u' = b := (mem_componentCenters bag sel b u').mp hu
  have hv' : bagComponentOf bag sel v' = b' := (mem_componentCenters bag sel b' v').mp hv
  apply h
  rw [← hu', ← hv']
  apply Quotient.sound
  change Relation.ReflTransGen (selectedBagEdge bag sel) u' v'
  by_cases he : u = v
  · have hsub : u' = v' := Subtype.ext he
    rw [hsub]
  · exact Relation.ReflTransGen.single ⟨he, ⟨x,Finset.mem_inter.mpr ⟨hxu,hxv⟩⟩⟩

omit [Fintype I] in
theorem memberBag_subset_component (bag : I → Finset I) (sel : Finset I) (v : ↥sel) :
    bag v.1 ⊆ componentBagUnion bag sel (bagComponentOf bag sel v) := by
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨v.1, (mem_componentCenters bag sel _ v).mpr rfl, hx⟩

omit [Fintype I] in
private theorem selected_path_in_component (bag : I → Finset I) (sel : Finset I) (u v : ↥sel)
    (h : Relation.ReflTransGen (selectedBagEdge bag sel) u v) :
    let B := bagComponentCenters bag sel (bagComponentOf bag sel u)
    Relation.ReflTransGen (fun x y => x ∈ B ∧ y ∈ B ∧ bagIntersects bag x y) u.1 v.1 := by
  let b := bagComponentOf bag sel u
  let B := bagComponentCenters bag sel b
  have hmem (x : ↥sel) (hx : Relation.ReflTransGen (selectedBagEdge bag sel) u x) : x.1 ∈ B :=
    (mem_componentCenters bag sel b x).mpr (Quotient.sound hx).symm
  change Relation.ReflTransGen (fun x y => x ∈ B ∧ y ∈ B ∧ bagIntersects bag x y) u.1 v.1
  induction h with
  | refl => exact .refl
  | @tail x y hx hxy ih => exact ih.tail ⟨hmem x hx, hmem y (hx.tail hxy), hxy⟩

omit [Fintype I] in
theorem bagComponentCenters_connected (bag : I → Finset I) (sel : Finset I) (b : BagComponent bag sel) :
    ∃ u, rootedConnected (bagIntersects bag) (bagComponentCenters bag sel b) u := by
  induction b using Quotient.inductionOn with
  | h u =>
    refine ⟨u.1, (mem_componentCenters bag sel _ u).mpr rfl, ?_⟩
    intro v hv
    let v' : ↥sel := ⟨v, (Finset.mem_filter.mp hv).1⟩
    have he : bagComponentOf bag sel u = bagComponentOf bag sel v' :=
      ((mem_componentCenters bag sel _ v').mp hv).symm
    exact selected_path_in_component bag sel u v' (Quotient.exact he)

/-- The position map chosen from the bags and the sampled centers. -/
def selectedBagPosition (bag : I → Finset I) (sel : Finset I) : I ≃ Fin (Fintype.card I) :=
  Classical.choose (exists_contiguous_block_order (componentBagUnion bag sel)
    (componentBagUnion_disjoint bag sel))

theorem selectedBagPosition_contiguous (bag : I → Finset I) (sel : Finset I) :
    ∀ b : BagComponent bag sel,
      contiguousBlock (fun x => (selectedBagPosition bag sel x).val) (componentBagUnion bag sel b) :=
  (Classical.choose_spec (exists_contiguous_block_order (componentBagUnion bag sel)
    (componentBagUnion_disjoint bag sel))).1

/-- Position permutation for the natural indexing of the cube coordinates. -/
def selectedBagOrder {n : ℕ} (bag : Fin n → Finset (Fin n)) (sel : Finset (Fin n)) :
    Equiv.Perm (Fin n) :=
  (selectedBagPosition bag sel).trans (finCongr (Fintype.card_fin n))

theorem selectedBagOrder_contiguous {n : ℕ} (bag : Fin n → Finset (Fin n)) (sel : Finset (Fin n)) :
    ∀ b : BagComponent bag sel,
      contiguousBlock (fun x => (selectedBagOrder bag sel x).val) (componentBagUnion bag sel b) :=
  selectedBagPosition_contiguous bag sel

/-- The selected centers determine a position map that bounds the total
crossing charge at each cut on the component-size event. -/
theorem bagOrder_crossing_cap_of_contiguous {J : Type*} [Fintype J] [DecidableEq J]
    (bag : I → Finset I) (sel : Finset I) (r K : ℕ)
    (hsize : ∀ b : BagComponent bag sel, (bagComponentCenters bag sel b).card ≤ K)
    (a : J → Cube I → ℂ) (S : J → Finset I)
    (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ S i)).card ≤ r)
    (howner : ∀ i s, a i s ≠ 0 → ∃ v : ↥sel, v.1 ∈ S i ∧ modeWithin (bag v.1) s)
    (pos : I → ℕ)
    (hcontig : ∀ b : BagComponent bag sel, contiguousBlock pos (componentBagUnion bag sel b)) :
    ∀ cut, (∑ i, crossingCharge (prefixIndices pos cut) (a i)) ≤ (K*r:ℕ) := by
  intro cut
  apply crossingCharge_le_of_blocks pos cut
    (componentBagUnion bag sel) (bagComponentCenters bag sel) (componentBagUnion_disjoint bag sel)
    hcontig r K hsize a S hread
  intro i s hs
  obtain ⟨v,hv,hm⟩ := howner i s hs
  exact ⟨bagComponentOf bag sel v, v.1, (mem_componentCenters bag sel _ v).mpr rfl,
    hv, fun x hx => memberBag_subset_component bag sel v (hm x hx)⟩

theorem selectedBagPosition_crossing_cap {J : Type*} [Fintype J] [DecidableEq J]
    (bag : I → Finset I) (sel : Finset I) (r K : ℕ)
    (hsize : ∀ b : BagComponent bag sel, (bagComponentCenters bag sel b).card ≤ K)
    (a : J → Cube I → ℂ) (S : J → Finset I)
    (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ S i)).card ≤ r)
    (howner : ∀ i s, a i s ≠ 0 → ∃ v : ↥sel, v.1 ∈ S i ∧ modeWithin (bag v.1) s) :
    ∀ cut, (∑ i, crossingCharge (prefixIndices (fun x => (selectedBagPosition bag sel x).val) cut)
      (a i)) ≤ (K*r:ℕ) :=
  bagOrder_crossing_cap_of_contiguous bag sel r K hsize a S hread howner
    (fun x => (selectedBagPosition bag sel x).val) (selectedBagPosition_contiguous bag sel)

theorem exists_bag_order_crossing_cap {J : Type*} [Fintype J] [DecidableEq J]
    (bag : I → Finset I) (sel : Finset I) (r K : ℕ)
    (hsize : ∀ b : BagComponent bag sel, (bagComponentCenters bag sel b).card ≤ K)
    (a : J → Cube I → ℂ) (S : J → Finset I)
    (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ S i)).card ≤ r)
    (howner : ∀ i s, a i s ≠ 0 → ∃ v : ↥sel, v.1 ∈ S i ∧ modeWithin (bag v.1) s) :
    ∃ order : I ≃ Fin (Fintype.card I),
      (∀ b : BagComponent bag sel, contiguousBlock (fun x => (order x).val) (componentBagUnion bag sel b)) ∧
      ∀ cut, (∑ i, crossingCharge (prefixIndices (fun x => (order x).val) cut) (a i)) ≤ (K*r:ℕ) :=
  ⟨selectedBagPosition bag sel, selectedBagPosition_contiguous bag sel,
    selectedBagPosition_crossing_cap bag sel r K hsize a S hread howner⟩

/-- A sample of independent marked centers has small connected components
with the explicit failure bound; these are the exact quotient classes
used to form the bag unions. -/
theorem bagComponent_cap_failure {P : Type*} [Fintype P] (bag : I → Finset I)
    (p : Law P) (selected : P → Bool) {q : ℝ} (hq : 0 ≤ q)
    (hmean : p.expect (indicator (fun x => selected x = true)) = q)
    (d : ℕ) (hdeg : ∀ u, Fintype.card {v // bagIntersects bag u v} ≤ d) (hsmall : 4*q*d ≤ 1/2)
    (K : ℕ) (hk : 0 < K) :
    (Law.pi (fun _ : I => p)).expect (indicator (fun z =>
      let sel := Finset.univ.filter (fun u => selected (z u) = true)
      ∃ b : BagComponent bag sel, K < (bagComponentCenters bag sel b).card)) ≤
        (Fintype.card I:ℝ)*q*dyadicMass K := by
  refine (Law.expect_mono _ ?_).trans
    (large_selectedComponent_probability (bagIntersects bag) p selected hq hmean d hdeg hsmall K hk)
  intro z
  let sel := Finset.univ.filter (fun u => selected (z u) = true)
  let fail := ∃ b : BagComponent bag sel, K < (bagComponentCenters bag sel b).card
  let bad := ∃ F : Finset I, K < F.card ∧ (∃ v, rootedConnected (bagIntersects bag) F v) ∧
    ∀ v ∈ F, selected (z v) = true
  unfold indicator
  change @ite ℝ fail (Classical.propDecidable fail) 1 0 ≤ @ite ℝ bad (Classical.propDecidable bad) 1 0
  by_cases hf : fail
  · have hb : bad := by
      obtain ⟨b,hb⟩ := hf
      refine ⟨bagComponentCenters bag sel b,hb,bagComponentCenters_connected bag sel b,?_⟩
      intro v hv
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
    rw [if_pos hf, if_pos hb]
  · rw [if_neg hf]
    split <;> norm_num

end
end LeanPapers.LowRankCuts
