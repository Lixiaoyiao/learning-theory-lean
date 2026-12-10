import LeanPapers.DirectSums.DSBinaryObstruction
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Sum

/-! Geometric reductions for the two-tag eight-coordinate obstruction. -/

namespace LeanPapers.DirectSums.DS

open scoped BigOperators

/-- An active direction has a distinct neighbor differing only there. -/
theorem mem_activeDirections_iff_neighbor {I Y : Type*} [Fintype I]
    {V : Finset (I → Y)} {w : I → Y} (hw : w ∈ V) (i : I) :
    i ∈ activeDirections V w ↔ ∃ v ∈ V, v i ≠ w i ∧ SameOff i v w := by
  classical
  simp only [activeDirections,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h
    obtain ⟨u,hu,v,hv,hne⟩ := Finset.one_lt_card.mp h
    have hOther : ∃ v ∈ directionFiber V i w, v ≠ w := by
      by_cases he : u = w
      · exact ⟨v,hv,fun hf => hne (he.trans hf.symm)⟩
      · exact ⟨u,hu,he⟩
    obtain ⟨v,hv,hne⟩ := hOther
    have hv' := Finset.mem_filter.mp hv
    exact ⟨v,hv'.1,fun he => hne (eq_of_sameOff_of_eq hv'.2 he),hv'.2⟩
  · rintro ⟨v,hv,hne,hOff⟩
    exact Finset.one_lt_card.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,hOff⟩,
      w,Finset.mem_filter.mpr ⟨hw,fun _ _ => rfl⟩,fun he => hne (congrFun he i)⟩

/-- In an eight-direction product witness, every marginal row needs at
least five active directions if the opposite ordinary DS dimension is
at most three. -/
theorem eight_witness_marginal_activity {X Z Y L : Type*}
    {F : Set (X → Y)} {G : Set (Z → L)} (hG : AtMost G 1 3)
    {x : Fin 8 ↪ X × Z} {rows : Finset (Fin 8 → Y × L)}
    (hc : Cube 1 rows) (hFit : ∀ w ∈ rows, ∃ h ∈ product F G, ∀ j, w j = h (x j))
    {w : Fin 8 → Y × L} (hw : w ∈ rows) :
    letI := Classical.decEq (Fin 8 → Y)
    5 ≤ (activeDirections (rows.image (fun v i => (v i).1)) (fun i => (w i).1)).card := by
  classical
  let proj (v : Fin 8 → Y × L) (i : Fin 8) := (v i).1
  letI := Classical.decEq (Fin 8 → Y)
  let V := rows.image proj
  change 5 ≤ (activeDirections V (proj w)).card
  let D := Finset.univ \ activeDirections V (proj w)
  let e : Fin D.card ≃ ↥D := (Fintype.equivFinOfCardEq (Fintype.card_coe D)).symm
  let s : Fin D.card ↪ Fin 8 := e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  have hfix : ∀ u ∈ rows, ∀ v ∈ rows, (∀ j, (u j).1 = (w j).1) →
      ∀ j, SameOff (s j) v u → (v (s j)).1 = (u (s j)).1 := by
    intro u hu v hv huw j hj
    by_contra hj'
    have h₀ : proj w ∈ V := Finset.mem_image_of_mem _ hw
    have hActive : s j ∈ activeDirections V (proj w) := by
      apply (mem_activeDirections_iff_neighbor h₀ (s j)).mpr
      refine ⟨proj v,Finset.mem_image_of_mem _ hv,?_ ,?_⟩
      · exact fun h => hj' (h.trans (huw _).symm)
      · exact fun i hi => (congrArg Prod.fst (hj i hi)).trans (huw i)
    exact (Finset.mem_sdiff.mp (e j).property).2 hActive
  have hD : D.card ≤ 3 := hG _ (SixCycles.second_on_fixed_directions (by decide) hc hFit hw s hfix)
  have he : D.card = 8 - (activeDirections V (proj w)).card := by
    simp [D,Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  omega

/-- Realizing all independent Boolean patterns on fixed pairs of
distinct labels gives an ordinary DS witness. -/
theorem hasDim_of_binary_grid {I Y : Type*} {F : Set (I → Y)} {n : ℕ}
    (x : Fin n ↪ I) (label : Fin n → Bool → Y) (hLabel : ∀ j, Function.Injective (label j))
    (hGrid : ∀ p : Fin n → Bool, ∃ f ∈ F, ∀ j, f (x j) = label j (p j)) :
    HasDim F 1 n := by
  classical
  let encode (p : Fin n → Bool) (i : Fin n) := label i (p i)
  let V := (Finset.univ : Finset (Fin n → Bool)).image encode
  have hv (p : Fin n → Bool) : encode p ∈ V := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine ⟨x,V,cube_one_iff.mpr ⟨⟨_,hv (fun _ => false)⟩,?_⟩,?_⟩
  · intro v h i
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
    let q := Function.update p i (!(p i))
    refine ⟨encode q,hv q,?_,?_⟩
    · intro he
      have h := hLabel i (congrFun he i)
      change Function.update p i (!(p i)) i = p i at h
      rw [Function.update_self] at h
      cases p i <;> simp_all
    · intro j hj
      simp only [encode,q,Function.update_of_ne hj]
  · intro v h
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨f,hf,h⟩ := hGrid p
    exact ⟨f,hf,fun j => (h j).symm⟩

/-- An ordered pair of tags and a six-bit row, as an eight-coordinate trace. -/
def twoTagRow {A B : Type*} (r : (A × B) × (Fin 6 → Bool)) :
    Fin 6 ⊕ Bool → Bool ⊕ (A ⊕ B)
  | .inl j => .inl (r.2 j)
  | .inr false => .inr (.inl r.1.1)
  | .inr true => .inr (.inr r.1.2)

/-- The binary words in one fixed tag slice. -/
noncomputable def twoTagSlice {A B : Type*} (V : Finset ((A × B) × (Fin 6 → Bool)))
    (p : A × B) : Finset (Fin 6 → Bool) := by
  classical
  exact (V.filter (fun r => r.1 = p)).image Prod.snd

theorem mem_twoTagSlice {A B : Type*} {V : Finset ((A × B) × (Fin 6 → Bool))}
    {p : A × B} {w : Fin 6 → Bool} : w ∈ twoTagSlice V p ↔ (p,w) ∈ V := by
  classical
  simp only [twoTagSlice,Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨⟨q,v⟩,⟨hv,rfl⟩,rfl⟩
    exact hv
  · exact fun h => ⟨(p,w),⟨h,rfl⟩,rfl⟩

/-- The finite eight-coordinate representation of a two-tag trace. -/
noncomputable def twoTagWordTrace {A B : Type*} (V : Finset ((A × B) × (Fin 6 → Bool))) :
    Finset (Fin 6 ⊕ Bool → Bool ⊕ (A ⊕ B)) := by
  classical
  exact V.image twoTagRow

/-- Membership in the coordinate representation is exactly membership
of a tagged source row. -/
theorem mem_twoTagWordTrace {A B : Type*}
    {V : Finset ((A × B) × (Fin 6 → Bool))} {f : Fin 6 ⊕ Bool → Bool ⊕ (A ⊕ B)} :
    f ∈ twoTagWordTrace V ↔ ∃ r ∈ V, twoTagRow r = f := by
  classical
  exact Finset.mem_image

/-- The tags that can change while preserving the other tag and every bit. -/
noncomputable def activeTags {A B : Type*}
    (V : Finset ((A × B) × (Fin 6 → Bool))) (p : A × B) (w : Fin 6 → Bool) :
    Finset Bool := by
  classical
  exact Finset.univ.filter (fun j => if j then
    ∃ b, b ≠ p.2 ∧ ((p.1,b),w) ∈ V
    else ∃ a, a ≠ p.1 ∧ ((a,p.2),w) ∈ V)

private theorem bits_of_sameOff_tag {A B : Type*}
    {p q : A × B} {w v : Fin 6 → Bool} {j : Bool}
    (h : SameOff (.inr j) (twoTagRow (p,w)) (twoTagRow (q,v))) : w = v := by
  funext i
  exact Sum.inl.inj (h (.inl i) Sum.inl_ne_inr)

/-- Activity of a two-tag row splits into binary moves within its slice
and the available changes in its two tag directions. -/
theorem twoTagRow_activity_eq {A B : Type*}
    (V : Finset ((A × B) × (Fin 6 → Bool))) {p : A × B} {w : Fin 6 → Bool}
    (hP : (p,w) ∈ V) :
    activeDirections (twoTagWordTrace V) (twoTagRow (p,w)) =
      (activeDirections (twoTagSlice V p) w).disjSum (activeTags V p w) := by
  classical
  have hR : twoTagRow (p,w) ∈ twoTagWordTrace V := Finset.mem_image_of_mem _ hP
  ext j
  rw [mem_activeDirections_iff_neighbor hR]
  cases j with
  | inl j =>
    rw [Finset.inl_mem_disjSum,mem_activeDirections_iff_neighbor (mem_twoTagSlice.mpr hP)]
    constructor
    · rintro ⟨v,hv,hd,hoff⟩
      obtain ⟨⟨q,u⟩,hq,rfl⟩ := Finset.mem_image.mp hv
      have h1 : q.1 = p.1 := Sum.inl.inj (Sum.inr.inj (hoff (.inr false) Sum.inr_ne_inl))
      have h2 : q.2 = p.2 := Sum.inr.inj (Sum.inr.inj (hoff (.inr true) Sum.inr_ne_inl))
      have hqp : q = p := Prod.ext h1 h2
      subst q
      exact ⟨u,mem_twoTagSlice.mpr hq,fun h => hd (congrArg Sum.inl h),fun i hi =>
        Sum.inl.inj (hoff (.inl i) (fun h => hi (Sum.inl.inj h)))⟩
    · rintro ⟨u,hu,hd,hoff⟩
      refine ⟨twoTagRow (p,u),Finset.mem_image_of_mem _ (mem_twoTagSlice.mp hu),
        fun h => hd (Sum.inl.inj h),fun i hi => ?_⟩
      cases i with
      | inl i => exact congrArg Sum.inl (hoff i (fun h => hi (congrArg Sum.inl h)))
      | inr t => cases t <;> rfl
  | inr j =>
    rw [Finset.inr_mem_disjSum]
    simp only [activeTags,Finset.mem_filter,Finset.mem_univ,true_and]
    cases j with
    | false =>
      simp only [Bool.false_eq_true,if_false]
      constructor
      · rintro ⟨v,hv,hd,hoff⟩
        obtain ⟨⟨q,u⟩,hq,rfl⟩ := Finset.mem_image.mp hv
        obtain rfl : u = w := bits_of_sameOff_tag hoff
        have h2 : q.2 = p.2 :=
          Sum.inr.inj (Sum.inr.inj (hoff (.inr true) (by decide)))
        refine ⟨q.1,fun h => hd (congrArg (fun a => Sum.inr (Sum.inl a)) h),?_⟩
        have hq' : q = (q.1,p.2) := Prod.ext rfl h2
        rwa [← hq']
      · rintro ⟨a,ha,hh⟩
        refine ⟨twoTagRow ((a,p.2),w),Finset.mem_image_of_mem _ hh,
          fun h => ha (Sum.inl.inj (Sum.inr.inj h)),fun i hi => ?_⟩
        cases i with
        | inl i => rfl
        | inr t => cases t <;> first | exact False.elim (hi rfl) | rfl
    | true =>
      simp only [if_true]
      constructor
      · rintro ⟨v,hv,hd,hoff⟩
        obtain ⟨⟨q,u⟩,hq,rfl⟩ := Finset.mem_image.mp hv
        obtain rfl : u = w := bits_of_sameOff_tag hoff
        have h1 : q.1 = p.1 :=
          Sum.inl.inj (Sum.inr.inj (hoff (.inr false) (by decide)))
        refine ⟨q.2,fun h => hd (congrArg (fun b => Sum.inr (Sum.inr b)) h),?_⟩
        have hq' : q = (p.1,q.2) := Prod.ext h1 rfl
        rwa [← hq']
      · rintro ⟨b,hb,hh⟩
        refine ⟨twoTagRow ((p.1,b),w),Finset.mem_image_of_mem _ hh,
          fun h => hb (Sum.inr.inj (Sum.inr.inj h)),fun i hi => ?_⟩
        cases i with
        | inl i => rfl
        | inr t => cases t <;> first | exact False.elim (hi rfl) | rfl

/-- Each occupied slice has at least three binary moves at every row
when overall activity is at least five. -/
theorem twoTagSlice_three_binary_moves {A B : Type*}
    (V : Finset ((A × B) × (Fin 6 → Bool))) {p : A × B} {w : Fin 6 → Bool}
    (hw : w ∈ twoTagSlice V p)
    (hAct : 5 ≤ (activeDirections (twoTagWordTrace V) (twoTagRow (p,w))).card) :
    3 ≤ (activeDirections (twoTagSlice V p) w).card := by
  have hN : (activeTags V p w).card ≤ 2 := by
    simpa using (activeTags V p w).card_le_univ
  rw [twoTagRow_activity_eq V (mem_twoTagSlice.mp hw),Finset.card_disjSum] at hAct
  omega

/-- A row with exactly three binary moves must occur in another slice
with the same first tag and in another slice with the same second tag. -/
theorem twoTagSlice_boundary_coverage {A B : Type*}
    (V : Finset ((A × B) × (Fin 6 → Bool))) {p : A × B} {w : Fin 6 → Bool}
    (hw : w ∈ twoTagSlice V p)
    (hBinary : (activeDirections (twoTagSlice V p) w).card = 3)
    (hAct : 5 ≤ (activeDirections (twoTagWordTrace V) (twoTagRow (p,w))).card) :
    (∃ a, a ≠ p.1 ∧ w ∈ twoTagSlice V (a,p.2)) ∧
    (∃ b, b ≠ p.2 ∧ w ∈ twoTagSlice V (p.1,b)) := by
  rw [twoTagRow_activity_eq V (mem_twoTagSlice.mp hw),Finset.card_disjSum,hBinary] at hAct
  have hN : 2 ≤ (activeTags V p w).card := by omega
  have hFull : activeTags V p w = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using hN)
  have h₀ : false ∈ activeTags V p w := by simp [hFull]
  have h₁ : true ∈ activeTags V p w := by simp [hFull]
  have hFalse : ∃ a, a ≠ p.1 ∧ ((a,p.2),w) ∈ V := by simpa [activeTags] using h₀
  have hTrue : ∃ b, b ≠ p.2 ∧ ((p.1,b),w) ∈ V := by simpa [activeTags] using h₁
  exact ⟨hFalse.imp (fun _ h => ⟨h.1,mem_twoTagSlice.mpr h.2⟩),
    hTrue.imp (fun _ h => ⟨h.1,mem_twoTagSlice.mpr h.2⟩)⟩

/-- A triple belongs to the shattering budget of a binary slice if all
eight bit patterns on it occur. -/
noncomputable def shatteredBinaryTriples (W : Finset (Fin 6 → Bool)) : Finset (Finset (Fin 6)) := by
  classical
  exact ((Finset.univ : Finset (Fin 6)).powersetCard 3).filter
    (fun S => ∀ p : ↥S → Bool, ∃ w ∈ W, ∀ i : ↥S, w i.val = p i)

private theorem shattersTriple {W : Finset (Fin 6 → Bool)} {S : Finset (Fin 6)}
    (h : S ∈ shatteredBinaryTriples W) :
    S.card = 3 ∧ ∀ p : ↥S → Bool, ∃ w ∈ W, ∀ i : ↥S, w i.val = p i := by
  classical
  obtain ⟨hS,h⟩ := Finset.mem_filter.mp h
  exact ⟨(Finset.mem_powersetCard.mp hS).2,h⟩

/-- Distinct tag slices of an ordinary DS-dimension-at-most-three trace
cannot shatter the same triple of binary coordinates. -/
theorem disjoint_shatteredBinaryTriples_twoTagSlice {A B : Type*}
    (V : Finset ((A × B) × (Fin 6 → Bool)))
    (hDS : AtMost (twoTagRow '' (↑V : Set ((A × B) × (Fin 6 → Bool)))) 1 3)
    {p q : A × B} (hpq : p ≠ q) :
    Disjoint (shatteredBinaryTriples (twoTagSlice V p))
      (shatteredBinaryTriples (twoTagSlice V q)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro S hp hq
  obtain ⟨hS,hp⟩ := shattersTriple hp
  have hq := (shattersTriple hq).2
  let e : Fin 3 ≃ ↥S := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hS)).symm
  let tagValue (p : A × B) : Bool → A ⊕ B
    | false => .inl p.1
    | true => .inr p.2
  have hTag : ∃ j : Bool, tagValue p j ≠ tagValue q j := by
    by_contra! h
    exact hpq (Prod.ext (Sum.inl.inj (h false)) (Sum.inr.inj (h true)))
  obtain ⟨j,hj⟩ := hTag
  let xL : Fin 3 ⊕ Fin 1 ↪ Fin 6 ⊕ Bool := ⟨Sum.elim
    (fun i => Sum.inl (e i).val) (fun _ => Sum.inr j),by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (e.injective (Subtype.ext (Sum.inl.inj h)))
      | inr b => exact False.elim (Sum.inl_ne_inr h)
    | inr a =>
      cases b with
      | inl b => exact False.elim (Sum.inr_ne_inl h)
      | inr b => exact congrArg Sum.inr (Subsingleton.elim a b)⟩
  let index : Fin 3 ⊕ Fin 1 ≃ Fin 4 := finSumFinEquiv
  let x := index.symm.toEmbedding.trans xL
  let label (i : Fin 4) (b : Bool) : Bool ⊕ (A ⊕ B) :=
    Sum.elim (fun _ => Sum.inl b) (fun _ => Sum.inr (tagValue (if b then q else p) j))
      (index.symm i)
  have hLabel (i : Fin 4) : Function.Injective (label i) := by
    intro a b h
    unfold label at h
    cases he : index.symm i with
    | inl k =>
      rw [he,Sum.elim_inl,Sum.elim_inl] at h
      exact Sum.inl.inj h
    | inr k =>
      rw [he,Sum.elim_inr,Sum.elim_inr] at h
      have he' := Sum.inr.inj h
      cases ha : a <;> cases hb : b <;> simp [ha,hb,hj,Ne.symm hj] at he' ⊢
  have hFour : HasDim (twoTagRow '' (↑V : Set ((A × B) × (Fin 6 → Bool)))) 1 4 := by
    apply hasDim_of_binary_grid x label hLabel
    intro b
    let u (i : ↥S) := b (index (.inl (e.symm i)))
    let side := b (index (.inr 0))
    have hr : ∃ w ∈ twoTagSlice V (if side then q else p),
        ∀ i : ↥S, w i.val = u i := by
      cases he : side
      · simpa [he] using hp u
      · simpa [he] using hq u
    obtain ⟨w,hw,hFit⟩ := hr
    refine ⟨twoTagRow (if side then q else p,w),
      ⟨_,mem_twoTagSlice.mp hw,rfl⟩,fun i => ?_⟩
    obtain ⟨a,rfl⟩ := index.surjective i
    cases a with
    | inl i =>
      have hx : x (index (.inl i)) = .inl (e i).val := by simp [x,xL]
      rw [hx]
      simp only [label,Equiv.symm_apply_apply,Sum.elim_inl,twoTagRow,Sum.inl.injEq]
      simpa [u] using hFit (e i)
    | inr i =>
      have hx : x (index (.inr i)) = .inr j := by simp [x,xL]
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rw [hx]
      simp only [label,Equiv.symm_apply_apply,Sum.elim_inr]
      cases j <;> rfl
  have h := hDS 4 hFour
  omega

/-- The total number of triples shattered by the different occupied
slices is at most the twenty triples of six binary coordinates. -/
theorem twoTagSlice_total_triples_le {A B : Type*}
    (V : Finset ((A × B) × (Fin 6 → Bool)))
    (hDS : AtMost (twoTagRow '' (↑V : Set ((A × B) × (Fin 6 → Bool)))) 1 3) :
    letI := Classical.decEq (A × B)
    (∑ p ∈ V.image Prod.fst, (shatteredBinaryTriples (twoTagSlice V p)).card) ≤ 20 := by
  classical
  letI := Classical.decEq (A × B)
  let S := V.image Prod.fst
  let R (p : A × B) := shatteredBinaryTriples (twoTagSlice V p)
  change (∑ p ∈ S, (R p).card) ≤ 20
  have hDisj : (↑S : Set (A × B)).PairwiseDisjoint R := fun _ _ _ _ hne =>
    disjoint_shatteredBinaryTriples_twoTagSlice V hDS hne
  rw [← Finset.card_biUnion hDisj]
  have hSub : S.biUnion R ⊆ (Finset.univ : Finset (Fin 6)).powersetCard 3 := by
    intro t ht
    obtain ⟨p,_,ht⟩ := Finset.mem_biUnion.mp ht
    exact (Finset.mem_filter.mp ht).1
  simpa [Finset.card_powersetCard] using Finset.card_le_card hSub

end LeanPapers.DirectSums.DS
