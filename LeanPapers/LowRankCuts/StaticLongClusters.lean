import LeanPapers.LowRankCuts.FiniteReachability
import LeanPapers.LowRankCuts.ClusterAdmissible

/-! The static long-cluster partition, constructed before the head bits are fixed. -/

namespace LeanPapers.LowRankCuts
open scoped BigOperators Classical
noncomputable section

variable {I J : Type*} [DecidableEq I] [DecidableEq J]

def closeLongSupports (S T : Finset I) (a : ℝ) : Prop :=
  ((S \ T).card : ℝ) + (T \ S).card ≤ a * min (S.card : ℝ) T.card

theorem closeLongSupports_symm (S T : Finset I) (a : ℝ) :
    closeLongSupports S T a ↔ closeLongSupports T S a := by
  simp only [closeLongSupports, add_comm (a := ((S \ T).card : ℝ)), min_comm (a := (S.card : ℝ))]

private theorem edge_width_le (S T : Finset I) {a : ℝ} (ha : 0 ≤ a)
    (h : closeLongSupports S T a) : (T.card : ℝ) ≤ (1+a)*S.card := by
  have hmin := mul_le_mul_of_nonneg_left (min_le_left (S.card : ℝ) T.card) ha
  have hc : (T.card : ℝ) ≤ ((T \ S).card : ℝ) + S.card := by
    exact_mod_cast Finset.card_le_card_sdiff_add_card (s := T) (t := S)
  unfold closeLongSupports at h
  nlinarith [Nat.cast_nonneg (α := ℝ) ((S \ T).card)]

def staticLongEdge (S : J → Finset I) (long : Finset J) (a : ℝ) (u v : ↥long) : Bool :=
  decide (closeLongSupports (S u.val) (S v.val) a)

omit [DecidableEq J] in
@[simp] theorem staticLongEdge_true (S : J → Finset I) (long : Finset J) (a : ℝ) (u v : ↥long) :
    staticLongEdge S long a u v = true ↔ closeLongSupports (S u.val) (S v.val) a := by
  simp [staticLongEdge]

def staticLongComponent (S : J → Finset I) (long : Finset J) (a : ℝ) (u : ↥long) : Finset J :=
  (finiteReachable (staticLongEdge S long a) u).map ⟨Subtype.val, Subtype.val_injective⟩

def staticLongPartition (S : J → Finset I) (long : Finset J) (a : ℝ) : Finset (Finset J) :=
  Finset.univ.image (staticLongComponent S long a)

omit [DecidableEq J] in
private theorem reach_close_symm (S : J → Finset I) (long : Finset J) (a : ℝ) :
    Symmetric (Relation.ReflTransGen (fun u v : ↥long => closeLongSupports (S u.val) (S v.val) a)) :=
  Relation.ReflTransGen.symmetric (fun {u v} h => (closeLongSupports_symm (S u.val) (S v.val) a).mp h)

theorem staticLongComponent_mem (S : J → Finset I) (long : Finset J) (a : ℝ) (u : ↥long) (v : J) :
    v ∈ staticLongComponent S long a u ↔ ∃ hv : v ∈ long,
      Relation.ReflTransGen (fun x y : ↥long => closeLongSupports (S x.val) (S y.val) a) u ⟨v,hv⟩ := by
  unfold staticLongComponent
  constructor
  · intro h
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp h
    exact ⟨w.property, ((mem_finiteReachable _ _ _).mp hw).mono
      (fun x y h => (staticLongEdge_true S long a x y).mp h)⟩
  · rintro ⟨hv,hr⟩
    exact Finset.mem_map.mpr ⟨⟨v,hv⟩, (mem_finiteReachable _ _ _).mpr
      (hr.mono (fun x y h => (staticLongEdge_true S long a x y).mpr h)), rfl⟩

theorem staticLongPartition_subset (S : J → Finset I) (long : Finset J) (a : ℝ)
    {U : Finset J} (hU : U ∈ staticLongPartition S long a) : U ⊆ long := by
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hU
  intro v hv
  exact ((staticLongComponent_mem S long a u v).mp hv).elim (fun h _ => h)

theorem staticLongPartition_cover (S : J → Finset I) (long : Finset J) (a : ℝ) :
    (staticLongPartition S long a).biUnion id = long := by
  ext v
  constructor
  · intro hv
    obtain ⟨U,hU,hvU⟩ := Finset.mem_biUnion.mp hv
    exact staticLongPartition_subset S long a hU hvU
  · intro hv
    let u : ↥long := ⟨v,hv⟩
    exact Finset.mem_biUnion.mpr ⟨staticLongComponent S long a u,
      Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩,
      (staticLongComponent_mem S long a u v).mpr ⟨hv,.refl⟩⟩

private theorem staticLongComponent_equiv (S : J → Finset I) (long : Finset J) (a : ℝ)
    (u v : ↥long) (h : Relation.ReflTransGen (fun x y : ↥long => closeLongSupports (S x.val) (S y.val) a) u v) :
    staticLongComponent S long a u = staticLongComponent S long a v := by
  ext z
  simp only [staticLongComponent_mem]
  exact ⟨fun ⟨hz,hw⟩ => ⟨hz,(reach_close_symm S long a h).trans hw⟩,
    fun ⟨hz,hw⟩ => ⟨hz,h.trans hw⟩⟩

theorem staticLongPartition_disjoint (S : J → Finset I) (long : Finset J) (a : ℝ)
    {U V : Finset J} (hU : U ∈ staticLongPartition S long a) (hV : V ∈ staticLongPartition S long a)
    (hne : U ≠ V) : Disjoint U V := by
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hU
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hV
  apply Finset.disjoint_left.mpr
  intro z hz hw
  obtain ⟨_,hu⟩ := (staticLongComponent_mem S long a u z).mp hz
  obtain ⟨_,hv⟩ := (staticLongComponent_mem S long a v z).mp hw
  exact hne (staticLongComponent_equiv S long a u v (hu.trans (reach_close_symm S long a hv)))

theorem staticLongPartition_separated (S : J → Finset I) (long : Finset J) (a : ℝ)
    {U V : Finset J} (hU : U ∈ staticLongPartition S long a) (hV : V ∈ staticLongPartition S long a)
    (hne : U ≠ V) {i j : J} (hi : i ∈ U) (hj : j ∈ V) : ¬closeLongSupports (S i) (S j) a := by
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hU
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hV
  obtain ⟨hi',hu⟩ := (staticLongComponent_mem S long a u i).mp hi
  obtain ⟨hj',hv⟩ := (staticLongComponent_mem S long a v j).mp hj
  intro h
  have he : Relation.ReflTransGen (fun x y : ↥long => closeLongSupports (S x.val) (S y.val) a)
      (⟨i,hi'⟩ : ↥long) (⟨j,hj'⟩ : ↥long) := .single h
  exact hne (staticLongComponent_equiv S long a u v (hu.trans (he.trans (reach_close_symm S long a hv))))

private theorem staticLongComponent_path (S : J → Finset I) (long : Finset J) (a : ℝ)
    (u i j : ↥long)
    (hi : Relation.ReflTransGen (fun x y : ↥long => closeLongSupports (S x.val) (S y.val) a) u i)
    (hj : Relation.ReflTransGen (fun x y : ↥long => closeLongSupports (S x.val) (S y.val) a) u j) :
    Relation.ReflTransGen (fun x y : J => x ∈ staticLongComponent S long a u ∧
      y ∈ staticLongComponent S long a u ∧ closeLongSupports (S x) (S y) a) i.val j.val := by
  let R := fun x y : ↥long => closeLongSupports (S x.val) (S y.val) a
  have hij : Relation.ReflTransGen R i j := (reach_close_symm S long a hi).trans hj
  have hc (v : ↥long) (h : Relation.ReflTransGen R i v) : v.val ∈ staticLongComponent S long a u :=
    (staticLongComponent_mem S long a u v.val).mpr ⟨v.property,hi.trans h⟩
  clear hj
  induction hij with
  | refl => exact .refl
  | @tail x y hx hy ih => exact ih.tail ⟨hc x hx,hc y (hx.tail hy),hy⟩

/-- The components of the actual static graph satisfy the read-r size bound. -/
theorem staticLongPartition_card_le [Fintype J] (S : J → Finset I) (long : Finset J) (r : ℕ)
    {a : ℝ} (ha : 0 ≤ a) (hsmall : (r:ℝ)*a*(1+a)^r < 1) (hwidth : ∀ i ∈ long, (S i).Nonempty)
    (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ S i)).card ≤ r)
    {U : Finset J} (hU : U ∈ staticLongPartition S long a) : U.card ≤ r := by
  have hsub := staticLongPartition_subset S long a hU
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hU
  apply staticCluster_card_le _ S r ha hsmall (fun i hi => hwidth i (hsub hi)) _ hread
  intro i hi j hj
  obtain ⟨hi',hi'R⟩ := (staticLongComponent_mem S long a u i).mp hi
  obtain ⟨hj',hj'R⟩ := (staticLongComponent_mem S long a u j).mp hj
  exact staticLongComponent_path S long a u ⟨i,hi'⟩ ⟨j,hj'⟩ hi'R hj'R

theorem staticLongPartition_connected (S : J → Finset I) (long : Finset J) (a : ℝ)
    {U : Finset J} (hU : U ∈ staticLongPartition S long a) {i j : J}
    (hi : i ∈ U) (hj : j ∈ U) :
    Relation.ReflTransGen (fun x y : J => x ∈ U ∧ y ∈ U ∧ closeLongSupports (S x) (S y) a) i j := by
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hU
  obtain ⟨hi',hri⟩ := (staticLongComponent_mem S long a u i).mp hi
  obtain ⟨hj',hrj⟩ := (staticLongComponent_mem S long a u j).mp hj
  exact staticLongComponent_path S long a u ⟨i,hi'⟩ ⟨j,hj'⟩ hri hrj

private theorem width_reachablePrefix (S : J → Finset I) (U : Finset J) {a : ℝ} (ha : 0 ≤ a)
    (u : ↥U) (k : ℕ) (v : ↥U) (hv : v ∈ reachablePrefix (staticLongEdge S U a) u k) :
    ((S v.val).card : ℝ) ≤ (1+a)^k*(S u.val).card := by
  induction k generalizing v with
  | zero =>
    have he : v = u := Finset.mem_singleton.mp hv
    subst v
    simp
  | succ k ih =>
    rcases (mem_expandReachable (staticLongEdge S U a) _ v).mp hv with hv | ⟨p,hp,hpv⟩
    · exact (ih _ hv).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith) (Nat.le_succ _)) (Nat.cast_nonneg _))
    · calc
        _ ≤ (1+a)*(S p.val).card := edge_width_le _ _ ha ((staticLongEdge_true S U a p v).mp hpv)
        _ ≤ (1+a)*((1+a)^k*(S u.val).card) := mul_le_mul_of_nonneg_left (ih _ hp) (by linarith)
        _ = _ := by rw [pow_succ', mul_assoc]

/-- Ratios of widths within a static component hold for any reference term,
including the minimum-width term that survives a later head restriction. -/
theorem staticLongPartition_width_ratio (S : J → Finset I) (long : Finset J) {a : ℝ} (ha : 0 ≤ a)
    {U : Finset J} (hU : U ∈ staticLongPartition S long a) {i j : J}
    (hi : i ∈ U) (hj : j ∈ U) : ((S j).card : ℝ) ≤ (1+a)^U.card*(S i).card := by
  let R := fun x y : ↥U => staticLongEdge S U a x y = true
  have hr := staticLongPartition_connected S long a hU hi hj
  have lift {v : J} (h : Relation.ReflTransGen
      (fun x y => x ∈ U ∧ y ∈ U ∧ closeLongSupports (S x) (S y) a) i v) :
      ∀ hv : v ∈ U, Relation.ReflTransGen R ⟨i,hi⟩ ⟨v,hv⟩ := by
    induction h with
    | refl => intro _; exact .refl
    | @tail x y _ hxy ih =>
      intro hy
      exact (ih hxy.1).tail ((staticLongEdge_true S U a ⟨x,hxy.1⟩ ⟨y,hy⟩).mpr hxy.2.2)
  have hw := width_reachablePrefix S U ha ⟨i,hi⟩ (Fintype.card ↥U) ⟨j,hj⟩
    ((mem_finiteReachable _ _ _).mpr (lift hr hj))
  simpa only [Fintype.card_coe] using hw

/-- Distinct static groups supply the uniform strict separation needed for the
union-width gain of any two nonempty native envelopes. -/
theorem staticLongPartition_union_gain (S : J → Finset I) (long : Finset J) {a : ℝ} (ha : 0 ≤ a)
    {U V U' V' : Finset J} (hU : U ∈ staticLongPartition S long a) (hV : V ∈ staticLongPartition S long a)
    (hne : U ≠ V) (hsubU : U' ⊆ U) (hsubV : V' ⊆ V) (hU' : U'.Nonempty) (hV' : V'.Nonempty)
    {w : ℝ} (hwU : ∀ i ∈ U', w ≤ (S i).card) (hwV : ∀ i ∈ V', w ≤ (S i).card) :
    (1+a/2) * w ≤ ((U'.biUnion S ∪ V'.biUnion S).card : ℝ) := by
  obtain ⟨i,hi⟩ := hU'
  obtain ⟨j,hj⟩ := hV'
  have hsep := lt_of_not_ge (staticLongPartition_separated S long a hU hV hne (hsubU hi) (hsubV hj))
  have hw : w ≤ min ((S i).card : ℝ) (S j).card := le_min (hwU i hi) (hwV j hj)
  have hg := separated_pair_union_gain (S i) (S j) (hwU i hi) (hwV j hj)
    ((mul_le_mul_of_nonneg_left hw ha).trans hsep.le)
  apply hg.trans
  exact_mod_cast Finset.card_le_card (Finset.union_subset_union
    (fun x hx => Finset.mem_biUnion.mpr ⟨i,hi,hx⟩)
    (fun x hx => Finset.mem_biUnion.mpr ⟨j,hj,hx⟩))

end
end LeanPapers.LowRankCuts
