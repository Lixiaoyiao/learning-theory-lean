import DT.Supports

/-! A direct upper count for comparison and register bits, and the
independent flags that bound the density of each forbidden term. -/
namespace DT.Layout
open Finset
open scoped Classical
variable {p : Sizes} {d : Scheme p} (u : Layout d)

noncomputable def contest (i : p.Pos) (a b : p.Player) : u.Bit :=
  if h : rank a < rank b ∧ u.bucket a.1 = u.bucket b.1 then u.game ⟨(a,b),h⟩ i
  else if h : rank b < rank a ∧ u.bucket b.1 = u.bucket a.1 then u.game ⟨(b,a),h⟩ i
  else u.register a i u.flag

noncomputable def touches (a : p.Player) (i : p.Pos) :=
  univ.image (u.register a i) ∪ (u.group (u.bucket a.1)).image (u.contest i a)

theorem touch_bound (a : p.Player) (i : p.Pos) :
    (u.touches a i).card ≤ u.B + u.w := by
  rw [add_comm]
  exact (card_union_le ..).trans (Nat.add_le_add
    (card_image_le.trans (by rw [card_univ,Fintype.card_fin]))
    (card_image_le.trans (u.capacity _)))

theorem contest_left (q : u.Pair) (i : p.Pos) : u.game q i ∈ u.touches q.val.1 i := by
  refine mem_union_right _ (mem_image.mpr ⟨q.val.2,mem_filter.mpr ⟨mem_univ _,q.property.2.symm⟩,?_⟩)
  rw [contest,dif_pos q.property]

theorem contest_right (q : u.Pair) (i : p.Pos) : u.game q i ∈ u.touches q.val.2 i := by
  refine mem_union_right _ (mem_image.mpr ⟨q.val.1,mem_filter.mpr ⟨mem_univ _,q.property.2⟩,?_⟩)
  rw [contest,dif_neg (fun h => q.property.1.asymm h.1),dif_pos q.property]

def width := u.T*p.positions*p.alphabet*(u.B+u.w)

theorem spend (s : Finset p.Copy) (bits : Finset u.Bit)
    (h : ∀ z ∈ bits, ∃ a i, a.1 ∈ s ∧ z ∈ u.touches a i) :
    bits.card ≤ s.card * p.positions * p.alphabet * (u.B+u.w) := by
  let slots := (s ×ˢ (univ : Finset p.Pos)) ×ˢ (univ : Finset p.Sym)
  let sets := fun q : (p.Copy × p.Pos) × p.Sym => u.touches (q.1.1,q.2) q.1.2
  have sub : bits ⊆ slots.biUnion sets := by
    intro z hz
    obtain ⟨⟨c,a⟩,i,hc,ht⟩ := h z hz
    exact mem_biUnion.mpr ⟨((c,i),a),
      mem_product.mpr ⟨mem_product.mpr ⟨hc,mem_univ _⟩,mem_univ _⟩,ht⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  have aux := sum_le_card_nsmul slots (fun q => (sets q).card) (u.B+u.w)
    (fun _ _ => u.touch_bound _ _)
  simpa only [nsmul_eq_mul,Nat.cast_id,slots,card_product,card_univ,Sizes.Pos,
    Sizes.Sym,Fintype.card_fin] using aux

theorem dimension : Fintype.card u.Bit ≤ 3*p.P*p.alphabet*(u.B+u.w) := by
  rw [← card_univ]
  have h := u.spend univ univ (by
    rintro (⟨a,i,j⟩|⟨q,i⟩) _
    · exact ⟨a,i,mem_univ _,mem_union_left _ (mem_image_of_mem _ (mem_univ j))⟩
    · exact ⟨_,i,mem_univ _,u.contest_left q i⟩)
  apply h.trans
  simp only [card_univ,Sizes.Copy,Fintype.card_prod,Sizes.Obj,Fintype.card_fin]
  exact le_of_eq (by unfold Sizes.P; ring)

variable (r : u.Records)

theorem width_le (e : d.Pattern) : (u.term r e).dom.card ≤ u.width := by
  unfold width
  rw [← u.member_size e]
  apply u.spend
  intro z hz
  have h : u.constrained e z := (mem_filter.mp hz).2
  rcases z with (⟨a,i,j⟩|⟨q,i⟩)
  · exact ⟨a,i,h.1,mem_union_left _ (mem_image_of_mem _ (mem_univ j))⟩
  · rcases (show u.active e i q.val.1 ∨ u.active e i q.val.2 from h) with h|h
    · exact ⟨_,i,h.1,u.contest_left q i⟩
    · exact ⟨_,i,h.1,u.contest_right q i⟩

/-- Integer lower bound on the number of ordinary positions per object. -/
def minOrd (p : Sizes) := (7*p.positions+7)/8

def flags := u.T * minOrd p * (p.alphabet-d.L)

theorem flag_bound (e : d.Pattern) : u.flags ≤ (u.term r e).dom.card := by
  let choices := fun c : p.Copy =>
    (ordinary e c.1).sigma (fun i => (e.val.2 c.1 i)ᶜ)
  let all := (u.members e).sigma choices
  have lower (c) (hc : c ∈ u.members e) :
      minOrd p * (p.alphabet-d.L) ≤ (choices c).card := by
    have h := (u.mem_members.mp hc).1
    have hn := ordinary_size e h
    unfold choices
    rw [card_sigma]
    apply le_trans (Nat.mul_le_mul_right _ (show minOrd p ≤ (ordinary e c.1).card by
      unfold minOrd; omega))
    rw [← sum_const_nat (s := ordinary e c.1) (f := fun _ => p.alphabet-d.L) (fun _ _ => rfl)]
    apply sum_le_sum
    intro i hi
    rw [card_compl,Fintype.card_fin]
    exact Nat.sub_le_sub_left (ordinary_short _ h hi) _
  have hle : u.flags ≤ all.card := by
    unfold flags all
    rw [card_sigma,← u.member_size e,mul_assoc,
      ← sum_const_nat (s := u.members e) (f := fun _ => minOrd p * (p.alphabet-d.L))
        (fun _ _ => rfl)]
    exact sum_le_sum lower
  apply hle.trans
  refine card_le_card_of_injOn
    (fun q => u.register (q.1,q.2.2) q.2.1 u.flag) ?_ ?_
  · rintro ⟨c,i,a⟩ h
    obtain ⟨hc,hi⟩ := mem_sigma.mp h
    have ha := mem_compl.mp (mem_sigma.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, show u.active e i (c,a) from ⟨hc,ha⟩⟩
  · rintro ⟨c,i,a⟩ _ ⟨z,j,b⟩ _ he
    simp [register] at he
    rcases he with ⟨⟨rfl,rfl⟩,rfl⟩
    rfl

theorem term_mass (e : d.Pattern) :
    (box (u.term r e).dom (u.term r e).val).card * 2^u.flags ≤ Fintype.card (Cube u.Bit) :=
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (u.flag_bound r e))).trans_eq (card_box _ _)

/-- The finite union bound used in Lemma 13. -/
theorem sparse_target (h : 8 * Fintype.card d.Pattern ≤ 2^u.flags) :
    8 * ones (u.encoding r).target ≤ Fintype.card (Cube u.Bit) := by
  let t := fun e => box (u.term r e).dom (u.term r e).val
  have sub : (univ.filter fun x => (u.encoding r).target x = true) ⊆ univ.biUnion t := by
    intro x hx
    obtain ⟨e,he⟩ := (u.encoding r).target_iff.mp (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨e,mem_univ _,mem_box.mpr he⟩
  have hs : ones (u.encoding r).target * 2^u.flags ≤
      Fintype.card d.Pattern * Fintype.card (Cube u.Bit) := by
    apply (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)).trans
    rw [sum_mul, ← card_univ (α := d.Pattern), ← sum_const_nat (s := (univ : Finset d.Pattern))
      (f := fun _ => Fintype.card (Cube u.Bit)) (fun _ _ => rfl)]
    exact sum_le_sum fun e _ => u.term_mass r e
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^u.flags by positivity)
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left 8 hs).trans
  rw [← mul_assoc,mul_comm _ (2^u.flags)]
  exact Nat.mul_le_mul_right _ h

end DT.Layout
