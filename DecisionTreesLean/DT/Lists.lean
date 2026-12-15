import DT.Model

/-! From a small marker cover to bounded lists on a large set of objects. -/
namespace DT
open Finset
open scoped Classical

lemma fiber_card_sum {A B : Type} [DecidableEq B] [Fintype B] (s : Finset A) (f : A → B) :
    (∑ i, #{x ∈ s | f x = i}) = s.card := by
  simpa using sum_fiberwise s f (fun _ => (1:ℕ))

namespace Scheme
variable {p : Sizes} (d : Scheme p)

/-- Finite list recovery property of the outer map E. -/
def ListBound (H : ℕ) : Prop :=
  ∀ r : p.Pos → Finset p.Sym, (∀ i, (r i).card ≤ d.L) →
    #{w : p.Word | p.positions ≤ 2 * #{i | d.encode w i ∈ r i}} < H

def selected (s : Finset p.Marker) (x : p.Obj) (i : p.Pos) :=
  univ.filter fun a => (x,i,a) ∈ s

def load (s : Finset p.Marker) (x : p.Obj) := ∑ i, (selected s x i).card

theorem loads (s : Finset p.Marker) : (∑ x, load s x) = s.card := by
  have aux (x : p.Obj) (i : p.Pos) : (selected s x i).card =
      #{m ∈ s | (m.1, m.2.1) = (x,i)} := by
    apply card_bij (fun a _ => (x,i,a))
    · intro a ha
      exact mem_filter.mpr ⟨(mem_filter.mp ha).2,rfl⟩
    · intro a _ b _ h
      exact (Prod.mk.inj (Prod.mk.inj h).2).2
    · rintro ⟨y,j,a⟩ hm
      obtain ⟨h, h'⟩ := mem_filter.mp hm
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h'
      exact ⟨a,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  unfold load
  simp_rw [aux]
  simpa only [Fintype.sum_prod_type] using fiber_card_sum s
    (fun m : p.Marker => (m.1,m.2.1))

def light (s : Finset p.Marker) :=
  univ.filter fun x => 8 * load s x ≤ d.L * p.positions

theorem discarded (s : Finset p.Marker) :
    (p.objects - (d.light s).card) * (d.L * p.positions + 1) ≤ 8 * s.card := by
  let a := univ \ d.light s
  have hi (x) (hx : x ∈ a) : d.L * p.positions + 1 ≤ 8 * load s x := by
    have h := (mem_sdiff.mp hx).2
    simp [light] at h
    exact h
  have hb : a.card * (d.L * p.positions + 1) ≤ ∑ x, 8 * load s x :=
    (by simpa only [sum_const, nsmul_eq_mul, Nat.cast_id] using sum_le_sum hi :
      a.card * (d.L * p.positions + 1) ≤ ∑ x ∈ a, 8 * load s x).trans
      (sum_le_sum_of_subset (subset_univ _))
  rw [← mul_sum, loads] at hb
  simpa [a, card_sdiff_of_subset (subset_univ _), Sizes.Obj] using hb

def wild (s : Finset p.Marker) (x : p.Obj) :=
  univ.filter fun i => d.L < (selected s x i).card

def lists (s : Finset p.Marker) : p.Lists :=
  fun x i => if i ∈ d.wild s x then univ else selected s x i

theorem few_wild (s : Finset p.Marker) {x} (hx : x ∈ d.light s) :
    8 * (d.wild s x).card ≤ p.positions := by
  have h1 : (d.wild s x).card * (d.L+1) ≤ load s x := by
    calc
      _ = ∑ _ ∈ d.wild s x, (d.L+1) := by rw [sum_const,nsmul_eq_mul,Nat.cast_id]
      _ ≤ ∑ i ∈ d.wild s x, (selected s x i).card :=
        sum_le_sum fun _ hi => (mem_filter.mp hi).2
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  have h2 := (mem_filter.mp hx).2
  apply Nat.le_of_mul_le_mul_right _ (show 0 < d.L + 1 by omega)
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left 8 h1).trans (h2.trans (by rw [mul_comm d.L]; gcongr; omega))

theorem admissible_lists (s : Finset p.Marker) {x} (hx : x ∈ d.light s) :
    d.admissible (d.lists s x) := by
  constructor
  · intro i
    unfold lists
    split
    · exact Or.inr rfl
    · exact Or.inl (le_of_not_gt fun h => by
        rename_i hn
        exact hn (mem_filter.mpr ⟨mem_univ _, h⟩))
  · apply le_trans _ (d.few_wild s hx)
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro i hi
    by_contra hn
    have hh := (mem_filter.mp hi).2
    rw [lists, if_neg hn] at hh
    apply hn
    exact mem_filter.mpr ⟨mem_univ _, by rw [hh,card_univ,Fintype.card_fin]; exact d.smallList⟩

noncomputable def menu (s : Finset p.Marker) (x : p.Obj) :=
  univ.filter fun w => d.valid x w ∧ d.matchesList (d.lists s x) w

theorem short_menu {H} (dec : d.ListBound H) (s : Finset p.Marker) {x} (hx : x ∈ d.light s) :
    (d.menu s x).card < H := by
  let r := fun i => if i ∈ d.wild s x then ∅ else selected s x i
  have hr (i) : (r i).card ≤ d.L := by
    unfold r
    split
    · simp
    · rename_i h
      exact le_of_not_gt fun h' => h (mem_filter.mpr ⟨mem_univ _, h'⟩)
  apply lt_of_le_of_lt _ (dec r hr)
  apply card_le_card
  intro w hw
  have h := (mem_filter.mp hw).2.2
  unfold matchesList at h
  have sub : (univ.filter fun i => d.encode w i ∈ d.lists s x i) ⊆
      d.wild s x ∪ (univ.filter fun i => d.encode w i ∈ r i) := by
    intro i hi
    by_cases hi' : i ∈ d.wild s x
    · exact mem_union_left _ hi'
    · exact mem_union_right _ (by simpa [lists,r,hi'] using hi)
  have cnt := (card_le_card sub).trans (card_union_le ..)
  have wt := d.few_wild s hx
  exact mem_filter.mpr ⟨mem_univ _, by omega⟩

def Fits (a : Finset p.Obj) (l : p.Obj → Finset p.Word) (v : View p) : Prop :=
  d.Legal a v ∧ ∀ x ∈ a, v.row x ∈ l x

/-- A failure of this implication would itself define an uncovered pattern. -/
theorem locally_fits (s : Finset p.Marker) (hc : Covers d.hit s)
    {a} (ha : a ∈ d.sets) (hs : a ⊆ d.light s) :
    ∃ v, d.Fits a (d.menu s) v := by
  let r : p.Lists := fun x => if x ∈ a then d.lists s x else fun _ => ∅
  by_contra fail
  have hf : d.forbidden (a,r) := by
    refine ⟨ha, ?_, ?_, ?_⟩
    · intro x hx
      simpa only [r, if_pos hx] using d.admissible_lists s (hs hx)
    · intro x hx
      exact if_neg hx
    · rintro ⟨v,hv,hits⟩
      apply fail
      refine ⟨v,hv,fun x hx => mem_filter.mpr ⟨mem_univ _,hv.code x hx,?_⟩⟩
      simpa only [r,if_pos hx] using hits x hx
  obtain ⟨⟨x,i,z⟩,hm,hx,hmiss⟩ := hc ⟨(a,r),hf⟩
  change x ∈ a at hx
  change z ∉ r x i at hmiss
  apply hmiss
  simp only [r, if_pos hx, lists]
  split
  · exact mem_univ _
  · exact mem_filter.mpr ⟨mem_univ _,hm⟩

/-- Finite interface to Lemma 11. A small set can be extended to a tested
connected set of light objects after the two rounds of discards. -/
def Connector (j loss window : ℕ) : Prop :=
  ∀ lightSet : Finset p.Obj,
    (p.objects - lightSet.card) * (d.L*p.positions+1) ≤ 8 * (5*p.P*j) →
    ∃ av ⊆ lightSet, p.objects - av.card ≤ loss ∧
      ∀ a ⊆ av, a.card ≤ window → ∃ b ∈ d.sets, a ⊆ b ∧ b ⊆ lightSet

theorem prepare {j H loss window} (dec : d.ListBound H) (conn : d.Connector j loss window)
    (s : Finset p.Marker) (small : s.card ≤ 5*p.P*j) (hc : Covers d.hit s) :
    ∃ av : Finset p.Obj, p.objects - av.card ≤ loss ∧
      (∀ x ∈ av, (d.menu s x).card < H) ∧
      ∀ a ⊆ av, a.card ≤ window → ∃ v, d.Fits a (d.menu s) v := by
  obtain ⟨av, ha,hl,hgrow⟩ := conn _ ((d.discarded s).trans (Nat.mul_le_mul_left 8 small))
  refine ⟨av,hl, fun x hx => d.short_menu dec s (ha hx), ?_⟩
  intro a sub sz
  obtain ⟨b,hb,ab,bl⟩ := hgrow a sub sz
  obtain ⟨v,hv,hm⟩ := d.locally_fits s hc hb bl
  exact ⟨v,hv.restrict ab,fun x hx => hm x (ab hx)⟩

end Scheme
end DT
