import DT.Comparison
import DT.Lists

/-! Sequential knockout on exactly the true markers. It suffices to
keep all frequent winners as starts, even without inspecting their flags. -/
namespace DT.Layout
open Finset
open scoped Classical
variable {p : Sizes} {d : Scheme p} (u : Layout d) (r : u.Records)

noncomputable def playNext (i : p.Pos) (a : p.Player) :
    Option p.Player → Cube u.Bit → Option p.Player
  | none => fun _ => some a
  | some b => fun x => some (u.duel i a b x)

theorem knockout (i : p.Pos) (b : Fin u.G) (s : Finset p.Player) (hs : s ⊆ u.group b) :
    ∃ w : Cube u.Bit → Option p.Player, Cost (2^s.card) w ∧
      (∀ x a, w x = some a → a ∈ s) ∧
      ∀ x e, (u.term r e).holds x → (∃ a ∈ s, u.active e i a) →
        ∃ a, w x = some a ∧ u.active e i a := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => none, by simpa using Cost.pure _, by simp, by simp⟩
  | @insert a s h ih =>
    obtain ⟨w,cost,mem,active⟩ := ih ((subset_insert ..).trans hs)
    have costNext (z : Option p.Player) : Cost 2 (u.playNext i a z) := by
      cases z with
      | none => exact (Cost.pure _).weaken (by decide)
      | some c => exact (u.duel_cost i a c).map some
    refine ⟨_, by rw [card_insert_of_notMem h,pow_succ]; exact cost.seq _ costNext,?_,?_⟩
    · intro x v hv
      cases ht : w x with
      | none =>
        rw [ht,playNext] at hv
        rw [← Option.some.inj hv]
        exact mem_insert_self ..
      | some c =>
        rw [ht,playNext] at hv
        rw [← Option.some.inj hv,duel]
        split
        · exact mem_insert_self ..
        · exact mem_insert_of_mem (mem x c ht)
    · intro x e hx ha
      have either : u.active e i a ∨ ∃ c, w x = some c ∧ u.active e i c := by
        obtain ⟨z,hz,hza⟩ := ha
        rcases mem_insert.mp hz with hz|hz
        · exact Or.inl (hz ▸ hza)
        · exact Or.inr (active x e hx ⟨z,hz,hza⟩)
      cases ht : w x with
      | none =>
        refine ⟨a,by rw [playNext],either.resolve_right ?_⟩
        simp [ht]
      | some c =>
        have hw : u.active e i a ∨ u.active e i c := by simpa [ht] using either
        have eq : u.bucket a.1 = u.bucket c.1 :=
          (mem_filter.mp (hs (mem_insert_self ..))).2.trans
          (mem_filter.mp (hs (mem_insert_of_mem (mem x c ht)))).2.symm
        exact ⟨_,by rw [playNext],u.duel_active r hx eq hw⟩

def truth (d : Scheme p) (v : View p) (i : p.Pos) (c : p.Copy) : p.Player :=
  (c,d.encode (v.row c.1) i)

def entriesFor (v : View p) (i : p.Pos) (b : Fin u.G) :=
  (univ.filter fun c => u.bucket c = b).image (truth d v i)

def countFor (b : Fin u.G) := #{c | u.bucket c = b}

theorem total_slots : (∑ j : Fin u.G × p.Pos, u.countFor j.1) = 3*p.P := by
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, ← mul_sum]
  unfold countFor
  rw [fiber_card_sum]
  simp [Sizes.Copy, Sizes.Obj, Sizes.Pos, Sizes.P]
  ring

noncomputable def starts (w : Fin u.G × p.Pos → Option p.Player) :=
  univ.filter fun c : p.Copy =>
    p.positions < 4 * #{j | (w j).map Prod.fst = some c}

theorem few_starts (w : Fin u.G × p.Pos → Option p.Player) :
    (u.starts w).card ≤ 4*u.G := by
  let s := u.starts w
  have hsum : s.card * (p.positions+1) ≤ 4*(u.G*p.positions) := by
    calc
      _ = ∑ _ ∈ s, (p.positions+1) := by rw [sum_const,nsmul_eq_mul,Nat.cast_id]
      _ ≤ ∑ c ∈ s, 4 * #{j | (w j).map Prod.fst = some c} :=
        sum_le_sum fun _ hc => (mem_filter.mp hc).2
      _ ≤ 4*(u.G*p.positions) := by
        rw [← mul_sum]
        apply Nat.mul_le_mul_left
        let k := fun j => (w j).map Prod.fst
        have he := sum_card_fiberwise_eq_card_filter univ (s.image some) k
        rw [sum_image (fun _ _ _ _ h => Option.some.inj h)] at he
        apply le_trans (le_of_eq he)
        simpa [Sizes.Pos] using card_filter_le (univ : Finset (Fin u.G × p.Pos))
          (fun j => k j ∈ s.image some)
  exact Nat.le_of_mul_le_mul_right (hsum.trans
    (show 4*(u.G*p.positions) ≤ (4*u.G)*(p.positions+1) by
      rw [← mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_succ _))) (Nat.succ_pos _)

theorem initial {v : View p} (hv : d.Legal univ v) :
    ∃ roots : Cube u.Bit → Finset p.Copy, Cost (2^(3*p.P)) roots ∧
    (∀ x, (roots x).card ≤ 4*u.G) ∧
    ∀ x e, (u.term r e).holds x → (u.members e ∩ roots x).Nonempty := by
  have hg (j : Fin u.G × p.Pos) : u.entriesFor v j.2 j.1 ⊆ u.group j.1 := by
    intro a ha
    obtain ⟨c,hc,rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hc).2⟩
  choose w hw using fun j => u.knockout r j.2 j.1 _ (hg j)
  have cost (j : Fin u.G × p.Pos) : Cost (2^(u.countFor j.1)) (w j) :=
    (hw j).1.weaken (Nat.pow_le_pow_right (by decide) card_image_le)
  have all := Cost.all none _ w cost
  rw [prod_pow_eq_pow_sum, u.total_slots] at all
  refine ⟨_,all.map u.starts,fun _ => u.few_starts _,?_⟩
  intro x e hx
  obtain ⟨z,hz,miss⟩ := d.many_hits hv e
  let c := u.chosen e z
  have hc : c ∈ u.members e := (u.chosen_mem e).mpr hz
  refine ⟨c,mem_inter.mpr ⟨hc,mem_filter.mpr ⟨mem_univ _,?_⟩⟩⟩
  apply lt_of_lt_of_le miss
  apply Nat.mul_le_mul_left
  refine card_le_card_of_injOn (fun i => (u.bucket c,i)) ?_ (fun _ _ _ _ h => (Prod.mk.inj h).2)
  intro i hi
  let j := (u.bucket c,i)
  have ha : truth d v i c ∈ u.entriesFor v i (u.bucket c) :=
    mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  have hon : u.active e i (truth d v i c) := ⟨hc,(mem_filter.mp hi).2⟩
  obtain ⟨a,wa,act⟩ := (hw j).2.2 x e hx ⟨_,ha,hon⟩
  have eq : a.1 = c := u.one_copy act.1 hc (mem_filter.mp (hg j ((hw j).2.1 x a wa))).2
  apply mem_filter.mpr
  exact ⟨mem_univ _,show (w j x).map Prod.fst = some c by rw [wa]; simp [eq]⟩

end DT.Layout
