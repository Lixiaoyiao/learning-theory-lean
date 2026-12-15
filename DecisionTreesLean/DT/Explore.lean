import DT.Cost

/-! A bounded exploration performed by a real binary decision tree. Failed
attempts are remembered, even when their result is the empty option. -/
namespace DT.Explore
open Finset
open scoped Classical
variable {I C L : Type} [Fintype C] [DecidableEq C]

def accepted (h : C → Option L) := univ.filter fun c => (h c).isSome

def out (links : C → L → Finset C) (c : C) (a : Option L) : Finset C :=
  match a with
  | none => ∅
  | some l => links c l

variable (links : C → L → Finset C)

def front (roots : Finset C) (h : C → Option L) :=
  roots ∪ (accepted h).biUnion (fun c => out links c (h c))

theorem front_le (roots : Finset C) (v : C → Option L) {D : ℕ}
    (bound : ∀ c l, (links c l).card ≤ D) :
    (front links roots v).card ≤ roots.card + (accepted v).card * D := by
  apply (card_union_le ..).trans
  apply Nat.add_le_add_left
  apply card_biUnion_le.trans
  rw [← sum_const_nat (s := accepted v) (f := fun _ => D) (fun _ _ => rfl)]
  apply sum_le_sum
  intro c _
  cases v c with
  | none => simp [out]
  | some l => exact bound c l

def entries (v : C → Option L) (s : Finset C) : C → Option L :=
  fun c => if c ∈ s then v c else none

theorem front_mono (roots : Finset C) (v : C → Option L) (s : Finset C) :
    front links roots (entries v s) ⊆ front links roots v := by
  apply union_subset_union (Subset.refl _)
  intro x hx
  obtain ⟨c,hc,hx⟩ := mem_biUnion.mp hx
  have hs : c ∈ s := by
    by_contra h
    simp [entries,h,out] at hx
  exact mem_biUnion.mpr ⟨c,by simpa [entries,hs,accepted] using hc,
    by simpa [entries,hs] using hx⟩

variable (probe : Cube I → C → Option L)

noncomputable def walk (roots : Finset C) : ℕ → Finset C → (C → Option L) → Cube I → C → Option L
  | 0, _, h, _ => h
  | n+1, s, h, x =>
    if pick : (front links roots h \ s).Nonempty then
      let c := Classical.choose pick
      walk roots n (insert c s) (Function.update h c (probe x c)) x
    else h

theorem walk_cost {k : ℕ} (hk : 0 < k) (probeCost : ∀ c, Cost k fun x => probe x c)
    (roots : Finset C) (fuel : ℕ) (s : Finset C) (h : C → Option L) :
    Cost (k^fuel) (walk links probe roots fuel s h) := by
  induction fuel generalizing s h with
  | zero => simpa only [pow_zero, walk] using (Cost.pure (I := I) h)
  | succ n ih =>
    rw [pow_succ']
    by_cases pick : (front links roots h \ s).Nonempty
    · let c := Classical.choose pick
      exact ((probeCost c).seq (fun a => walk links probe roots n (insert c s)
         (Function.update h c a)) (fun _ => ih _ _)).congr fun x => by
           rw [walk, dif_pos pick]
    · exact ((Cost.pure h).weaken (by exact Nat.mul_pos hk (pow_pos hk n) : 1 ≤ k * k^n)).congr fun x => by
        rw [walk,dif_neg pick]

/-- The resulting partial table is closed under all reported links. -/
theorem walk_closed (x : Cube I) (roots : Finset C) (n : ℕ) (s : Finset C)
    (hs : s ⊆ front links roots (probe x))
    (hn : (front links roots (probe x)).card ≤ s.card + n) :
    ∃ z, walk links probe roots n s (entries (probe x) s) x = entries (probe x) z ∧
      front links roots (entries (probe x) z) ⊆ z := by
  induction n generalizing s with
  | zero =>
    have eq := eq_of_subset_of_card_le hs (by simpa using hn)
    refine ⟨s, rfl, ?_⟩
    exact (front_mono links roots (probe x) s).trans eq.ge
  | succ n ih =>
    rw [walk]
    split
    · rename_i pick
      let c := Classical.choose pick
      obtain ⟨hc,hnc⟩ := mem_sdiff.mp (show c ∈ _ from Classical.choose_spec pick)
      have eq : Function.update (entries (probe x) s) c (probe x c) =
          entries (probe x) (insert c s) := by
        funext d
        by_cases h : d = c
        · subst d; simp [entries]
        · simp [h,entries]
      have sub := insert_subset (front_mono links roots (probe x) s hc) hs
      have hsize : (front links roots (probe x)).card ≤ (insert c s).card + n := by
        rw [card_insert_of_notMem hnc]; omega
      dsimp only
      rw [eq]
      exact ih _ sub hsize
    · rename_i h
      refine ⟨s,rfl,?_⟩
      intro c hc
      by_contra hn'
      exact h ⟨c,mem_sdiff.mpr ⟨hc,hn'⟩⟩

end DT.Explore
