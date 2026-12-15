import DT.Explore

/-! Connected local records. Only the cheap operations are performed on many
copies. Full term checks are limited by disjointness, including on inputs
where no term holds. -/
namespace DT
open Finset Explore
open scoped Classical

variable {I E M C L : Type} [Fintype C] [DecidableEq C] [Fintype E]

structure Protocol (d : Encoding I E M) (C L : Type) [Fintype C] [DecidableEq C]
    (G T D Broot Bprobe : ℕ) where
  members : E → Finset C
  label : E → C → L
  next : C → L → Finset C
  roots : Cube I → Finset C
  probe : Cube I → C → Option L
  size : ∀ e, (members e).card = T
  pos : 0 < T
  degree : ∀ c l, (next c l).card ≤ D
  internal : ∀ e, ∀ c ∈ members e, next c (label e c) ⊆ members e
  linked : ∀ e, ∀ a ⊆ members e, a.Nonempty →
    (∀ c ∈ a, next c (label e c) ⊆ a) → a = members e
  uniq : ∀ e f, members e = members f →
    (∀ c ∈ members e, label e c = label f c) → e = f
  rootsCost : Cost Broot roots
  rootsCount : ∀ x, (roots x).card ≤ 4*G
  found : ∀ x e, (d.term e).holds x → (members e ∩ roots x).Nonempty
  affordable : 0 < Bprobe
  probeCost : ∀ c, Cost Bprobe (fun x => probe x c)
  acceptedCount : ∀ x, (accepted (probe x)).card ≤ G
  faithful : ∀ x e, (d.term e).holds x → ∀ c ∈ members e, probe x c = some (label e c)

namespace Protocol

variable {d : Encoding I E M} {G T D A B : ℕ} (p : Protocol d C L G T D A B)
variable {W : ℕ}

noncomputable def candidates (h : C → Option L) : Finset E :=
  univ.filter fun e => ∀ c ∈ p.members e, h c = some (p.label e c)

theorem disjoint_candidates (h : C → Option L) {e f : E}
    (he : e ∈ p.candidates h) (hf : f ∈ p.candidates h)
    (overlap : (p.members e ∩ p.members f).Nonempty) : e = f := by
  have same (c) (hc : c ∈ p.members e ∩ p.members f) : p.label e c = p.label f c := by
    obtain ⟨a,b⟩ := mem_inter.mp hc
    exact Option.some.inj (((mem_filter.mp he).2 c a).symm.trans ((mem_filter.mp hf).2 c b))
  have closed (c) (hc : c ∈ p.members e ∩ p.members f) :
      p.next c (p.label e c) ⊆ p.members e ∩ p.members f :=
    subset_inter (p.internal e c (mem_inter.mp hc).1)
      (by rw [same c hc]; exact p.internal f c (mem_inter.mp hc).2)
  have e1 := p.linked e _ inter_subset_left overlap closed
  have e2 := p.linked f _ inter_subset_right overlap fun c hc => by
    rw [← same c hc]; exact closed c hc
  exact p.uniq _ _ (e1.symm.trans e2) fun c hc => same c (by rwa [e1])

theorem count (h : C → Option L) :
    (p.candidates h).card * T ≤ (accepted h).card := by
  have dis : (↑(p.candidates h) : Set E).PairwiseDisjoint p.members := by
    intro e he f hf hn
    exact disjoint_left.mpr fun c ce cf =>
      hn (p.disjoint_candidates h he hf ⟨c, mem_inter.mpr ⟨ce,cf⟩⟩)
  have sub : (p.candidates h).biUnion p.members ⊆ accepted h := by
    intro c hc
    obtain ⟨e,he,ce⟩ := mem_biUnion.mp hc
    exact mem_filter.mpr ⟨mem_univ _, by rw [(mem_filter.mp he).2 c ce]; rfl⟩
  have hle := card_le_card sub
  rw [card_biUnion dis] at hle
  simpa only [p.size, sum_const, nsmul_eq_mul, Nat.cast_id] using hle

noncomputable def logbook (x : Cube I) :=
  walk p.next p.probe (p.roots x) (4*G + G*D) ∅ (fun _ => none) x

theorem complete (x : Cube I) :
    (p.candidates (p.logbook x)).card ≤ G/T ∧
    ∀ e, (d.term e).holds x → e ∈ p.candidates (p.logbook x) := by
  have lim : (front p.next (p.roots x) (p.probe x)).card ≤ (∅ : Finset C).card + (4*G + G*D) := by
    rw [card_empty, zero_add]
    exact (front_le p.next _ _ p.degree).trans (Nat.add_le_add (p.rootsCount x)
      (Nat.mul_le_mul_right D (p.acceptedCount x)))
  obtain ⟨z,eq,closed⟩ := walk_closed p.next p.probe x (p.roots x) _
    ∅ (empty_subset _) lim
  have empty : entries (p.probe x) ∅ = (fun _ => none) := by funext c; simp [entries]
  rw [empty] at eq
  rw [logbook, eq]
  constructor
  · apply (Nat.le_div_iff_mul_le p.pos).mpr
    apply (p.count _).trans
    apply le_trans _ (p.acceptedCount x)
    apply card_le_card
    intro c hc
    by_cases h : c ∈ z
    · simpa [accepted,entries,h] using hc
    · simp [accepted,entries,h] at hc
  · intro e he
    have meet : (p.members e ∩ z).Nonempty := by
      obtain ⟨c,hc⟩ := p.found x e he
      exact ⟨c, mem_inter.mpr ⟨(mem_inter.mp hc).1,
        closed (mem_union_left _ (mem_inter.mp hc).2)⟩⟩
    have all : p.members e ∩ z = p.members e := by
      apply p.linked e _ inter_subset_left meet
      intro c hc u hu
      obtain ⟨ce,cz⟩ := mem_inter.mp hc
      have ht : entries (p.probe x) z c = some (p.label e c) := by
        rw [entries, if_pos cz, p.faithful x e he c ce]
      refine mem_inter.mpr ⟨p.internal e c ce hu, closed (mem_union_right _ ?_)⟩
      refine mem_biUnion.mpr ⟨c,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · rw [ht]; rfl
      · rw [ht]; exact hu
    refine mem_filter.mpr ⟨mem_univ _, fun c hc => ?_⟩
    have cz : c ∈ z := (mem_inter.mp (show c ∈ p.members e ∩ z by rwa [all])).2
    rw [entries,if_pos cz, p.faithful x e he c hc]

noncomputable def verify (a : Finset E) (x : Cube I) :=
  decide (∃ e ∈ a, (d.term e).holds x)

omit [Fintype E] in
theorem verifyCost [DecidableEq I] (hw : ∀ e, (d.term e).dom.card ≤ W) (a : Finset E) :
    Cost ((W+1)^a.card) (verify (d := d) a) := by
  classical
  have check := Cost.tabulate a false (fun _ => W+1)
    (fun e (x : Cube I) => decide ((d.term e).holds x))
    (fun e _ => (Cost.checkTerm _).weaken (Nat.add_le_add_right (hw e) 1))
  rw [prod_const] at check
  apply (check.map (fun y => decide (∃ e ∈ a, y e = true))).congr
  intro x
  simp [verify]

include p in
/-- Guard the number of final checks on *unreachable* transcripts too. -/
theorem compile [DecidableEq I] (hw : ∀ e, (d.term e).dom.card ≤ W) :
    Cost (A * B^(4*G + G*D) * (W+1)^(G/T)) d.target := by
  have walkBound : Cost (A*B^(4*G + G*D)) p.logbook :=
    p.rootsCost.seq (fun r => walk p.next p.probe r (4*G + G*D) ∅ (fun _ => none))
      (fun r => walk_cost p.next p.probe p.affordable p.probeCost r _ _ _)
  let last := fun h => if (p.candidates h).card ≤ G/T then
    verify (d := d) (p.candidates h) else (fun _ => false)
  have cost (h) : Cost ((W+1)^(G/T)) (last h) := by
    dsimp only [last]
    split
    · rename_i hle
      exact (verifyCost hw _).weaken (Nat.pow_le_pow_right (by omega) hle)
    · exact (Cost.pure _).weaken (Nat.one_le_pow _ _ (by omega))
  apply (walkBound.seq last cost).congr
  intro x
  obtain ⟨bound,all⟩ := p.complete x
  simp only [last,if_pos bound,verify]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, Encoding.target_iff]
  exact ⟨fun ⟨e,_,he⟩ => ⟨e,he⟩, fun ⟨e,he⟩ => ⟨e,all e he,he⟩⟩

end Protocol
end DT
