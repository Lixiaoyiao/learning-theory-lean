import DT.Protocol
import DT.Records
import DT.Tournament

/-! Completeness of the DNF reduction, with the complete finite leaf budget. -/
namespace DT.Layout
open Finset Explore
open scoped Classical
variable {p : Sizes} {d : Scheme p} (u : Layout d) (r : u.Records)

theorem probe_exact (hp : 0 < p.positions) (hl : 2*d.L < p.alphabet)
    {x : Cube u.Bit} {e : d.Pattern} (hx : (u.term r e).holds x)
    {c} (hc : c ∈ u.members e) : u.probe r x c = some (u.label e c) := by
  rw [probe,u.scan_exact r hp hl (u.agrees_of_term r hx hc),inspect]
  apply if_pos
  intro i b hb k z h
  unfold trial at h
  cases ha : champion c (u.label e c) i with
  | none => simp [ha] at h
  | some a =>
    obtain ⟨outA,firstA⟩ := champ_spec _ _ _ ha
    have ha' : u.active e i (c,a) := ⟨hc,outA⟩
    have le : u.active e i b → rank (c,a) ≤ rank b := by
      intro hact
      have eq : b.1 = c := u.one_copy hact.1 hc (mem_filter.mp hb).2
      rcases b with ⟨c',s⟩
      change c' = c at eq
      subst c'
      exact firstA s hact.2
    exact u.wins_of_active r hx ha' le _ _ (by simpa only [ha,Option.bind_some] using h)

theorem probe_pass {x : Cube u.Bit} {c} (hc : c ∈ accepted (u.probe r x)) :
    ∃ e, c ∈ u.members e ∧ ∀ i, u.tests c (u.label e c) x i := by
  have h := (mem_filter.mp hc).2
  unfold probe at h
  cases hs : u.scan r c x with
  | none => simp [hs,inspect] at h
  | some l =>
    obtain ⟨e,he,rfl⟩ := u.scan_some r hs
    refine ⟨e,he.1,?_⟩
    by_contra hh
    simp [hs,inspect,hh] at h

theorem bucket_exclusion (hp : 0 < p.positions) (x : Cube u.Bit) :
    (accepted (u.probe r x)).card ≤ u.G := by
  have inj : Set.InjOn u.bucket ↑(accepted (u.probe r x)) := by
    intro c hc c' hc' eq
    obtain ⟨e,he,te⟩ := u.probe_pass r hc
    obtain ⟨f,hf,tf⟩ := u.probe_pass r hc'
    obtain ⟨i,hi⟩ := ordinary_inter (u.mem_members.mp he).1 (u.mem_members.mp hf).1 hp
    obtain ⟨ie,if'⟩ := mem_inter.mp hi
    obtain ⟨a,ha⟩ := champ_exists c (u.label e c) i (mem_filter.mp ie).2
    obtain ⟨a',ha'⟩ := champ_exists c' (u.label f c') i (mem_filter.mp if').2
    have win : u.wins x i (c,a) (c',a') := by
      intro k z hk
      exact te i (c',a') (mem_filter.mpr ⟨mem_univ _,eq.symm⟩) k z (by simp [trial,ha,hk])
    have win' : u.wins x i (c',a') (c,a) := by
      intro k z hk
      exact tf i (c,a) (mem_filter.mpr ⟨mem_univ _,eq⟩) k z (by simp [trial,ha',hk])
    exact (Prod.mk.inj (u.unique_winner eq win win')).1
  rw [← card_image_iff.mpr inj]
  simpa using card_le_univ ((accepted (u.probe r x)).image u.bucket)

def pointers (_c : p.Copy) (l : p.Label) :=
  if l.1.card ≤ 32 then l.1 else ∅

theorem pointers_label (e : d.Pattern) (c : p.Copy) :
    pointers c (u.label e c) = u.links e c.1 :=
  if_pos (u.link_size e c.1)

theorem protocol (hp : 0 < p.positions) (hl : 2*d.L < p.alphabet)
    {v : View p} (hv : d.Legal univ v) :
    Nonempty (Protocol (u.encoding r) p.Copy p.Label u.G u.T 32 (2^(3*p.P)) u.probeBudget) := by
  obtain ⟨roots,rc,rs,found⟩ := u.initial r hv
  refine ⟨{
    members := u.members
    label := u.label
    next := pointers
    roots := roots
    probe := u.probe r
    size := u.member_size
    pos := u.pos
    degree := ?_
    internal := ?_
    linked := ?_
    uniq := u.label_uniqueness
    rootsCost := rc
    rootsCount := rs
    found := found
    affordable := ?_
    probeCost := u.probe_cost r
    acceptedCount := u.bucket_exclusion r hp
    faithful := fun _ _ hx _ hc => u.probe_exact r hp hl hx hc }⟩
  · intro c l
    unfold pointers
    split <;> simp_all only [card_empty, Nat.zero_le]
  · intro e c _
    rw [u.pointers_label]
    exact u.links_internal e c.1
  · intro e s sub ne closed
    exact u.links_connected e s sub ne fun c hc => by
      rw [← u.pointers_label e c]; exact closed _ hc
  · unfold probeBudget; positivity

def leafBudget (W : ℕ) :=
  2^(3*p.P) * u.probeBudget^(4*u.G + u.G*32) * (W+1)^(u.G/u.T)

/-- Lemma 14. The last hypothesis is the finite version of the overhead
estimate. The knockout needs no extra register read to select the roots. -/
theorem lemma14 (hp : 0 < p.positions) (hl : 2*d.L < p.alphabet)
    {v : View p} (hv : d.Legal univ v) {W : ℕ} (hw : ∀ e, (u.term r e).dom.card ≤ W)
    (budget : u.leafBudget W ≤ 2^(4*p.P)) :
    ∃ t : Tree u.Bit Bool, t.leaves ≤ 2^(4*p.P) ∧
      ∀ x, t.eval x = (u.encoding r).target x := by
  obtain ⟨q⟩ := u.protocol r hp hl hv
  exact (q.compile hw).weaken budget

end DT.Layout
