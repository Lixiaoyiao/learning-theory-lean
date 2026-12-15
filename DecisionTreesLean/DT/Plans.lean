import DT.Graph

/-! Finite derivations in the first graph. Cost counts reads with repetition.
The support is stored separately, so the same known edge can be used in many branches. -/
namespace DT.Network
open Finset

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
variable (g : Network V E)

inductive Plan : V → ℕ → Finset E → Prop where
  | step (x : V) (s : Finset E) (sub : s ⊆ g.star x) (size : s.card = 60)
      (price : E → ℕ) (use : E → Finset E)
      (known : ∀ e ∈ s, e ∉ g.erased → price e = 1 ∧ use e = {e})
      (child : ∀ e ∈ s, e ∈ g.erased → Plan (g.other x e) (price e) (use e)) :
      Plan x (∑ e ∈ s, price e) (s.biUnion use)

variable {g} {x : V} {n : ℕ} {s : Finset E}

theorem Plan.bounds (p : g.Plan x n s) : s.card ≤ n ∧ Disjoint s g.erased := by
  induction p with
  | step v a sub size price use known child ih =>
    constructor
    · apply card_biUnion_le.trans
      apply sum_le_sum
      intro e he
      by_cases h : e ∈ g.erased
      · exact (ih e he h).1
      · simp [(known e he h).1, (known e he h).2]
    · apply disjoint_left.mpr
      intro u hu hue
      obtain ⟨e, he, heu⟩ := mem_biUnion.mp hu
      by_cases h : e ∈ g.erased
      · exact disjoint_left.mp (ih e he h).2 heu hue
      · rw [(known e he h).2] at heu
        exact h ((mem_singleton.mp heu) ▸ hue)

theorem Plan.lower (p : g.Plan x n s) : 60 ≤ n := by
  induction p with
  | step v a sub size price use known child ih =>
    calc
      60 = ∑ _ ∈ a, (1:ℕ) := by simp [size]
      _ ≤ _ := sum_le_sum fun e he => by
        by_cases h : e ∈ g.erased
        · exact le_trans (by decide : 1 ≤ 60) (ih e he h)
        · exact (known e he h).1.ge

variable (g)

def Feasible (v : V) : Prop := ∃ c A, g.Plan v c A

private theorem assemble (v : V) (s : Finset E) (hs : s ⊆ g.star v) (hn : s.card = 60)
    (h : ∀ e ∈ s, e ∈ g.erased → g.Feasible (g.other v e)) : g.Feasible v := by
  classical
  have avail (e : E) : ∃ p : ℕ × Finset E,
      (e ∉ g.erased → p = (1, {e})) ∧
      (e ∈ s → e ∈ g.erased → g.Plan (g.other v e) p.1 p.2) := by
    by_cases hh : e ∈ s ∧ e ∈ g.erased
    · obtain ⟨c,A,hp⟩ := h e hh.1 hh.2
      exact ⟨(c,A), fun hne => (hne hh.2).elim, fun _ _ => hp⟩
    · exact ⟨(1,{e}), fun _ => rfl, fun h1 h2 => (hh ⟨h1,h2⟩).elim⟩
  choose p hp using avail
  refine ⟨_, _, Plan.step v s hs hn (fun e => (p e).1) (fun e => (p e).2) ?_
    (fun e => (hp e).2)⟩
  intro e _ he
  simp [(hp e).1 he]

variable [Fintype V]

private theorem easy (v : V) (h : v ∉ g.hard) : ∃ A, g.Plan v 60 A := by
  have he : 60 ≤ #((g.star v) \ g.erased) := by simpa [hard] using h
  obtain ⟨s, hs, hn⟩ := exists_subset_card_eq he
  have hp := Plan.step (g := g) v s (hs.trans sdiff_subset) hn
    (fun _ => 1) (fun e => {e}) (fun _ _ _ => ⟨rfl,rfl⟩)
    (fun _ hx hu => ((mem_sdiff.mp (hs hx)).2 hu).elim)
  simp only [sum_const, hn, nsmul_eq_mul, Nat.cast_id, mul_one] at hp
  exact ⟨_, hp⟩

/-- If a vertex were stuck it would have 41 stuck neighbors (with multiplicity).
Averaging over the stuck set contradicts sparsity. -/
theorem feasible (sp : g.Sparse) (v : V) : g.Feasible v := by
  classical
  let a := univ.filter fun x => ¬g.Feasible x
  have sub : a ⊆ g.hard := by
    intro x hx
    by_contra he
    obtain ⟨s, hp⟩ := g.easy x he
    exact (mem_filter.mp hx).2 ⟨_, s, hp⟩
  have deg (x) (hx : x ∈ a) : 41 ≤ (g.into x a).card := by
    by_contra! h
    have sz := card_sdiff_add_card_eq_card (show g.into x a ⊆ g.star x from filter_subset ..)
    rw [g.star_card] at sz
    obtain ⟨s, hs, hn⟩ := exists_subset_card_eq
      (show 60 ≤ #((g.star x) \ g.into x a) by omega)
    apply (mem_filter.mp hx).2
    refine g.assemble x s (hs.trans sdiff_subset) hn ?_
    intro e he hu
    by_contra hf
    obtain ⟨ha,hna⟩ := mem_sdiff.mp (hs he)
    exact hna (mem_filter.mpr ⟨ha, hu, mem_filter.mpr ⟨mem_univ _, hf⟩⟩)
  have h1 : a.card * 41 ≤ g.arcs a a := by
    simpa only [sum_const, nsmul_eq_mul, Nat.cast_id] using sum_le_sum deg
  have h2 := g.mixed sp sub sub
  by_contra hv
  have hpos := card_pos.mpr (show a.Nonempty from ⟨v, mem_filter.mpr ⟨mem_univ _,hv⟩⟩)
  omega

open scoped Classical in
noncomputable def cost (sp : g.Sparse) (v : V) := Nat.find (g.feasible sp v)

variable (sp : g.Sparse)

theorem cost_spec (v : V) : ∃ A, g.Plan v (g.cost sp v) A := by
  classical
  exact Nat.find_spec (g.feasible sp v)

theorem cost_min {v : V} {c : ℕ} {A : Finset E} (p : g.Plan v c A) : g.cost sp v ≤ c := by
  classical
  exact Nat.find_min' (g.feasible sp v) ⟨_,p⟩

theorem cost_easy {v : V} (h : v ∉ g.hard) : g.cost sp v ≤ 60 := by
  obtain ⟨A,p⟩ := g.easy v h
  exact g.cost_min sp p

noncomputable def toll (v : V) (e : E) :=
  if e ∈ g.erased then g.cost sp (g.other v e) else 1

/-- Arbitrary 60-subsets give upper bounds, sufficient for the layer argument. -/
theorem cost_le (v : V) (a : Finset E) (h : a ⊆ g.star v) (n : a.card = 60) :
    g.cost sp v ≤ ∑ e ∈ a, g.toll sp v e := by
  choose u hu using g.cost_spec sp
  let use := fun e => if e ∈ g.erased then u (g.other v e) else {e}
  apply g.cost_min sp (Plan.step v a h n (g.toll sp v) use ?_ ?_)
  · intro e _ he
    simp [use,toll,he]
  · intro e _ he
    simpa [use,toll,he] using hu (g.other v e)

end DT.Network
