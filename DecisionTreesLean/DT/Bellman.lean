import DT.Batch

/-! A finite dynamic program for the plans in Lemma 8. Each stage inspects
only 60-subsets of a 100-star. Costs have a linear bit bound in the number
of vertices. The initial value is an upper bound, not a zero-cost cycle. -/
namespace DT.Network
open Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable (g : Network V E)

def value (c : V → ℕ) (x : V) (s : Finset E) :=
  ∑ e ∈ s, if e ∈ g.erased then c (g.other x e) else 1

def options (x : V) := powersetCard 60 (g.star x)

omit [Fintype V] [DecidableEq E] in
theorem options_nonempty (x : V) : (g.options x).Nonempty := by
  obtain ⟨a,sub,ha⟩ := exists_subset_card_eq (show 60 ≤ (g.star x).card by simp)
  exact ⟨a,mem_powersetCard.mpr ⟨sub,ha⟩⟩

def update (c : V → ℕ) (x : V) : ℕ :=
  ((g.options x).image (g.value c x)).min' ((g.options_nonempty x).image _)

def table : ℕ → V → ℕ
  | 0 => fun _ => 60^(Fintype.card V)
  | i+1 => g.update (table i)

omit [Fintype V] in
theorem update_le (c : V → ℕ) (x : V) {s} (hs : s ∈ g.options x) :
    g.update c x ≤ g.value c x s := min'_le _ _ (mem_image_of_mem _ hs)

omit [Fintype V] in
theorem realizes_update (c : V → ℕ) (x : V) :
    ∃ s ∈ g.options x, g.value c x s = g.update c x :=
  mem_image.mp (min'_mem _ _)

variable (sp : g.Sparse)

theorem lower_toll (x : V) (e : E) : 1 ≤ g.toll sp x e := by
  unfold toll
  split
  · obtain ⟨_,h⟩ := g.cost_spec sp (g.other x e)
    exact le_trans (by decide : 1 ≤ 60) h.lower
  · exact le_rfl

theorem opt_option (x : V) :
    ∃ s ∈ g.options x, g.value (g.cost sp) x s = g.cost sp x := by
  suffices aux : ∀ n a, g.Plan x n a → ∃ s ∈ g.options x, g.value (g.cost sp) x s ≤ n by
    obtain ⟨a,h⟩ := g.cost_spec sp x
    obtain ⟨s,hs,hv⟩ := aux _ a h
    exact ⟨s,hs,le_antisymm hv
      (g.cost_le sp x s (mem_powersetCard.mp hs).1 (mem_powersetCard.mp hs).2)⟩
  intro n a h
  cases h with
  | step _ s sub sz price use known child =>
    refine ⟨s,mem_powersetCard.mpr ⟨sub,sz⟩,sum_le_sum ?_⟩
    intro e he
    split
    · rename_i hu; exact g.cost_min sp (child e he hu)
    · rename_i hk; exact (known e he hk).1.ge

noncomputable def heightBound (x : V) := #{y | g.cost sp y ≤ g.cost sp x}

theorem height_pos (x : V) : 0 < g.heightBound sp x :=
  card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩

theorem descending {x s} (hs : s ∈ g.options x)
    (hv : g.value (g.cost sp) x s = g.cost sp x) {e : E} (he : e ∈ s) (hu : e ∈ g.erased) :
    g.heightBound sp (g.other x e) < g.heightBound sp x := by
  have sz := (mem_powersetCard.mp hs).2
  have rest : 59 ≤ ∑ i ∈ s.erase e, g.toll sp x i := by
    have h := sum_le_sum (s := s.erase e) (fun i _ => g.lower_toll sp x i)
    simpa only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, card_erase_of_mem he,sz] using h
  have small : g.cost sp (g.other x e) < g.cost sp x := by
    have h := add_sum_erase s (g.toll sp x) he
    change (∑ i ∈ s, g.toll sp x i) = _ at hv
    have eq : g.toll sp x e = g.cost sp (g.other x e) := if_pos hu
    omega
  apply card_lt_card
  refine (ssubset_iff_of_subset ?_).mpr ⟨x,mem_filter.mpr ⟨mem_univ _,le_rfl⟩,?_⟩
  · exact fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.trans small.le⟩
  · exact fun h => small.not_ge (mem_filter.mp h).2

theorem word_bound (k : ℕ) (x : V) (h : g.heightBound sp x ≤ k) :
    g.cost sp x ≤ 60^k := by
  induction k generalizing x with
  | zero => exact ((g.height_pos sp x).not_ge h).elim
  | succ k ih =>
    obtain ⟨s,hs,hv⟩ := g.opt_option sp x
    have sz := (mem_powersetCard.mp hs).2
    rw [← hv, pow_succ']
    unfold value
    rw [← sz, ← sum_const_nat (s := s) (f := fun _ => s.card ^ k) (fun _ _ => rfl)]
    apply sum_le_sum
    intro e he
    rw [sz]
    split
    · rename_i hu
      exact ih _ (Nat.le_of_lt_succ ((g.descending sp hs hv he hu).trans_le h))
    · exact Nat.one_le_pow _ _ (by decide)

theorem table_ge (k : ℕ) (x : V) : g.cost sp x ≤ g.table k x := by
  induction k generalizing x with
  | zero => exact g.word_bound sp _ _ (card_le_univ _)
  | succ k ih =>
    obtain ⟨s,hs,eq⟩ := g.realizes_update (g.table k) x
    rw [table,← eq]
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hs
    apply (g.cost_le sp x s sub sz).trans
    apply sum_le_sum
    intro e _
    unfold toll
    split
    · exact ih _
    · exact le_rfl

theorem table_eq (k : ℕ) (x : V) (h : g.heightBound sp x ≤ k) :
    g.table k x = g.cost sp x := by
  apply le_antisymm _ (g.table_ge sp _ _)
  induction k generalizing x with
  | zero => exact ((g.height_pos sp x).not_ge h).elim
  | succ k ih =>
    obtain ⟨s,hs,hv⟩ := g.opt_option sp x
    rw [table,← hv]
    apply (g.update_le _ _ hs).trans
    apply sum_le_sum
    intro e he
    split
    · rename_i hu
      exact ih _ (Nat.le_of_lt_succ ((g.descending sp hs hv he hu).trans_le h))
    · exact le_rfl

/-- Exact optimal costs can be read off after |V| stages. -/
theorem table_final (x : V) :
    g.table (Fintype.card V) x = g.cost sp x :=
  g.table_eq sp _ _ (card_le_univ _)

theorem table_bound (k : ℕ) (x : V) :
    g.table k x ≤ 60^(Fintype.card V + k) := by
  induction k generalizing x with
  | zero => exact le_rfl
  | succ k ih =>
    obtain ⟨s,hs⟩ := g.options_nonempty x
    have sz := (mem_powersetCard.mp hs).2
    rw [table,Nat.add_succ,pow_succ']
    apply (g.update_le _ _ hs).trans
    have eq : s.card * 60^(Fintype.card V + k) = 60 * 60^(Fintype.card V + k) :=
      congrArg (fun a => a * 60^(Fintype.card V + k)) sz
    rw [← eq, ← sum_const_nat (s := s) (f := fun _ => 60^(Fintype.card V + k)) (fun _ _ => rfl)]
    apply sum_le_sum
    intro e _
    split
    · exact ih _
    · exact Nat.one_le_pow _ _ (by decide)

include sp in
/-- The same cost table works simultaneously for every batch. -/
theorem lemma8_dp :
    ∃ read : E → Finset E,
    (∀ e, g.Plan (g.left e) (g.table (Fintype.card V) (g.left e)) (read e)) ∧
    ∀ q : Finset E, (∑ e ∈ q, g.table (Fintype.card V) (g.left e))^21 ≤
       60120^21 * Fintype.card E ^ 20 * q.card := by
  choose rd hr using g.cost_spec sp
  refine ⟨fun e => rd (g.left e), ?_, ?_⟩
  · intro e
    rw [g.table_final sp]
    exact hr _
  · intro q
    simp_rw [g.table_final sp]
    exact g.batch_bound sp q

end DT.Network
