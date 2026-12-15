import DT.Plans

/-! Discrete layer counting for Lemma 8. No matching theorem, fractional
weights, real powers or analytic moment estimates are used. -/
namespace DT
open Finset

private theorem least_sixty {E : Type} [DecidableEq E] (s : Finset E)
    (hn : s.card = 100) (p : E → ℕ) :
    ∃ a ⊆ s, a.card = 60 ∧ ∀ r : ℕ,
      #{e ∈ a | r < p e} ≤ #{e ∈ s | r < p e} - 40 := by
  obtain ⟨b,hb,nb⟩ := exists_subset_card_eq (show 60 ≤ s.card by omega)
  obtain ⟨a, ha, hmin⟩ := exists_min_image (powersetCard 60 s) (fun a => ∑ e ∈ a, p e)
    ⟨b, mem_powersetCard.mpr ⟨hb,nb⟩⟩
  obtain ⟨sub,na⟩ := mem_powersetCard.mp ha
  refine ⟨a, sub, na, ?_⟩
  intro r
  let z := a.filter (fun e => r < p e)
  change z.card ≤ _
  by_cases he : z.Nonempty
  · obtain ⟨e, he⟩ := he
    obtain ⟨hea, hr⟩ := mem_filter.mp he
    have larger : ∀ u ∈ s \ a, r < p u := by
      intro u hu
      obtain ⟨us,ua⟩ := mem_sdiff.mp hu
      have un : u ∉ a.erase e := fun h => ua (mem_of_mem_erase h)
      have hh := hmin (insert u (a.erase e)) (mem_powersetCard.mpr
        ⟨insert_subset us ((erase_subset ..).trans sub),
          by rw [card_insert_of_notMem un, card_erase_of_mem hea, na]⟩)
      simp only [sum_insert un] at hh
      have hsum := sum_erase_add a p hea
      omega
    have bound : (s \ a) ∪ z ⊆ s.filter (fun u => r < p u) := by
      intro u hu
      rcases mem_union.mp hu with h|h
      · exact mem_filter.mpr ⟨(mem_sdiff.mp h).1, larger u h⟩
      · exact mem_filter.mpr ⟨sub (mem_filter.mp h).1, (mem_filter.mp h).2⟩
    have cnt := card_le_card bound
    rw [card_union_of_disjoint (disjoint_left.mpr (fun _ h h' =>
      (mem_sdiff.mp h).2 (mem_filter.mp h').1))] at cnt
    have := card_sdiff_add_card_eq_card sub
    unfold z at *
    omega
  · rw [not_nonempty_iff_eq_empty.mp he, card_empty]
    exact Nat.zero_le _

private theorem layer (t k n : ℕ) (h : n ≤ k) :
    (n - t) = ∑ i ∈ range k, if t+i < n then (1:ℕ) else 0 := by
  have aux (m : ℕ) :
      (∑ i ∈ range m, if t+i < n then (1:ℕ) else 0) = min m (n-t) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih]
      split <;> omega
  rw [aux]
  omega

namespace Network
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable (g : Network V E) (sp : g.Sparse)

noncomputable def peak (r : ℕ) := g.hard.filter fun v => r < g.cost sp v
noncomputable def phi (t : ℕ) := ∑ v ∈ g.hard, (g.cost sp v - t)

include sp in
/-- A mixed cut to a high-cost set pays for the layer *after* discarding
the most expensive 40 ports of every star. -/
theorem cut (h : Finset V) (hh : h ⊆ g.hard) :
    79 * (∑ v ∈ g.hard, ((g.into v h).card - 40)) ≤ 60 * h.card := by
  let a := g.hard.filter fun v => 40 < (g.into v h).card
  have ha : a ⊆ g.hard := filter_subset .. 
  have bound := g.mixed sp ha hh
  have hq : (∑ v ∈ g.hard, ((g.into v h).card - 40)) + a.card * 40 = g.arcs a h := by
    have eq : (∑ v ∈ g.hard, ((g.into v h).card - 40)) =
        ∑ v ∈ a, ((g.into v h).card - 40) :=
      (sum_subset ha fun v hv hn => Nat.sub_eq_zero_of_le
        (le_of_not_gt fun hg => hn (mem_filter.mpr ⟨hv,hg⟩))).symm
    rw [eq, ← sum_const_nat (s := a) (f := fun _ => (40:ℕ)) (fun _ _ => rfl),
      ← sum_add_distrib]
    exact sum_congr rfl fun v hv => Nat.sub_add_cancel (mem_filter.mp hv).2.le
  have hm : g.arcs a h ≤ a.card * 100 := by
    simpa only [nsmul_eq_mul, Nat.cast_id] using
      sum_le_card_nsmul a (fun v => (g.into v h).card) 100
        (fun v _ => (card_filter_le ..).trans (g.star_card v).le)
  omega

theorem price_layer (x : V) {r : ℕ} (hr : 60 ≤ r) :
    ((g.star x).filter fun e => r < g.toll sp x e) = g.into x (g.peak sp r) := by
  ext e
  simp only [into, mem_filter, peak, toll]
  by_cases hu : e ∈ g.erased
  · rw [if_pos hu]
    have hh (h : r < g.cost sp (g.other x e)) : g.other x e ∈ g.hard :=
      by_contra fun hn => (not_lt.mpr ((g.cost_easy sp hn).trans hr)) h
    exact ⟨fun h => ⟨h.1,hu,hh h.2,h.2⟩, fun h => ⟨h.1,h.2.2.2⟩⟩
  · simp [hu, show ¬r < 1 by omega]

/-- 79 Φ(60t) ≤ 60 Φ(t), slightly stronger than 80 Φ(60t) ≤ 61 Φ(t). -/
theorem contraction {t : ℕ} (ht : 60 ≤ t) :
    79 * g.phi sp (60*t) ≤ 60 * g.phi sp t := by
  let k := 1 + ∑ v : V, g.cost sp v
  have ck (v : V) : g.cost sp v ≤ k := by
    have hh := single_le_sum (s := univ) (f := g.cost sp) (fun _ _ => Nat.zero_le _) (mem_univ v)
    unfold k
    omega
  have tk (v : V) (e : E) : g.toll sp v e ≤ k := by
    unfold toll
    split
    · exact ck _
    · unfold k; omega
  have localBound (x : V) : g.cost sp x - 60*t ≤
      ∑ i ∈ range k, ((g.into x (g.peak sp (t+i))).card - 40) := by
    obtain ⟨a, ha, na, hmin⟩ := least_sixty _ (g.star_card x) (g.toll sp x)
    have hsum := g.cost_le sp x a ha na
    have hc : (∑ e ∈ a, g.toll sp x e) ≤ (∑ e ∈ a, (g.toll sp x e - t)) + 60 * t := by
      rw [← na, ← sum_const_nat (s := a) (f := fun _ => t) (fun _ _ => rfl), ← sum_add_distrib]
      exact sum_le_sum fun e _ => by omega
    apply (Nat.sub_le_iff_le_add.mpr (hsum.trans hc)).trans
    simp_rw [fun e => layer t k (g.toll sp x e) (tk x e)]
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    rw [← card_filter, ← g.price_layer sp x (show 60 ≤ t+i by omega)]
    exact hmin _
  have ident : g.phi sp t = ∑ i ∈ range k, (g.peak sp (t+i)).card := by
    unfold phi peak
    simp_rw [fun v => layer t k (g.cost sp v) (ck v)]
    rw [sum_comm]
    simp_rw [card_filter]
  rw [ident, mul_sum]
  apply (Nat.mul_le_mul_left 79 (sum_le_sum (s := g.hard) (fun x _ => localBound x))).trans
  rw [sum_comm, mul_sum]
  exact sum_le_sum fun i _ => g.cut sp _ (filter_subset ..)

end Network
end DT
