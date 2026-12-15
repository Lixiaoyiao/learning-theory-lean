import DT.Geometry
import DT.Average

/-! Existence of a small sample with few global and few sampled defects. -/
namespace DT.Scheme
open Finset Sample
open scoped Classical
variable {p : Sizes} (d : Scheme p) (a : Finset p.Obj) (l : p.Obj → Finset p.Word)
variable {r : ℕ}

noncomputable def defects (q : ℕ) (s : Finset p.Obj) :=
  a.filter fun x => ¬d.spread s l (2*q) x

theorem defects_indep (loopless : ∀ x, x ∉ d.nbr x) (q : ℕ) (z : Fin r)
    (x) (ω ψ : Draw p.Obj r) (eq : ∀ y, y ≠ x → ω y = ψ y) :
    x ∈ d.defects a l q (pick z a ω) ↔ x ∈ d.defects a l q (pick z a ψ) := by
  have same (u v : p.Word) : d.diff x u v ∩ pick z a ω = d.diff x u v ∩ pick z a ψ := by
    ext y
    by_cases h : y = x
    · subst y; simp [diff,loopless]
    · simp [pick,eq y h]
  simp only [defects,mem_filter,spread,same]

variable {d a l} {b : Bounds} {g : Scale}

/-- A union bound over ordered pairs of local words at one object. -/
private theorem defect_at (gg : d.Geometry b g) (z : Fin g.r)
    (x : p.Obj) (small : (l x).card < b.H)
    (valid : ∀ w ∈ l x, d.valid x w)
    (dist : ∀ w v, d.valid x w → d.valid x v → w ≠ v →
      3*g.r*g.q ≤ (d.diff x w v ∩ a).card) :
    g.q * #{ω : Draw p.Obj g.r | x ∈ d.defects a l g.q (pick z a ω)} ≤
      16*b.H^2 * N p.Obj g.r := by
  let pairs := ((l x) ×ˢ (l x)).filter fun q => q.1 ≠ q.2
  let event := fun q : p.Word × p.Word =>
    univ.filter (fun ω : Draw p.Obj g.r =>
      (pick z (d.diff x q.1 q.2 ∩ a) ω).card < 2*g.q)
  have sub : (univ.filter fun ω : Draw p.Obj g.r =>
      x ∈ d.defects a l g.q (pick z a ω)) ⊆ pairs.biUnion event := by
    intro ω hω
    have hh := (mem_filter.mp (mem_filter.mp hω).2).2
    unfold spread at hh
    push Not at hh
    obtain ⟨w,hw,v,hv,ne,hlo⟩ := hh
    have eq : pick z (d.diff x w v ∩ a) ω = d.diff x w v ∩ pick z a ω := by
      ext i; simp [pick,and_assoc]
    exact mem_biUnion.mpr ⟨(w,v),mem_filter.mpr ⟨mem_product.mpr ⟨hw,hv⟩,ne⟩,
      mem_filter.mpr ⟨mem_univ _,by simpa only [eq] using hlo⟩⟩
  have steps (q) (hq : q ∈ pairs) : g.q*(event q).card ≤ 16 * N p.Obj g.r := by
    obtain ⟨h,ne⟩ := mem_filter.mp hq
    obtain ⟨hw,hv⟩ := mem_product.mp h
    apply Sample.low z _ gg.rpos gg.qpos (dist _ _ (valid _ hw) (valid _ hv) ne)
    exact (card_le_card inter_subset_left).trans ((card_filter_le ..).trans (gg.degree _))
  apply (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)).trans
  rw [mul_sum]
  have hsz : pairs.card ≤ b.H^2 := by
    apply (card_filter_le ..).trans
    rw [card_product,pow_two]
    exact Nat.mul_le_mul small.le small.le
  apply (sum_le_sum steps).trans
  rw [sum_const,nsmul_eq_mul,Nat.cast_id]
  exact (Nat.mul_le_mul_right _ hsz).trans_eq (by ring)

theorem Geometry.sample_exists (gg : d.Geometry b g)
    (loss : p.objects - a.card ≤ b.loss)
    (short : ∀ x ∈ a, (l x).card < b.H)
    (valid : ∀ x ∈ a, ∀ w ∈ l x, d.valid x w) :
    ∃ s ⊆ a, s.card ≤ b.cap ∧ (d.defects a l g.q s).card ≤ g.r*g.faults ∧
      (d.defects a l g.q s ∩ s).card ≤ g.faults := by
  let z : Fin g.r := ⟨0,gg.rpos⟩
  let bad := fun ω => d.defects a l g.q (pick z a ω)
  have sub (ω) : bad ω ⊆ a := filter_subset ..
  let K := N p.Obj g.r
  obtain ⟨exc,he,hsep⟩ := gg.degrade a loss
  have hcnt (x) (hx : x ∈ a) :
      g.q * #{ω | x ∈ bad ω} ≤
        (if x ∈ exc then g.q*K else 0) + 16*b.H^2*K := by
    by_cases h : x ∈ exc
    · rw [if_pos h]
      exact le_add_right (Nat.mul_le_mul_left _ (card_le_univ _))
    · rw [if_neg h,zero_add]
      exact defect_at gg z x (short x hx) (valid x hx) (hsep x h)
  have hbound : 4 * (∑ ω, (bad ω).card) ≤ K * (g.r*g.faults) := by
    have hsum := sum_le_sum hcnt
    rw [← mul_sum,← transpose bad a sub,sum_add_distrib,← sum_filter,
      sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_id,Nat.cast_id] at hsum
    have hs : (a.filter fun x => x ∈ exc).card ≤ g.exceptional + 16*b.loss :=
      (card_le_card (fun _ hx => (mem_filter.mp hx).2)).trans he
    have hc : a.card ≤ p.objects := (card_le_univ a).trans_eq (Fintype.card_fin _)
    have aux := hsum.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hs)
      (Nat.mul_le_mul_right _ hc))
    apply Nat.le_of_mul_le_mul_left _ gg.qpos
    nlinarith only [Nat.mul_le_mul_left 4 aux, Nat.mul_le_mul_right K gg.sample]
  obtain ⟨ω,h1,h2,h3⟩ := choose_sample z bad a gg.fpos
    (by rw [Fintype.card_fin];exact gg.positive) gg.rpos sub
    (d.defects_indep a l gg.loopless g.q z) hbound
  rw [Fintype.card_fin] at h1
  exact ⟨_, filter_subset .., Nat.le_of_mul_le_mul_left (h1.trans gg.size) gg.rpos,h2,h3⟩

end DT.Scheme
