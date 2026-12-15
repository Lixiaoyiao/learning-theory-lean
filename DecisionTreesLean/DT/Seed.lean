import DT.Prune
import DT.SeedDistance
import DT.Reveal
import DT.Recovery

/-! Lemma 10. The graph input is a one-sided mutual-information mixing
inequality for arbitrary reports, as in Lemma 9. It does not mention
consistent assignments, candidate counts or the existence of a seed. -/
namespace DT.Scheme
open Finset
open scoped Classical
variable {p : Sizes} (d : Scheme p)
noncomputable section

def edgeInfo (s : Finset p.Obj) (F : p.Obj → p.Row → p.Word) (a : Finset p.Row) :=
  ∑ x ∈ s, ∑ y ∈ d.near x s, Info.drop a (F x) (F y)

/-- Natural logs, both directions counted. The factor half is the side
size m'. The error here is for sums and a single random assignment,
so the unnormalised information inequality multiplies it by |a|. -/
structure Mixing (b : Bounds) (g : Scale) where
  gain : ℝ
  error : ℝ
  gainPos : 0 < gain
  errorNonneg : 0 ≤ error
  balance : 2 * g.half = p.objects
  address : 0 < b.H
  time : 0 < g.rounds
  rounds : 4 * Real.log b.H ≤ (g.rounds : ℝ)*gain
  count : 4*b.H^g.rounds ≤ b.K
  room : g.degree * ((b.cap : ℝ)*((b.cap : ℝ)*gain)) + error ≤
    (g.half : ℝ)*((g.cutoff+1 : ℕ):ℝ)*g.q/2
  mix : ∀ (s : Finset p.Obj) (F : p.Obj → p.Row → p.Word) (a : Finset p.Row),
    2 ≤ a.card → a.card ≤ b.K → (∀ x ∈ s, (a.image (F x)).card ≤ b.H) →
    (g.half : ℝ) * d.edgeInfo s F a ≤
      g.degree * Info.total s F a + error * a.card

def atWord (x : p.Obj) (a : p.Row) := a x

variable {d} {b : Bounds} {g : Scale} {s : Finset p.Obj} {l : p.Obj → Finset p.Word}

theorem report_range (short : ∀ x ∈ s, (l x).card < b.H)
    {a : Finset p.Row} (sub : a ⊆ d.answers s l) :
    ∀ x ∈ s, (a.image (atWord x)).card ≤ b.H := by
  intro x hx
  apply le_trans _ (short x hx).le
  apply card_le_card
  intro w hw
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
  exact (mem_filter.mp (sub hu)).2.1 x hx

theorem Geometry.edge_bound (gg : d.Geometry b g)
    (dist : ∀ x ∈ s, d.spread s l g.q x)
    {a : Finset p.Row} (sub : a ⊆ d.answers s l) (lo : 2 ≤ a.card) :
    ((g.cutoff+1 : ℕ):ℝ)*g.q*a.card/2 ≤ d.edgeInfo s atWord a := by
  have localCost (x) (hx : x ∈ s) (y) (hy : y ∈ d.near x s) :
      ((d.differentAt a x y).card : ℝ) ≤
        (a.card : ℝ) * Info.drop a (atWord x) (atWord y) := by
    obtain ⟨adj,ys⟩ := mem_inter.mp hy
    apply Info.missing_pairs _ _ _ _ (filter_subset ..)
    intro u v h w hw h1 h2
    obtain ⟨pair,neq⟩ := mem_filter.mp h
    obtain ⟨_,hv⟩ := mem_product.mp pair
    have cw := (mem_filter.mp (sub hw)).2.2.1
    have cv := (mem_filter.mp (sub hv)).2.2.1
    apply neq
    change w x = u x at h1
    change w y = v y at h2
    change d.report x y (u x) = d.report x y (v x)
    rw [← h1,cw x hx y ys adj,h2,cv x hx y ys adj]
  have hs := sum_le_sum fun x hx => sum_le_sum (localCost x hx)
  simp_rw [← mul_sum] at hs
  have h := gg.symbol_pairs dist sub
  have half : a.card ≤ 2*(a.card-1) := by omega
  have hn := (Nat.mul_le_mul_right ((g.cutoff+1)*g.q)
    (Nat.mul_le_mul_left a.card half))
  have hb : a.card*a.card*((g.cutoff+1)*g.q) ≤
      2 * (∑ x ∈ s, ∑ y ∈ d.near x s, (d.differentAt a x y).card) := by
    nlinarith only [hn,h]
  have hb' : (a.card:ℝ)*a.card*((((g.cutoff+1 : ℕ):ℝ))*g.q) ≤
      2 * (∑ x ∈ s, ∑ y ∈ d.near x s, ((d.differentAt a x y).card:ℝ)) := by
    exact_mod_cast hb
  have hp : 0 < (a.card:ℝ) := Nat.cast_pos.mpr (by omega)
  apply le_of_mul_le_mul_left _ hp
  unfold edgeInfo
  linarith only [hb',hs]

theorem Geometry.rich (gg : d.Geometry b g) (mix : d.Mixing b g)
    (sz : s.card ≤ b.cap) (short : ∀ x ∈ s, (l x).card < b.H)
    (dist : ∀ x ∈ s, d.spread s l g.q x) :
    Info.Rich s atWord b.K mix.gain (d.answers s l) := by
  intro a sub ha hk
  have hm := mix.mix s atWord a ha hk (report_range short sub)
  have he := gg.edge_bound dist sub ha
  have hd : 0 < (g.degree:ℝ) := by
    have := gg.rpos
    have := gg.qpos
    unfold Scale.degree
    positivity
  have lim : (g.degree:ℝ) * (s.card*((s.card:ℝ)*mix.gain)) + mix.error ≤
      g.degree * (b.cap*((b.cap:ℝ)*mix.gain)) + mix.error := by
    have := mix.gainPos
    gcongr
  apply le_of_mul_le_mul_left _ hd
  have h1 := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) g.half)
  have h2 := mul_le_mul_of_nonneg_right (lim.trans mix.room)
    (Nat.cast_nonneg (α := ℝ) a.card)
  linarith only [hm,h1,h2]

theorem Geometry.packing (gg : d.Geometry b g) (mix : d.Mixing b g)
    (sz : s.card ≤ b.cap) (short : ∀ x ∈ s, (l x).card < b.H)
    (dist : ∀ x ∈ s, d.spread s l g.q x) :
    (d.answers s l).card < b.K := by
  by_cases h : s.Nonempty
  · exact Info.packing h mix.address mix.gainPos
      (report_range short (Subset.refl (d.answers s l)))
      (gg.rich mix sz short dist) g.rounds mix.time mix.rounds mix.count
  · have one : (d.answers s l).card ≤ 1 := by
      apply card_le_one.mpr
      intro u hu v hv
      by_contra ne
      exact h ((different hu hv ne).mono (filter_subset ..))
    have hk := mix.count
    have pos := pow_pos mix.address g.rounds
    omega

/-- Finite Lemma 10, including an explicit bound on the number of
objects unavailable or not distinguished by contacts with the seed. -/
theorem lemma10 (gg : d.Geometry b g) (mix : d.Mixing b g) : d.SeedProperty b := by
  intro a l loss short valid
  obtain ⟨s,hs,sz,dist,miss⟩ := gg.separated_seed loss short valid
  exact ⟨s,hs,sz,gg.packing mix sz (fun x hx => short x (hs hx)) dist,miss⟩

end
end DT.Scheme
