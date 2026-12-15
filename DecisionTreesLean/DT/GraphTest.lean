import DT.Seed
import DT.Labels

/-! Bridge from a single directed bipartite mixing test (as in Lemma 9)
to the entropy hypothesis of the seed lemma. Parallel edges are counted by
their multiplicities. A special report, identically zero, is used off the seed. -/
namespace DT
open Finset
open scoped Classical
noncomputable section

private theorem quadrants {O : Type} [DecidableEq O] [Fintype O]
    (L : Finset O) (h : O → O → ℝ) (sym : ∀ x y, h x y = h y x) :
    (∑ x, ∑ y, h x y) =
      (∑ x ∈ L, ∑ y ∈ L, h x y) + (∑ x ∈ Lᶜ, ∑ y ∈ Lᶜ, h x y) +
      2*(∑ x ∈ L, ∑ y ∈ Lᶜ, h x y) := by
  have byY (x) : (∑ y, h x y) = (∑ y ∈ L, h x y) + (∑ y ∈ Lᶜ, h x y) :=
    (sum_add_sum_compl L (h x)).symm
  have cross : (∑ x ∈ Lᶜ, ∑ y ∈ L, h x y) = ∑ x ∈ L, ∑ y ∈ Lᶜ, h x y := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sym _ _
  rw [← sum_add_sum_compl L (fun x => ∑ y, h x y)]
  simp_rw [byY, sum_add_distrib,cross]
  ring

namespace Scheme
variable {p : Sizes} (d : Scheme p)

/-- One-sided form of the label-mixing requirement. With information
measured in nats and no normalizing denominators, the error coefficient
is δ · log(2) · (m')² · Δ for an error of δ bits in the two averages. -/
structure GraphTest (b : Bounds) (g : Scale) where
  left : Finset p.Obj
  size : left.card = g.half
  μ : p.Obj → p.Obj → ℕ
  symm : ∀ x y, μ x y = μ y x
  within : ∀ x y, (x ∈ left ↔ y ∈ left) → μ x y = 0
  contains : ∀ x y, y ∈ d.nbr x → 0 < μ x y
  gain : ℝ
  η : ℝ
  gainPos : 0 < gain
  η0 : 0 ≤ η
  balance : 2 * g.half = p.objects
  address : 0 < b.H
  time : 0 < g.rounds
  rounds : 4 * Real.log b.H ≤ (g.rounds : ℝ)*gain
  count : 4*b.H^g.rounds ≤ b.K
  room : g.degree * ((b.cap : ℝ)*((b.cap : ℝ)*gain)) + 2*η ≤
    (g.half : ℝ)*((g.cutoff+1 : ℕ):ℝ)*g.q/2
  bound : ∀ (a : Finset p.Row) (F : p.Obj → p.Row → Fin (b.H+1)),
    2 ≤ a.card → a.card ≤ b.K →
    (g.half : ℝ) * (∑ x ∈ left, ∑ y ∈ leftᶜ, μ x y * Info.drop a (F x) (F y)) ≤
    g.degree * (∑ x ∈ left, ∑ y ∈ leftᶜ, Info.drop a (F x) (F y)) + η * a.card

variable {d} {b : Bounds} {g : Scale} (h : d.GraphTest b g)

theorem GraphTest.ordered (a : Finset p.Row) (F : p.Obj → p.Row → Fin (b.H+1))
    (lo : 2 ≤ a.card) (hi : a.card ≤ b.K) :
    (g.half : ℝ) * (∑ x, ∑ y, h.μ x y * Info.drop a (F x) (F y)) ≤
      g.degree * (∑ x, ∑ y, Info.drop a (F x) (F y)) + 2*h.η * a.card := by
  let I := fun x y => Info.drop a (F x) (F y)
  let w := fun x y => h.μ x y * I x y
  have sym (x y) : I x y = I y x := Info.drop_symm ..
  have ws (x y) : w x y = w y x := by unfold w; rw [sym x y,h.symm x y]
  have wz (L : Finset p.Obj) (same : ∀ x ∈ L, ∀ y ∈ L, x ∈ h.left ↔ y ∈ h.left) :
      (∑ x ∈ L, ∑ y ∈ L, w x y) = 0 := by
    apply sum_eq_zero
    intro x hx
    exact sum_eq_zero fun y hy => by simp [w,h.within _ _ (same _ hx _ hy)]
  have nn (L : Finset p.Obj) : 0 ≤ ∑ x ∈ L, ∑ y ∈ L, I x y :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      Info.drop_nonneg _ _ _ (card_pos.mp (by omega))
  have dnn (L : Finset p.Obj) :=
    mul_nonneg (Nat.cast_nonneg (α := ℝ) g.degree) (nn L)
  change (g.half:ℝ) * (∑ x, ∑ y, w x y) ≤
    g.degree * (∑ x, ∑ y, I x y) + 2*h.η * a.card
  rw [quadrants h.left w ws, quadrants h.left I sym,
    wz h.left (fun _ hx _ hy => iff_of_true hx hy),
    wz h.leftᶜ (fun _ hx _ hy => iff_of_false (mem_compl.mp hx) (mem_compl.mp hy))]
  have bh : (g.half : ℝ) * (∑ x ∈ h.left, ∑ y ∈ h.leftᶜ, w x y) ≤
      g.degree * (∑ x ∈ h.left, ∑ y ∈ h.leftᶜ, I x y) + h.η * a.card := h.bound a F lo hi
  linarith only [dnn h.left,dnn h.leftᶜ,bh]

def GraphTest.toMixing : d.Mixing b g where
  gain := h.gain
  error := 2*h.η
  gainPos := h.gainPos
  errorNonneg := mul_nonneg (by norm_num) h.η0
  balance := h.balance
  address := h.address
  time := h.time
  rounds := h.rounds
  count := h.count
  room := h.room
  mix := by
    intro s F a lo hi range
    have aux (x) : ∃ f : p.Row → Fin (b.H+1),
        (x ∈ s → Info.SameFibres a (F x) f) ∧ (x ∉ s → f = fun _ => 0) := by
      by_cases hx : x ∈ s
      · obtain ⟨f,hf⟩ := Info.code a (F x) (range _ hx)
        exact ⟨f, fun _ => hf, fun hn => (hn hx).elim⟩
      · exact ⟨fun _ => 0, fun hh => (hx hh).elim, fun _ => rfl⟩
    choose f hf using aux
    have ren (x) (hx : x ∈ s) (y) (hy : y ∈ s) :=
      Info.rename a (F x) (F y) (f x) (f y) ((hf x).1 hx) ((hf y).1 hy)
    let I := fun x y => Info.drop a (f x) (f y)
    have nn (x y) : 0 ≤ I x y := Info.drop_nonneg _ _ _ (card_pos.mp (by omega))
    have nW (x y) : 0 ≤ (h.μ x y : ℝ)*I x y := mul_nonneg (by positivity) (nn x y)
    have eq : Info.total s F a = ∑ x, ∑ y, I x y := by
      unfold Info.total
      calc
        _ = ∑ x ∈ s, ∑ y ∈ s, I x y :=
          sum_congr rfl fun x hx => sum_congr rfl fun y hy => ren _ hx _ hy
        _ = ∑ x ∈ s, ∑ y, I x y := by
          apply sum_congr rfl
          intro x _
          exact sum_subset (subset_univ _) fun y _ hn => by
            unfold I
            rw [Info.drop_symm, (hf y).2 hn,Info.drop_const]
        _ = _ := sum_subset (subset_univ _) fun x _ hn =>
          sum_eq_zero fun y _ => by unfold I; rw [(hf x).2 hn, Info.drop_const]
    have ed : d.edgeInfo s F a ≤ ∑ x, ∑ y, (h.μ x y:ℝ)*I x y := by
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ s)
        (fun x _ _ => sum_nonneg fun y _ => nW x y))
      apply sum_le_sum
      intro x hx
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (d.near x s))
        (fun y _ _ => nW x y))
      apply sum_le_sum
      intro y hy
      have pos := h.contains x y (mem_inter.mp hy).1
      rw [ren x hx y (mem_inter.mp hy).2]
      exact le_mul_of_one_le_left (nn x y) (by exact_mod_cast pos)
    rw [eq]
    exact (mul_le_mul_of_nonneg_left ed (Nat.cast_nonneg _)).trans (h.ordered a f lo hi)

end Scheme
end
end DT
