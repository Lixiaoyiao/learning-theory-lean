import DT.Layout
import DT.Lists

/-! The dimension lower bound is a counting theorem for all layouts,
including irregular bucket sizes. -/
namespace DT.Layout
open Finset
open scoped Classical
variable {p : Sizes} {d : Scheme p} (u : Layout d)

def ordered : u.Bit × Bool → (p.Player × p.Player) × p.Pos
  | (.inl (a,i,_),_) => ((a,a),i)
  | (.inr (q,i),true) => (q.val,i)
  | (.inr (q,i),false) => ((q.val.2,q.val.1),i)

theorem ordered_exists (a b : p.Player) (i : p.Pos) (h : u.bucket a.1 = u.bucket b.1) :
    ∃ z, u.ordered z = ((a,b),i) := by
  rcases lt_trichotomy (rank a) (rank b) with lt|eq|gt
  · exact ⟨(u.game ⟨(a,b),lt,h⟩ i,true),rfl⟩
  · have he := rank_inj eq
    subst b
    exact ⟨(u.register a i u.flag,true),rfl⟩
  · exact ⟨(u.game ⟨(b,a),gt,h.symm⟩ i,false),rfl⟩

theorem group_sum :
    (∑ b, (u.group b).card) = 3*p.objects*p.alphabet := by
  unfold group
  rw [fiber_card_sum]
  simp only [card_univ,Sizes.Player,Sizes.Copy,Sizes.Obj,Sizes.Sym,Fintype.card_prod,Fintype.card_fin]
  ring

theorem ordered_pairs :
    (∑ b, (u.group b).card^2)*p.positions ≤ Fintype.card u.Bit * 2 := by
  let g := fun b => u.group b ×ˢ u.group b
  let s := univ.biUnion g
  have dis : (↑(univ : Finset (Fin u.G)) : Set (Fin u.G)).PairwiseDisjoint g := by
    intro x _ y _ ne
    apply disjoint_left.mpr
    intro z hx hy
    exact ne ((mem_filter.mp (mem_product.mp hx).1).2.symm.trans
      (mem_filter.mp (mem_product.mp hy).1).2)
  have eq : s.card = ∑ b, (u.group b).card^2 := by
    unfold s
    rw [card_biUnion dis]
    simp only [g,card_product,pow_two]
  have hb : (s ×ˢ (univ : Finset p.Pos)).card ≤ (univ : Finset (u.Bit × Bool)).card := by
    apply card_le_card_of_surjOn u.ordered
    rintro ⟨⟨a,b⟩,i⟩ hx
    obtain ⟨k,_,hg⟩ := mem_biUnion.mp (mem_product.mp hx).1
    obtain ⟨ak,bk⟩ := mem_product.mp hg
    obtain ⟨z,hz⟩ := u.ordered_exists a b i ((mem_filter.mp ak).2.trans
      (mem_filter.mp bk).2.symm)
    exact ⟨z,mem_univ _,hz⟩
  rw [card_product,eq,card_univ,Fintype.card_fin,card_univ,Fintype.card_prod,Fintype.card_bool] at hb
  exact hb

theorem dimension_lower (hg : u.G*p.alphabet^2 ≤ 6*p.objects) :
    3*p.P*p.alphabet^4 ≤ 4 * Fintype.card u.Bit := by
  let R := p.alphabet
  have pt (k : ℕ) : 4*k*R^3 ≤ 4*k^2+R^6 := by
    exact_mod_cast (show 4*(k:ℤ)*(R:ℤ)^3 ≤ 4*(k:ℤ)^2+(R:ℤ)^6 by
      nlinarith [sq_nonneg (2*(k:ℤ)-(R:ℤ)^3)])
  have sum := sum_le_sum (s := univ) (fun b _ => pt (u.group b).card)
  rw [← sum_mul,← mul_sum,group_sum,sum_add_distrib,← mul_sum,sum_const,
    nsmul_eq_mul,Nat.cast_id,card_univ,Fintype.card_fin] at sum
  unfold R at sum
  have lb : 3*p.objects*p.alphabet^4 ≤ 2*∑ b, (u.group b).card^2 := by
    nlinarith only [sum,Nat.mul_le_mul_right (p.alphabet^4) hg]
  unfold Sizes.P
  nlinarith only [u.ordered_pairs,Nat.mul_le_mul_right p.positions lb]

end DT.Layout
