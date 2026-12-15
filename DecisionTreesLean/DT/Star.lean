import DT.Bellman

/-! A test of the lower end of the layer range. In K₁₀₀,₁₀₀ erase
the 100 edges of one star. The center costs 3600 known-edge reads and
the contraction at t = 1 is false. -/
namespace DT.Star
open Finset

abbrev V := Bool × Fin 100
abbrev E := Fin 100 × Fin 100
def left (e : E) : V := (false,e.1)
def right (e : E) : V := (true,e.2)
def center : V := (false,0)
def row (j : Fin 100) := ({j} : Finset (Fin 100)) ×ˢ (univ : Finset (Fin 100))
def col (j : Fin 100) := (univ : Finset (Fin 100)) ×ˢ ({j} : Finset (Fin 100))

theorem rows (j) : (univ.filter fun e => left e = (false,j) ∨ right e = (false,j)) = row j := by
  ext ⟨a,b⟩; simp [row,left,right, eq_comm]
theorem cols (j) : (univ.filter fun e => left e = (true,j) ∨ right e = (true,j)) = col j := by
  ext ⟨a,b⟩; simp [col,left,right, eq_comm]

def graph : Network V E where
  left := left
  right := right
  sep e := by simp [left,right]
  degree := by
    rintro ⟨b,j⟩
    cases b
    · rw [rows]; simp [row]
    · rw [cols]; simp [col]
  erased := row 0

theorem hard : graph.hard = {center} := by
  ext ⟨b,j⟩
  rw [Network.hard,mem_filter,mem_singleton]
  cases b
  · have eq : graph.star (false,j) = row j := rows j
    rw [eq]
    change (_ ∧ #(row j \ row 0) < 60) ↔ (false,j) = (false,(0:Fin 100))
    by_cases hj : j = 0
    · simp [hj]
    · have ds : Disjoint (row j) (row 0) := by
        apply disjoint_left.mpr
        intro a h1 h2
        simp only [row,mem_product,mem_singleton,mem_univ, and_true] at h1 h2
        exact hj (h1.symm.trans h2)
      rw [sdiff_eq_self_of_disjoint ds]
      simp [hj,row]
  · have eq : graph.star (true,j) = col j := cols j
    have h : (col j \ row 0) = (univ.erase 0 : Finset (Fin 100)) ×ˢ ({j} : Finset (Fin 100)) := by
      ext e; simp only [row,col,mem_product,mem_sdiff,mem_erase,mem_univ,mem_singleton,true_and,and_comm]
    rw [eq]
    change (_ ∧ #(col j \ row 0) < 60) ↔ (true,j) = (false,(0:Fin 100))
    rw [h,card_product,card_erase_of_mem (mem_univ _)]
    simp

theorem sparse : graph.Sparse := by
  intro s hs
  rw [hard] at hs
  have he : graph.inside s = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e h
    have hh := mem_singleton.mp (hs (mem_filter.mp h).2.2)
    exact Bool.noConfusion (congrArg Prod.fst hh)
  rw [he]
  simp

private theorem uniform_price {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (net : Network A B) (sp : net.Sparse) (x : A) (hc : net.star x ⊆ net.erased)
    (ho : ∀ e ∈ net.star x, net.other x e ∉ net.hard) : net.cost sp x = 3600 := by
  obtain ⟨s,hs,hv⟩ := net.opt_option sp x
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hs
  have toll (e) (he : e ∈ s) : net.toll sp x e = 60 := by
    rw [Network.toll,if_pos (hc (sub he))]
    obtain ⟨_,hp⟩ := net.cost_spec sp (net.other x e)
    exact le_antisymm (net.cost_easy sp (ho e (sub he))) hp.lower
  change (∑ e ∈ s, net.toll sp x e) = _ at hv
  rw [← hv,sum_const_nat toll,sz]

private theorem star_erased : graph.star center ⊆ graph.erased :=
  (show graph.star center = row 0 from rows 0).subset

private theorem other_ne {A B : Type} [Fintype B] [DecidableEq A]
    (net : Network A B) (x : A) (e : B) : net.other x e ≠ x := by
  unfold Network.other
  split
  · rename_i h; rw [← h]; exact (net.sep e).symm
  · assumption

private theorem other_easy (e : E) :
    graph.other center e ∉ graph.hard := by
  rw [hard,mem_singleton]
  exact other_ne graph center e

theorem price : graph.cost sparse center = 3600 :=
  uniform_price graph sparse center star_erased (fun e _ => other_easy e)

theorem phi_eq (t : ℕ) : graph.phi sparse t = 3600-t := by
  rw [Network.phi,hard,sum_singleton,price]

theorem small_threshold_fails :
    61 * graph.phi sparse 1 < 80 * graph.phi sparse 60 := by
  rw [phi_eq,phi_eq]
  decide

theorem at_threshold : 79 * graph.phi sparse 3600 ≤ 60 * graph.phi sparse 60 :=
  by rw [phi_eq,phi_eq]; decide

end DT.Star
