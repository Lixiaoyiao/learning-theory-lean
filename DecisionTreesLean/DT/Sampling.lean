import DT.Base

/-! Counting over the finite set of all r-colourings. Selecting a single
colour samples each vertex with probability 1/r. Pairwise second moments
suffice in the parameter range of the reduction. -/
namespace DT.Sample
open Finset
variable {A : Type} [DecidableEq A] [Fintype A] {r : ℕ}
abbrev Draw (A : Type) (r : ℕ) := A → Fin r
abbrev N (A : Type) [DecidableEq A] [Fintype A] (r : ℕ) := Fintype.card (Draw A r)

def change (x : A) (a b : Fin r) : Equiv.Perm (Draw A r) where
  toFun ω i := if i = x then Equiv.swap a b (ω i) else ω i
  invFun ω i := if i = x then Equiv.swap a b (ω i) else ω i
  left_inv ω := by funext i; by_cases hi : i = x <;> simp [hi]
  right_inv ω := by funext i; by_cases hi : i = x <;> simp [hi]

variable (z : Fin r)

theorem unbiased (x : A) (w : Draw A r → ℕ)
    (ind : ∀ a b : Draw A r, (∀ y, y ≠ x → a y = b y) → w a = w b) :
    r * (∑ ω : Draw A r, if ω x = z then w ω else 0) = ∑ ω, w ω := by
  have eq (i : Fin r) :
      (∑ ω : Draw A r, if ω x = i then w ω else 0) =
      ∑ ω : Draw A r, if ω x = z then w ω else 0 := by
    apply Fintype.sum_equiv (change x i z)
    intro ω
    have same : w ω = w (change x i z ω) :=
      ind _ _ fun y hy => by simp [change,hy]
    have iff : (change x i z ω) x = z ↔ ω x = i := by
      change (if x = x then Equiv.swap i z (ω x) else ω x) = z ↔ _
      rw [if_pos rfl]
      exact ⟨fun h => (Equiv.swap i z).injective
        (h.trans (Equiv.swap_apply_left i z).symm),fun h => h ▸ Equiv.swap_apply_left i z⟩
    simp only [iff,same]
  have h := sum_fiberwise (univ : Finset (Draw A r)) (fun ω => ω x) w
  simp_rw [sum_filter,eq] at h
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,Fintype.card_fin] using h

def pick (s : Finset A) (ω : Draw A r) := s.filter fun x => ω x = z

theorem first (s : Finset A) :
    r * (∑ ω : Draw A r, (pick z s ω).card) = s.card * N A r := by
  simp only [pick,card_filter]
  rw [sum_comm,mul_sum]
  have h (i : A) := unbiased z i (fun _ => 1) (fun _ _ _ => rfl)
  simp_rw [h]
  simp [N]

theorem second (s : Finset A) :
    r^2 * (∑ ω : Draw A r, (pick z s ω).card^2) ≤
      s.card^2 * N A r + r*s.card * N A r := by
  let X := fun ω => (pick z s ω).card
  have eq (ω : Draw A r) : (pick z s ω).card^2 =
      ∑ i ∈ s, if ω i = z then X ω else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,pow_two]
    rfl
  have val (i : A) :
      r^2 * (∑ ω : Draw A r, if ω i = z then X ω else 0) ≤
      s.card * N A r + r * N A r := by
    let w := fun ω => (pick z (s.erase i) ω).card + 1
    have ind (a b : Draw A r) (h : ∀ y, y ≠ i → a y = b y) : w a = w b := by
      have hh : pick z (s.erase i) a = pick z (s.erase i) b :=
        filter_congr fun y hy => by rw [h y (mem_erase.mp hy).1]
      unfold w; rw [hh]
    have le (ω : Draw A r) : X ω ≤ w ω := by
      have sub : pick z s ω ⊆ insert i (pick z (s.erase i) ω) := by
        intro y hy
        obtain ⟨ys,yz⟩ := mem_filter.mp hy
        by_cases hi : y = i
        · exact mem_insert.mpr (Or.inl hi)
        · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨hi,ys⟩,yz⟩)
      exact (card_le_card sub).trans (card_insert_le ..)
    have hle : (∑ ω : Draw A r, if ω i = z then X ω else 0) ≤
        ∑ ω : Draw A r, if ω i = z then w ω else 0 := by
      apply sum_le_sum
      intro ω _
      split
      · exact le ω
      · exact le_rfl
    apply (Nat.mul_le_mul_left _ hle).trans
    rw [pow_two,mul_assoc,unbiased z i w ind]
    unfold w
    rw [sum_add_distrib,mul_add,first,sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,mul_one]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (card_le_card (erase_subset i s))) _
  simp_rw [eq]
  rw [sum_comm,mul_sum]
  apply (sum_le_sum (s := s) (fun i _ => val i)).trans
  rw [sum_const,nsmul_eq_mul,Nat.cast_id]
  exact le_of_eq (by ring)

/-- Finite lower-tail bound, with denominators cleared. -/
theorem low (s : Finset A) {q : ℕ} (hr : 0 < r) (hq : 0 < q)
    (lo : 3*r*q ≤ s.card) (hi : s.card ≤ 16*r*q) :
    q * #{ω : Draw A r | (pick z s ω).card < 2*q} ≤ 16 * N A r := by
  let X := fun ω => (pick z s ω).card
  have pt (ω : Draw A r) :
      (r*q)^2 * (if X ω < 2*q then 1 else 0) + 2*s.card*r*X ω ≤
      r^2 * (X ω)^2 + s.card^2 := by
    split
    · rename_i h
      have h' := Nat.mul_le_mul_left r h.le
      have gap : r*q + r*X ω ≤ s.card := by nlinarith
      have hsq : 2*(r*q+r*X ω)*s.card ≤ (r*q+r*X ω)^2+s.card^2 := by
        exact_mod_cast (show 2*((r:ℤ)*q+r*X ω)*s.card ≤
          ((r:ℤ)*q+r*X ω)^2+s.card^2 by nlinarith [sq_nonneg ((r:ℤ)*q+r*X ω-s.card)])
      nlinarith only [hsq, Nat.mul_le_mul_left (2*r*q) gap]
    · rw [mul_zero,zero_add]
      exact_mod_cast (show 2*(s.card:ℤ)*r*X ω ≤ (r:ℤ)^2*(X ω:ℤ)^2+(s.card:ℤ)^2 by
        nlinarith [sq_nonneg ((r:ℤ)*X ω-s.card)])
  have hs := sum_le_sum (s := univ) (fun ω _ => pt ω)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
      ← card_filter, sum_const, nsmul_eq_mul, Nat.cast_id, card_univ] at hs
  unfold X at hs
  rw [mul_assoc (2*s.card) r,first] at hs
  have hb := second z s
  have hx := Nat.mul_le_mul_left (r*N A r) hi
  apply Nat.le_of_mul_le_mul_left _ (show 0 < r^2*q by positivity)
  unfold N at *
  nlinarith only [hs,hb,hx]

end DT.Sample
