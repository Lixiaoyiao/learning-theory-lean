import A4CHAdditiveCutCompactness
import A4CHNamedCutAlgebra

/-! Check a finite system of guarded constraints using any actual named
cut assignment, including only the target payoff tests present in it. -/

open A4BooleanReal Lattice
open scoped Flypitch bSet Classical

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]
variable {I J : Type*}

/-- The cut-level condition sufficient for one guarded threshold test. -/
def GuardedCutTest.holds (s : GuardedCutSpec I J B) (G : B) (C : I → bSet B) :
    GuardedCutTest I J → Prop
  | .basic (.low i _ _) => G ≤ checkedCut 0 ⊆ᴮ C i
  | .basic (.high i _ _) => G ≤ C i ⊆ᴮ checkedCut 1
  | .basic (.mono ..) => True
  | .basic (.compare i j _ _) => G ⊓ s.compareAt i j ≤ C i ⊆ᴮ C j
  | .basic (.addLow i j k _ _ _ _ _) => G ⊓ s.addAt i j k ≤ addCut (C i) (C j) =ᴮ C k
  | .basic (.addHigh i j k _ _ _ _ _) => G ⊓ s.addAt i j k ≤ addCut (C i) (C j) =ᴮ C k
  | .sumBelow i j k _ _ _ _ => G ⊓ s.addBelowAt i j k ≤ addCut (C i) (C j) ⊆ᴮ C k
  | .fixed j _ => G ⊓ s.fixedAt j ≤ C (s.fixedCoordinate j) =ᴮ s.fixedValue j

def actualCutBits (C : I → bSet B) (i : I × ℚ) : B :=
  rationalTag i.2 ∈ᴮ C i.1

private theorem le_bit_imp {G a b : B} (h : G ⊓ a ≤ b) : G ≤ aᶜ ⊔ b :=
  (le_himp_iff.mpr h).trans_eq (himp_eq.trans (sup_comm ..))

private theorem below_addCut_of_strict_witness {Γ : B} (C D : bSet B) (p q r : ℚ) (h : r < p+q) :
    Γ ⊓ ((rationalTag p ∈ᴮ C) ⊓ (rationalTag q ∈ᴮ D)) ≤ rationalTag r ∈ᴮ addCut C D := by
  rw [addCut_mem]
  exact le_iSup_of_le (⟨(p,q),h⟩ : {ab : ℚ × ℚ // r < ab.1 + ab.2}) inf_le_right

private theorem above_addCut_of_strict_upper {Γ : B} {C D : bSet B}
    (hC : Γ ≤ C ∈ᴮ roundedCutCarrier B) (hD : Γ ≤ D ∈ᴮ roundedCutCarrier B)
    (p q r : ℚ) (h : p+q < r) :
    Γ ⊓ ((rationalTag p ∈ᴮ C)ᶜ ⊓ (rationalTag q ∈ᴮ D)ᶜ) ≤ (rationalTag r ∈ᴮ addCut C D)ᶜ := by
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff_inf_le.mpr
  rw [addCut_mem,inf_iSup_eq']
  apply iSup_le
  intro ab
  let Δ := (Γ ⊓ ((rationalTag p ∈ᴮ C)ᶜ ⊓ (rationalTag q ∈ᴮ D)ᶜ)) ⊓
    ((rationalTag ab.val.1 ∈ᴮ C) ⊓ (rationalTag ab.val.2 ∈ᴮ D))
  change Δ ≤ ⊥
  have hex : p < ab.val.1 ∨ q < ab.val.2 := by
    by_contra! hb
    exact (not_le_of_gt (h.trans ab.property)) (add_le_add hb.1 hb.2)
  rcases hex with hP | hQ
  · have hP' : Δ ≤ rationalTag p ∈ᴮ C := (le_inf (inf_le_left.trans inf_le_left)
      (inf_le_right.trans inf_le_left)).trans (cut_down hC hP)
    exact (le_inf hP' (inf_le_left.trans (inf_le_right.trans inf_le_left))).trans inf_compl_eq_bot.le
  · have hQ' : Δ ≤ rationalTag q ∈ᴮ D := (le_inf (inf_le_left.trans inf_le_left)
      (inf_le_right.trans inf_le_right)).trans (cut_down hD hQ)
    exact (le_inf hQ' (inf_le_left.trans (inf_le_right.trans inf_le_right))).trans inf_compl_eq_bot.le

set_option maxHeartbeats 1400000 in
theorem guardedCutTest_sound (s : GuardedCutSpec I J B) (t : GuardedCutTest I J) {G : B}
    (C : I → bSet B) (hType : ∀ i, G ≤ C i ∈ᴮ roundedCutCarrier B) (h : t.holds s G C) :
    G ≤ (t.constraint s).value (actualCutBits C) := by
  have hEnough : G ⊓ t.guard s ≤ (t.raw s).value (actualCutBits C) := by
    cases t with
    | basic t =>
      cases t with
      | low i q hq =>
        change G ≤ checkedCut 0 ⊆ᴮ C i at h
        have hq' : (⊤ : B) ≤ rationalTag q ∈ᴮ checkedCut 0 := by rw [checkedCut_mem,if_pos hq]
        simp only [GuardedCutTest.guard,GuardedCutTest.raw,BoundedCutTest.constraint,actualCutBits,inf_top_eq]
        exact bSet.mem_of_mem_subset h (le_top.trans hq')
      | high i q hq =>
        change G ≤ C i ⊆ᴮ checkedCut 1 at h
        simp only [GuardedCutTest.guard,GuardedCutTest.raw,BoundedCutTest.constraint,actualCutBits,inf_top_eq]
        apply le_compl_iff_disjoint_right.mpr
        apply disjoint_iff_inf_le.mpr
        exact (bSet.mem_of_mem_subset (inf_le_left.trans h) inf_le_right).trans_eq
          ((checkedCut_mem (B := B) 1 q).trans (if_neg (not_lt_of_ge hq.le)))
      | mono i p q hpq =>
        simp only [GuardedCutTest.guard,GuardedCutTest.raw,BoundedCutTest.constraint,actualCutBits,inf_top_eq]
        exact le_bit_imp (cut_down (hType i) hpq)
      | compare i j q _ =>
        change G ⊓ s.compareAt i j ≤ C i ⊆ᴮ C j at h
        simp only [GuardedCutTest.guard,GuardedCutTest.raw,BoundedCutTest.constraint,actualCutBits]
        exact le_bit_imp (bSet.mem_of_mem_subset (inf_le_left.trans h) inf_le_right)
      | addLow i j k p q r _ hr =>
        change G ⊓ s.addAt i j k ≤ addCut (C i) (C j) =ᴮ C k at h
        simp only [GuardedCutTest.guard,GuardedCutTest.raw,BoundedCutTest.constraint,actualCutBits]
        apply le_bit_imp
        exact bSet.mem_congr bSet.bv_refl (inf_le_left.trans h) (below_addCut_of_strict_witness _ _ _ _ _ hr)
      | addHigh i j k p q r _ hr =>
        change G ⊓ s.addAt i j k ≤ addCut (C i) (C j) =ᴮ C k at h
        simp only [GuardedCutTest.guard,GuardedCutTest.raw,BoundedCutTest.constraint,actualCutBits]
        apply le_bit_imp
        let Δ := (G ⊓ s.addAt i j k) ⊓ ((rationalTag p ∈ᴮ C i)ᶜ ⊓ (rationalTag q ∈ᴮ C j)ᶜ)
        change Δ ≤ (rationalTag r ∈ᴮ C k)ᶜ
        have hG : Δ ≤ G := inf_le_left.trans inf_le_left
        have hn : Δ ≤ (rationalTag r ∈ᴮ addCut (C i) (C j))ᶜ :=
          (le_inf hG inf_le_right).trans (above_addCut_of_strict_upper (hType i) (hType j) p q r hr)
        apply le_compl_iff_disjoint_right.mpr
        apply disjoint_iff_inf_le.mpr
        have hx : Δ ⊓ (rationalTag r ∈ᴮ C k) ≤ rationalTag r ∈ᴮ addCut (C i) (C j) :=
          bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans (inf_le_left.trans h))) inf_le_right
        exact (le_inf hx (inf_le_left.trans hn)).trans inf_compl_eq_bot.le
    | sumBelow i j k p q r hr =>
      change G ⊓ s.addBelowAt i j k ≤ addCut (C i) (C j) ⊆ᴮ C k at h
      simp only [GuardedCutTest.guard,GuardedCutTest.raw,BoundedCutTest.constraint,actualCutBits]
      apply le_bit_imp
      exact bSet.mem_of_mem_subset (inf_le_left.trans h) (below_addCut_of_strict_witness _ _ _ _ _ hr)
    | fixed j q =>
      change G ⊓ s.fixedAt j ≤ C (s.fixedCoordinate j) =ᴮ s.fixedValue j at h
      simp only [GuardedCutTest.guard,GuardedCutTest.raw,fixedCutConstraint,actualCutBits]
      apply le_bihimp_iff.mpr
      exact ⟨bSet.mem_congr bSet.bv_refl (inf_le_left.trans h) inf_le_right,
        bSet.mem_congr bSet.bv_refl (bSet.bv_symm (inf_le_left.trans h)) inf_le_right⟩
  exact le_bit_imp hEnough

#print axioms guardedCutTest_sound

end A4CH
