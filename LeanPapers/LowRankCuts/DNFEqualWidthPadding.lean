import LeanPapers.LowRankCuts.ReadDNF

/-! Equal-width padding and a common activation gate for Proposition F.1. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical

noncomputable section

abbrev PaddedVariable (I : Type*) (w k : ℕ) := I ⊕ (Fin w ⊕ Fin k)

def padInput {I : Type*} {w k : ℕ} (x : Cube I) (y : Cube (Fin w)) (z : Cube (Fin k)) :
    Cube (PaddedVariable I w k) := Sum.elim x (Sum.elim y z)

def allGate {k : ℕ} (z : Cube (Fin k)) : Prop := ∀ j, z j = true

def padTerm {I : Type*} {w k : ℕ} (c : Conjunction I)
    (extra : Cube (Fin (w-c.support.card))) : Conjunction (PaddedVariable I w k) where
  support := c.support.disjSum
    ((Finset.univ.map (Fin.castLEEmb (Nat.sub_le w c.support.card))).disjSum
      (Finset.univ : Finset (Fin k)))
  value := Sum.elim c.value (Sum.elim (fun j => if h : j.val < w-c.support.card then
    extra ⟨j.val,h⟩ else false) (fun _ => true))

theorem padTerm_width {I : Type*} {w k : ℕ} (c : Conjunction I)
    (h : c.support.card ≤ w) (extra : Cube (Fin (w-c.support.card))) :
    (padTerm (k := k) c extra).support.card = w+k := by
  simp only [padTerm,Finset.card_disjSum,Finset.card_map,Finset.card_univ,Fintype.card_fin]
  omega

theorem padTerm_holds {I : Type*} {w k : ℕ} (c : Conjunction I)
    (extra : Cube (Fin (w-c.support.card))) (x : Cube I) (y : Cube (Fin w)) (z : Cube (Fin k)) :
    (padTerm c extra).holds (padInput x y z) ↔
      c.holds x ∧ (∀ j : Fin (w-c.support.card), y (Fin.castLEEmb (Nat.sub_le w c.support.card) j) = extra j) ∧
        allGate z := by
  constructor
  · intro hp
    refine ⟨fun i hi => ?_,fun j => ?_,fun j => ?_⟩
    · exact hp (.inl i) (Finset.inl_mem_disjSum.mpr hi)
    · have hm := hp (.inr (.inl (Fin.castLEEmb (Nat.sub_le w c.support.card) j)))
        (Finset.inr_mem_disjSum.mpr (Finset.inl_mem_disjSum.mpr (Finset.mem_map_of_mem _ (Finset.mem_univ j))))
      simpa [padInput,padTerm,Fin.castLEEmb,Fin.castLE,j.isLt] using hm
    · exact hp (.inr (.inr j)) (Finset.inr_mem_disjSum.mpr
        (Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)))
  · rintro ⟨hx,hy,hz⟩ (_ | (_ | _)) hi
    · exact hx _ (Finset.inl_mem_disjSum.mp hi)
    · obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp (Finset.inl_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hi))
      simpa [padInput,padTerm,Fin.castLEEmb,Fin.castLE,j.isLt] using hy j
    · exact hz _

abbrev PadChoices {I J : Type*} (terms : J → Conjunction I) (w : ℕ) :=
  Σ j : J, Cube (Fin (w-(terms j).support.card))

def paddedDNF {I J : Type*} [Fintype J] (terms : J → Conjunction I) (w k : ℕ) :
    PadChoices terms w → Conjunction (PaddedVariable I w k) :=
  fun t => padTerm (terms t.1) t.2

theorem card_padChoices_le {I J : Type*} [Fintype J] (terms : J → Conjunction I) (w : ℕ) :
    Fintype.card (PadChoices terms w) ≤ Fintype.card J * 2^w := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : J, 2^w := Finset.sum_le_sum (fun j _ => by
      simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
      exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
    _ = _ := by simp

/-- Exactly one extension of each active original term survives the auxiliary
assignment, and the common gate controls whether any extension can fire. -/
theorem paddedDNF_eval {I J : Type*} [Fintype J] {w k : ℕ}
    (terms : J → Conjunction I) (x : Cube I) (y : Cube (Fin w)) (z : Cube (Fin k)) :
    dnfSign Finset.univ (fun t => (paddedDNF terms w k t).holds) (padInput x y z) =
      if allGate z then dnfSign Finset.univ (fun j => (terms j).holds) x else -1 := by
  have h : (∃ t : PadChoices terms w, (paddedDNF terms w k t).holds (padInput x y z)) ↔
      allGate z ∧ ∃ j, (terms j).holds x := by
    constructor
    · rintro ⟨⟨j,u⟩,hj⟩
      have h' := (padTerm_holds (terms j) u x y z).mp hj
      exact ⟨h'.2.2,j,h'.1⟩
    · rintro ⟨hz,j,hj⟩
      let u (i : Fin (w-(terms j).support.card)) := y (Fin.castLEEmb (Nat.sub_le _ _) i)
      exact ⟨⟨j,u⟩,(padTerm_holds (terms j) u x y z).mpr ⟨hj,fun _ => rfl,hz⟩⟩
  by_cases hz : allGate z <;> simp [dnfSign,h,hz]

theorem paddedDNF_occupancy {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] {w k : ℕ}
    (terms : J → Conjunction I) (hWidth : ∀ j, (terms j).support.card ≤ w)
    (hSize : Fintype.card J ≤ 2^k) :
    (∑ j : PadChoices terms w, average (indicator ((paddedDNF terms w k j).holds))) ≤ 1 := by
  have h (j : PadChoices terms w) : average (indicator ((paddedDNF terms w k j).holds)) =
      ((2:ℝ)^(w+k))⁻¹ := by
    rw [conjunction_mass,paddedDNF,padTerm_width _ (hWidth j.1)]
  simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity : 0 < (2:ℝ)^(w+k)),one_mul]
  exact_mod_cast (card_padChoices_le terms w).trans (by
    rw [Nat.pow_add,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ hSize)

end

end LeanPapers.LowRankCuts
