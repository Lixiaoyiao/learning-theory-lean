import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A small-core sunflower bound for families of equally sized supports. -/

namespace LeanPapers.DirectSums

open scoped BigOperators

def DisjointPetals {X : Type} [DecidableEq X]
    (Q : Finset X) (H : Finset (Finset X)) : Prop :=
  (H : Set (Finset X)).Pairwise (fun A B => Disjoint (A \ Q) (B \ Q))

private theorem exists_small_petal_hitting_set {X : Type} [DecidableEq X]
    {S : Finset (Finset X)} {Q : Finset X} {s l : ℕ}
    (hcard : ∀ P ∈ S, P.card = s) (hQ : Q.card < s)
    (hno : ∀ H ⊆ S, DisjointPetals Q H → H.card < l) :
    ∃ U : Finset X, U.card ≤ s*l ∧ ∀ P ∈ S, ∃ x ∈ U, x ∈ P ∧ x ∉ Q := by
  classical
  let families := S.powerset.filter (DisjointPetals Q)
  have hex : families.Nonempty := ⟨∅,by simp [families,DisjointPetals]⟩
  obtain ⟨H,hH,hmax⟩ := Finset.exists_max_image families Finset.card hex
  obtain ⟨hHS,hDisj⟩ := Finset.mem_filter.mp hH
  have hsub := Finset.mem_powerset.mp hHS
  have hsmall := hno H hsub hDisj
  let U := H.biUnion (fun P => P \ Q)
  refine ⟨U,?_,?_⟩
  · calc
      U.card ≤ ∑ P ∈ H, (P \ Q).card := Finset.card_biUnion_le
      _ ≤ ∑ _P ∈ H, s :=
        Finset.sum_le_sum (fun P hP =>
          (Finset.card_le_card Finset.sdiff_subset).trans_eq (hcard P (hsub hP)))
      _ ≤ s*l := by
        rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
        exact Nat.mul_le_mul_left s hsmall.le
  · intro P hP
    by_contra! hn
    have hdis (A : Finset X) (hA : A ∈ H) : Disjoint (P \ Q) (A \ Q) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      obtain ⟨hxP,hxQ⟩ := Finset.mem_sdiff.mp hx
      exact hxQ (hn x (Finset.mem_biUnion.mpr ⟨A,hA,hy⟩) hxP)
    have hnH : P ∉ H := by
      intro hPH
      have hs : P \ Q = ∅ := disjoint_self.mp (hdis P hPH)
      have hk : P ⊆ Q := Finset.sdiff_eq_empty_iff_subset.mp hs
      exact (not_le_of_gt hQ) ((hcard _ hP).symm ▸ Finset.card_le_card hk)
    have hinsert : insert P H ∈ families := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hP hsub),?_⟩
      intro A hA B hB hAB
      have hAm : A ∈ insert P H := hA
      have hBm : B ∈ insert P H := hB
      by_cases hAP : A = P
      · subst A
        exact hdis B ((Finset.mem_insert.mp hBm).resolve_left hAB.symm)
      · have hAH := (Finset.mem_insert.mp hAm).resolve_left hAP
        by_cases hBP : B = P
        · subst B
          exact (hdis A hAH).symm
        · exact hDisj hAH ((Finset.mem_insert.mp hBm).resolve_left hBP) hAB
    have hh := hmax (insert P H) hinsert
    rw [Finset.card_insert_of_notMem hnH] at hh
    omega

/-- If a uniform family has no sunflower of l petals with core of
size less than e, its size is bounded by a constant times the
ambient size to the power s-e. -/
theorem card_le_of_no_small_core_sunflower {X : Type} [Fintype X] [DecidableEq X]
    (family : Finset (Finset X)) {s e l : ℕ} (hes : e ≤ s)
    (hcard : ∀ P ∈ family, P.card = s)
    (hno : ∀ Q : Finset X, Q.card < e → ∀ H ⊆ family,
      (∀ P ∈ H, Q ⊆ P) → DisjointPetals Q H → H.card < l) :
    family.card ≤ (s*l)^e * (Fintype.card X)^(s-e) := by
  classical
  have bound (n : ℕ) : ∀ Q : Finset X, Q.card+n = e →
      ∀ S ⊆ family, (∀ P ∈ S, Q ⊆ P) →
        S.card ≤ (s*l)^n * (Fintype.card X)^(s-e) := by
    induction n with
    | zero =>
      intro Q hQ S hS hsub
      have hQe : Q.card = e := by simpa using hQ
      have hbase : S.card ≤ ((Finset.univ : Finset X).powersetCard (s-e)).card := by
        apply Finset.card_le_card_of_injOn (fun P => P \ Q)
        · intro P hP
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by
            rw [Finset.card_sdiff_of_subset (hsub P hP),hQe,hcard P (hS hP)]⟩
        · intro P hP R hR he
          have h1 : (P \ Q) ∪ Q = P := Finset.sdiff_union_of_subset (hsub P hP)
          have h2 : (R \ Q) ∪ Q = R := Finset.sdiff_union_of_subset (hsub R hR)
          exact h1.symm.trans ((congrArg (fun S : Finset X => S ∪ Q) he).trans h2)
      rw [Finset.card_powersetCard,Finset.card_univ] at hbase
      simpa using hbase.trans (Nat.choose_le_pow _ _)
    | succ n ih =>
      intro Q hQ S hS hsub
      have hlt : Q.card < e := by omega
      obtain ⟨U,hU,hHit⟩ := exists_small_petal_hitting_set
        (fun P hP => hcard P (hS hP)) (hlt.trans_le hes)
        (fun H hHS hd => hno Q hlt H (hHS.trans hS) (fun P hP => hsub P (hHS hP)) hd)
      let child (x : X) := S.filter (fun P => x ∈ P ∧ x ∉ Q)
      have hCover : S ⊆ U.biUnion child := by
        intro P hP
        obtain ⟨x,hx,hxP,hxQ⟩ := hHit P hP
        exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨hP,hxP,hxQ⟩⟩
      have hChild (x : X) : (child x).card ≤ (s*l)^n * (Fintype.card X)^(s-e) := by
        by_cases hx : x ∈ Q
        · simp [child,hx]
        · apply ih (insert x Q)
          · rw [Finset.card_insert_of_notMem hx]
            omega
          · exact (Finset.filter_subset _ _).trans hS
          · intro P hP
            obtain ⟨hPS,hxP,_⟩ := Finset.mem_filter.mp hP
            exact Finset.insert_subset hxP (hsub P hPS)
      calc
        S.card ≤ (U.biUnion child).card := Finset.card_le_card hCover
        _ ≤ ∑ x ∈ U, (child x).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ U, ((s*l)^n * (Fintype.card X)^(s-e)) :=
          Finset.sum_le_sum (fun x _ => hChild x)
        _ ≤ (s*l)^(n+1) * (Fintype.card X)^(s-e) := by
          rw [Finset.sum_const,nsmul_eq_mul,pow_succ',mul_assoc]
          exact Nat.mul_le_mul_right _ hU
  exact bound e ∅ (by simp) family (Finset.Subset.refl _) (fun _ _ => Finset.empty_subset _)

end LeanPapers.DirectSums
