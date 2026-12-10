import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A quadratic design gives disjoint representatives for prescribed symbols. -/

namespace LeanPapers.DirectSums

open scoped BigOperators Polynomial

noncomputable section

private theorem bounded_intersections_hall {G A : Type} [Fintype G] [DecidableEq A]
    (V : G → Finset A) {q : ℕ} (hq : 2 ≤ q)
    (hSize : ∀ g, (V g).card = q)
    (hInter : ∀ g h, g ≠ h → (V g ∩ V h).card ≤ 2)
    (hCards : 4 * Fintype.card G ≤ q*q) :
    ∃ f : G ↪ A, ∀ g, f g ∈ V g := by
  classical
  suffices hH : ∀ s : Finset G, s.card ≤ (s.biUnion V).card by
    obtain ⟨f,hf,hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' V).mp hH
    exact ⟨⟨f,hf⟩,hmem⟩
  intro s
  let U := s.biUnion V
  let ind (g : G) (x : A) : ℕ := if x ∈ V g then 1 else 0
  let freq (x : A) := ∑ g ∈ s, ind g x
  have ind_sum (g : G) (hg : g ∈ s) : ∑ x ∈ U, ind g x = q := by
    have hSub : V g ⊆ U := Finset.subset_biUnion_of_mem V hg
    rw [show (∑ x ∈ U, ind g x) = (U.filter (fun x => x ∈ V g)).card by
      simp [ind,Finset.card_filter]]
    exact (congrArg Finset.card (by ext x; simp only [Finset.mem_filter]; exact
      ⟨And.right,fun hx => ⟨hSub hx,hx⟩⟩)).trans (hSize g)
  have hFirst : ∑ x ∈ U, freq x = s.card*q := by
    unfold freq
    rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl ind_sum).trans (by simp)
  have inter_sum (g h : G) (hg : g ∈ s) :
      ∑ x ∈ U, ind g x * ind h x = (V g ∩ V h).card := by
    have hSub : V g ⊆ U := Finset.subset_biUnion_of_mem V hg
    have he (x : A) : ind g x*ind h x = if x ∈ (V g ∩ V h) then 1 else 0 := by
      by_cases h₁ : x ∈ V g <;> by_cases h₂ : x ∈ V h <;> simp [ind,h₁,h₂]
    simp_rw [he]
    have hEq : U.filter (fun x => x ∈ (V g ∩ V h)) = (V g ∩ V h) := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨And.right,fun hx => ⟨hSub (Finset.mem_inter.mp hx).1,hx⟩⟩
    simp only [Finset.sum_ite,Finset.sum_const,smul_eq_mul,mul_one,mul_zero,add_zero,hEq]
  have hSecondEq :
      ∑ x ∈ U, freq x * freq x =
        ∑ g ∈ s, ∑ h ∈ s, (V g ∩ V h).card := by
    unfold freq
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g hg
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun h _ => inter_sum g h hg)
  have hSecond : ∑ x ∈ U, freq x * freq x ≤ s.card * (q+2*s.card) := by
    rw [hSecondEq]
    have each (g : G) (hg : g ∈ s) :
        (∑ h ∈ s, (V g ∩ V h).card) ≤ q+2*s.card := by
      calc
        _ ≤ ∑ h ∈ s, (2+if h = g then q else 0) := by
          apply Finset.sum_le_sum
          intro h _
          by_cases hh : h = g
          · simp [hh,hSize]
          · simpa [hh] using hInter g h (Ne.symm hh)
        _ = _ := by
          simp [Finset.sum_add_distrib,hg]
          omega
    exact (Finset.sum_le_sum each).trans_eq (by simp)
  have hqbound : q+2*s.card ≤ q*q := by
    have hsub : s.card ≤ Fintype.card G := s.card_le_univ
    have h₂ : 4*s.card ≤ q*q := (Nat.mul_le_mul_left _ hsub).trans hCards
    have hq₂ : 2*q ≤ q*q := by nlinarith
    omega
  have hcauchy := Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℕ)) freq
  simp only [one_mul,Finset.sum_const,nsmul_eq_mul,mul_one,hFirst,pow_two] at hcauchy
  have hCalc : (s.card*q)*(s.card*q) ≤ U.card*(s.card*(q*q)) :=
    hcauchy.trans (Nat.mul_le_mul_left _
      (hSecond.trans (Nat.mul_le_mul_left _ hqbound)))
  by_cases ht : s.card = 0
  · simp [ht]
  · have hpos : 0 < s.card*(q*q) := Nat.mul_pos (Nat.pos_of_ne_zero ht) (by positivity)
    have he : s.card*(s.card*(q*q)) ≤ U.card*(s.card*(q*q)) := by
      convert hCalc using 1
      ring
    exact Nat.le_of_mul_le_mul_right he hpos

/-- A quadratic array of colors with short intersections of its color fibers. -/
def quadraticColor {K : Type} [Field K] (g a : K × K) : K :=
  a.2 + g.1*a.1^2 + g.2*a.1

private def quadraticFiber {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (g : K × K) (color : K) : Finset (K × K) :=
  Finset.univ.filter (fun a => quadraticColor g a = color)

private theorem quadraticFiber_card {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (g : K × K) (c : K) : (quadraticFiber g c).card = Fintype.card K := by
  let e : K ↪ K × K :=
    ⟨fun x => (x,c - g.1*x^2 - g.2*x), fun _ _ h => congrArg Prod.fst h⟩
  have hE : quadraticFiber g c = Finset.univ.map e := by
    ext a
    simp only [quadraticFiber,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    constructor
    · intro h
      refine ⟨a.1,Prod.ext rfl ?_⟩
      change c - g.1*a.1^2 - g.2*a.1 = a.2
      unfold quadraticColor at h
      linear_combination -h
    · rintro ⟨x,rfl⟩
      change c - g.1*x^2 - g.2*x + g.1*x^2 + g.2*x = c
      ring
  simp [hE]

private theorem quadraticFiber_inter {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {g h : K × K} (hne : g ≠ h) (c d : K) :
    (quadraticFiber g c ∩ quadraticFiber h d).card ≤ 2 := by
  let P : K[X] := Polynomial.C (g.1-h.1)*Polynomial.X^2 +
    Polynomial.C (g.2-h.2)*Polynomial.X + Polynomial.C (d-c)
  have hP : P ≠ 0 := by
    intro hz
    have hc₁ := congrArg (fun Q : K[X] => Q.coeff 2) hz
    have hc₂ := congrArg (fun Q : K[X] => Q.coeff 1) hz
    simp only [P,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C,Polynomial.coeff_zero] at hc₁ hc₂
    norm_num at hc₁ hc₂
    exact hne (Prod.ext (sub_eq_zero.mp hc₁) (sub_eq_zero.mp hc₂))
  have hD : P.natDegree ≤ 2 := by
    unfold P
    apply Polynomial.natDegree_add_le_of_degree_le
    · apply Polynomial.natDegree_add_le_of_degree_le
      · exact (Polynomial.natDegree_mul_le.trans (by simp))
      · exact (Polynomial.natDegree_mul_le.trans (by simp))
    · simp
  let S := (quadraticFiber g c ∩ quadraticFiber h d)
  have hb : S.card ≤ P.roots.toFinset.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro a ha
      have hg := (Finset.mem_filter.mp (Finset.mem_inter.mp ha).1).2
      have hh := (Finset.mem_filter.mp (Finset.mem_inter.mp ha).2).2
      change a.1 ∈ P.roots.toFinset
      simp only [Multiset.mem_toFinset,Polynomial.mem_roots hP,Polynomial.IsRoot,
        P,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
        Polynomial.eval_pow]
      unfold quadraticColor at hg hh
      linear_combination hg-hh
    · intro a ha b hb he
      have hg := (Finset.mem_filter.mp (Finset.mem_inter.mp ha).1).2
      have hh := (Finset.mem_filter.mp (Finset.mem_inter.mp hb).1).2
      unfold quadraticColor at hg hh
      rw [he] at hg
      exact Prod.ext he (by linear_combination hg-hh)
  exact hb.trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' P).trans hD))

/-- If there are at most a quarter as many groups as ordered pairs in the
field, every group can be assigned a different pair in its prescribed
quadratic color fiber. -/
theorem quadratic_color_distinct_representatives {K G : Type} [Field K] [Fintype K]
    [Fintype G] (e : G ↪ K × K) (c : G → K)
    (hG : 4 * Fintype.card G ≤ Fintype.card K * Fintype.card K) :
    ∃ f : G ↪ K × K, ∀ g, quadraticColor (e g) (f g) = c g := by
  classical
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  obtain ⟨f,hf⟩ := bounded_intersections_hall (fun g => quadraticFiber (e g) (c g))
    hq (fun _ => quadraticFiber_card _ _)
    (fun g h hne => quadraticFiber_inter (fun he => hne (e.injective he)) (c g) (c h)) hG
  exact ⟨f,fun g => (Finset.mem_filter.mp (hf g)).2⟩

end

end LeanPapers.DirectSums
