import LeanPapers.DirectSums.Risk.FiniteMinimax
import Mathlib.Data.Real.Archimedean

/-! Rational witnesses for finite zero-sum games with a strict margin.
Both the priors used to separate payoff vectors and the resulting mixed
policy can be checked in a Boolean-valued real model. -/

open LeanPapers.DirectSums.Risk Set
open scoped BigOperators Classical

noncomputable section

namespace A4CH

structure RationalPrior (ι : Type*) [Fintype ι] where
  mass : ι → ℚ
  nonneg : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

namespace RationalPrior

variable {ι : Type*} [Fintype ι]

def law (p : RationalPrior ι) : Law ι where
  mass i := (p.mass i : ℝ)
  mass_nonneg i := by exact_mod_cast p.nonneg i
  sum_mass := by exact_mod_cast p.total

def expect (p : RationalPrior ι) (v : ι → ℚ) : ℚ :=
  ∑ i, p.mass i * v i

theorem cast_expect (p : RationalPrior ι) (v : ι → ℚ) :
    (p.expect v : ℝ) = p.law.expect (fun i => (v i : ℝ)) := by
  simp [expect,law,Law.expect]

theorem expect_const (p : RationalPrior ι) (q : ℚ) : p.expect (fun _ => q) = q := by
  rw [expect,← Finset.sum_mul,p.total,one_mul]

theorem expect_mono (p : RationalPrior ι) {f g : ι → ℚ} (h : ∀ i, f i ≤ g i) :
    p.expect f ≤ p.expect g :=
  Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (p.nonneg i))

/-- One rational law approximates all unit-bounded payoff expectations
at the same time. Normalize rational upper approximations to each mass. -/
theorem exists_expect_close (p : Law ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : RationalPrior ι, ∀ f : ι → ℝ, (∀ i, 0 ≤ f i) → (∀ i, f i ≤ 1) →
      p.expect f ≤ q.law.expect f + ε ∧ q.law.expect f ≤ p.expect f + ε := by
  let δ := ε / ((Fintype.card ι : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδtotal : (Fintype.card ι : ℝ) * δ ≤ ε := by
    calc
      _ ≤ ((Fintype.card ι : ℝ) + 1) * δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le
      _ = _ := by unfold δ; field_simp
  choose b hb hb' using fun i => exists_rat_btwn (lt_add_of_pos_right (p.mass i) hδ)
  have hbn (i : ι) : 0 ≤ b i := by
    exact_mod_cast (p.mass_nonneg i).trans (hb i).le
  let T : ℚ := ∑ i, b i
  have hT : (1 : ℝ) ≤ T := by
    rw [← p.sum_mass]
    push_cast [T]
    exact Finset.sum_le_sum (fun i _ => (hb i).le)
  have hTpos : 0 < T := by
    exact_mod_cast zero_lt_one.trans_le hT
  have hUpper : (T : ℝ) ≤ 1 + ε := by
    push_cast [T]
    calc
      _ ≤ ∑ i : ι, (p.mass i + δ) := Finset.sum_le_sum (fun i _ => (hb' i).le)
      _ = 1 + (Fintype.card ι : ℝ) * δ := by rw [Finset.sum_add_distrib, p.sum_mass]; simp
      _ ≤ _ := add_le_add_right hδtotal _
  let q : RationalPrior ι :=
    ⟨fun i => b i / T, fun i => div_nonneg (hbn i) hTpos.le,
      by simp only [div_eq_mul_inv,← Finset.sum_mul]; exact mul_inv_cancel₀ hTpos.ne'⟩
  refine ⟨q,fun f hf hf₁ => ?_⟩
  have hE : (T : ℝ) * q.law.expect f = ∑ i, (b i : ℝ)*f i := by
    simp only [Law.expect, law, q, Rat.cast_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc,← mul_div_assoc, mul_comm (T : ℝ), mul_div_cancel_right₀ _ (by exact_mod_cast hTpos.ne')]
  have hLo : p.expect f ≤ ∑ i, (b i : ℝ)*f i :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hb i).le (hf i))
  have hHi : ∑ i, (b i : ℝ)*f i ≤ p.expect f + ε := by
    calc
      _ ≤ ∑ i : ι, (p.mass i * f i + δ) := by
        apply Finset.sum_le_sum
        intro i _
        have h := mul_le_mul_of_nonneg_right (hb' i).le (hf i)
        have h' := mul_le_mul_of_nonneg_left (hf₁ i) hδ.le
        nlinarith
      _ = p.expect f + (Fintype.card ι : ℝ) * δ := by simp [Law.expect, Finset.sum_add_distrib]
      _ ≤ _ := add_le_add_right hδtotal _
  rw [← hE] at hLo hHi
  have hP0 := q.law.expect_nonneg f hf
  have hP1 := q.law.expect_le_one f hf₁
  refine ⟨?_,?_⟩
  · have hE' := mul_le_mul_of_nonneg_right hUpper hP0
    have hE'' := mul_le_mul_of_nonneg_left hP1 hε.le
    nlinarith
  · have hE' := mul_le_mul_of_nonneg_right hT hP0
    linarith

end RationalPrior

private theorem convex_mixed_payoff {I P : Type*} [Fintype P] (V : I → P → ℝ) :
    Convex ℝ (Set.range (fun p : Law P => fun i => p.expect (V i))) := by
  rw [convex_iff_add_mem]
  rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ a b ha hb hab
  let mix : Law P :=
    ⟨fun i => a*p.mass i + b*q.mass i,
      fun i => add_nonneg (mul_nonneg ha (p.mass_nonneg i)) (mul_nonneg hb (q.mass_nonneg i)),
      by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,p.sum_mass,q.sum_mass,mul_one,mul_one,hab]⟩
  refine ⟨mix,?_⟩
  funext i
  simp only [mix,Law.expect,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    add_mul,Finset.sum_add_distrib,mul_assoc]

/-- The rational finite-prior condition gives a rational mixture with
uniform payoff at every strictly smaller threshold. -/
theorem finite_rational_mixed_policy {I P : Type*} [Fintype I] [Fintype P] [Nonempty P]
    (V : I → P → ℝ) (hV : ∀ i p, 0 ≤ V i p ∧ V i p ≤ 1)
    {a c : ℝ} (hac : a < c)
    (hPrior : ∀ q : RationalPrior I, ∃ p : P, c ≤ q.law.expect (fun i => V i p)) :
    ∃ p : RationalPrior P, ∀ i, a < p.law.expect (V i) := by
  let t := (a+c)/2
  have ht : a < t ∧ t < c := by dsimp [t]; constructor <;> linarith
  have hMixed : ∃ p : Law P, ∀ i, t < p.expect (V i) := by
    by_contra! hn
    let C := Set.range (fun p : Law P => fun i => p.expect (V i))
    have hNE : C.Nonempty := ⟨_, ⟨Law.point (Classical.choice ‹Nonempty P›),rfl⟩⟩
    have hDis : Disjoint {x : I → ℝ | ∀ i, t < x i} C := by
      rw [Set.disjoint_left]
      rintro x hx ⟨p,rfl⟩
      obtain ⟨i,hi⟩ := hn p
      exact (hx i).not_ge hi
    obtain ⟨π,hπ⟩ := exists_prior_expect_le_of_convex_disjoint C (convex_mixed_payoff V) hNE t hDis
    have he : 0 < (c-t)/2 := by linarith [ht.2]
    obtain ⟨q,hq⟩ := RationalPrior.exists_expect_close π he
    obtain ⟨p,hp⟩ := hPrior q
    have hBasis : (fun i => V i p) ∈ C := ⟨Law.point p,funext (fun i => Law.expect_point p (V i))⟩
    have hSmall := hπ _ hBasis
    have hClose := (hq (fun i => V i p) (fun i => (hV i p).1) (fun i => (hV i p).2)).2
    linarith [ht.2]
  obtain ⟨p,hp⟩ := hMixed
  have he : 0 < (t-a)/2 := by linarith [ht.1]
  obtain ⟨q,hq⟩ := RationalPrior.exists_expect_close p he
  exact ⟨q,fun i => by
    have h := (hq (V i) (fun j => (hV i j).1) (fun j => (hV i j).2)).1
    linarith [hp i,ht.1]⟩

#print axioms RationalPrior.exists_expect_close
#print axioms finite_rational_mixed_policy

end A4CH
