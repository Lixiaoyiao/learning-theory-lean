import Juntas.Wrapped
import Juntas.Coordinate
import Juntas.MatrixRows

/-! Repeated convolution for the correct sample-amplification guess. -/
noncomputable section
open Real Finset
theorem Juntas.Discrete.ext_aux {X : Type} {μ ν : Juntas.Discrete X} (h : ∀ i, μ.w i = ν.w i) :
    μ = ν := by
  cases μ; cases ν; congr 1
  exact funext h

namespace Juntas.Gaussian
variable {U V : ℝ} (hu : 0 < U) (hv : 0 < V) {q : ℕ} [NeZero q]

theorem scaled_coset {a : ℤ} (ha : a ≠ 0) :
    coset (show 0 < (a:ℝ)^2 * U by positivity) ha 0 = D hu := by
  have he (i : ℤ) : raw ((a:ℝ)^2 * U) (location a 0 i) = raw U i := by
    unfold raw location
    push_cast
    congr 1
    have hh : (a:ℝ) ≠ 0 := by exact_mod_cast ha
    field_simp
    ring
  have hz : partition ((a:ℝ)^2 * U) a 0 = Z U := by
    unfold partition
    simp_rw [he]
    simp [Z,partition,location]
  have h₀ : ∀ i, (coset (show 0 < (a:ℝ)^2 * U by positivity) ha 0).w i = (D hu).w i := by
    intro i
    rw [D_w]
    simp only [coset,he,hz]
  exact Discrete.ext_aux h₀

theorem scaled_test (a : ℤ) (hU : 2 ≤ U) (haV : (a:ℝ)^2*U ≤ V)
    {g : ZMod q → ℝ} (hg : Test g) :
    |(wrap hu q).mean (fun x => (wrap hv q).mean (fun y => g ((a:ZMod q)*x+y))) -
      (wrap (show 0 < (a:ℝ)^2*U + V by positivity) q).mean g| ≤
      6*exp (-π*(U/2)) := by
  by_cases ha : a = 0
  · subst a
    have hh : wrap (show 0 < ((0:ℤ):ℝ)^2*U+V by positivity) q = wrap hv q := by
      congr 1
      simp
    rw [hh]
    simp only [Int.cast_zero,zero_mul,zero_add,Law.mean_const,sub_self,abs_zero]
    positivity
  have hz : 0 < (a:ℝ)^2*U := by positivity
  have he : U/2 ≤ effective ((a:ℝ)^2*U) V a := by
    unfold effective
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left haV hz.le]
  have ht := convolution_test hz hv ha 0 (by linarith)
    (g := fun x => g (x:ZMod q)) (fun x => hg _)
  rw [scaled_coset hu ha] at ht
  simp only [wrap,Discrete.mean_project,Function.comp_def]
  simp only [location,add_zero,Int.cast_add,Int.cast_mul] at ht
  refine ht.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  exact mul_le_mul_of_nonpos_left he (neg_nonpos.mpr pi_pos.le)

variable {J : Type} [Fintype J] [DecidableEq J]

def variance (U V : ℝ) (e : J → ℤ) (S : Finset J) :=
  (∑ j ∈ S, (e j:ℝ)^2)*U + V

include hu in
omit [Fintype J] [DecidableEq J] in
theorem variance_ge (e : J → ℤ) (S : Finset J) : V ≤ variance U V e S :=
  le_add_of_nonneg_left (by positivity)

include hu hv in
omit [Fintype J] [DecidableEq J] in
theorem variance_pos (e : J → ℤ) (S : Finset J) : 0 < variance U V e S :=
  hv.trans_le (variance_ge (V := V) hu e S)

def weighted (q : ℕ) [NeZero q] (e : J → ℤ) (S : Finset J) :=
  ((LWE.iidColumns J (wrap hu q)).prodLaw (wrap hv q)).map
    (fun z => (∑ i ∈ S, (e i:ZMod q) * z.1 i) + z.2)

theorem weighted_close (hU : 2 ≤ U) (e : J → ℤ) (h : ∀ i, (e i:ℝ)^2*U ≤ V)
    (S : Finset J) :
    Close (S.card * (6*exp (-π*(U/2)))) (weighted hu hv q e S)
      (wrap (variance_pos hu hv e S) q) := by
  induction S using Finset.induction_on with
  | empty =>
    have hh : wrap (variance_pos hu hv e ∅) q = wrap hv q := by
      congr 1; simp [variance]
    rw [hh]
    intro g _
    simp [weighted,Law.mean_map,Law.mean_prodLaw]
  | insert i S hi ih =>
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    intro g hg
    let μ := wrap hu q
    let f (x y : ZMod q) := g ((e i:ZMod q)*x+y)
    have hf (x) : Test (f x) := fun y => hg _
    have he : (weighted hu hv q e (insert i S)).mean g =
        μ.mean (fun x => (weighted hu hv q e S).mean (f x)) := by
      simp only [weighted,Law.mean_map,Law.mean_prodLaw,LWE.iidColumns]
      rw [Law.resample _ i,Law.mean_comm]
      apply congrArg μ.mean
      funext x
      apply congrArg (Law.piLaw _).mean
      funext z
      apply congrArg (wrap hv q).mean
      funext y
      rw [sum_insert hi,Function.update_self,add_assoc]
      have he' : ∑ j ∈ S, (e j:ZMod q) * Function.update z i x j =
          ∑ j ∈ S, (e j:ZMod q) * z j := by
        apply sum_congr rfl
        intro j hj
        rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
      rw [he']
    rw [he]
    have hσ : wrap (variance_pos hu hv e (insert i S)) q =
        wrap (show 0 < (e i:ℝ)^2*U + variance U V e S from
          add_pos_of_nonneg_of_pos (by positivity) (variance_pos hu hv e S)) q := by
      congr 1
      rw [variance,variance,sum_insert hi,add_mul,add_assoc]
    rw [hσ]
    refine le_trans (abs_sub_le _ (μ.mean fun x =>
      (wrap (variance_pos hu hv e S) q).mean (f x)) _) (add_le_add ?_ ?_)
    · exact μ.mean_abs_diff fun x => ih _ (hf x)
    exact scaled_test hu (variance_pos hu hv e S) _ hU ((h i).trans (variance_ge (V := V) hu e S)) hg

end Juntas.Gaussian
