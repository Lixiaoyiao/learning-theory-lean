import Juntas.Monomials
import Juntas.Retention
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A finite-sample guarantee for *every* consistent fit. Raw sample
counts include the discarded trials. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Juntas

def fitBudget (r d D : ℕ) : ℝ := ((r:ℝ)+1)*2^d*(D*log 2 + log 6)

theorem fit_exponent {r d D m : ℕ} (hm : fitBudget r d D ≤ m) :
    (2:ℝ)^D * exp ((m:ℝ)* -(1/(((r:ℝ)+1)*2^d))) ≤ 1/6 := by
  let t := ((r:ℝ)+1)*2^d
  have ht : 0 < t := by unfold t; positivity
  have he : (D:ℝ)*log 2 + log 6 ≤ m/t :=
    (le_div_iff₀ ht).mpr (by rw [mul_comm]; exact hm)
  have hu : (2:ℝ)^D * 6 ≤ exp (m/t) := by
    have hx := exp_le_exp.mpr he
    rw [exp_add,exp_nat_mul,exp_log (by norm_num),exp_log (by norm_num)] at hx
    exact hx
  change (2:ℝ)^D * exp ((m:ℝ) * -(1/t)) ≤ _
  rw [mul_neg,mul_one_div,exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by norm_num),
    one_mul]
  exact hu

variable {ι : Type} [Fintype ι] [DecidableEq ι] {F G : Family ι}
    {r d m : ℕ}

def fitted (G : Family ι) (c : Coeff ι d) : BoolFn ι :=
  evalPoly c ∘ blank (positions G)

def Matches (G : Family ι) (c : Coeff ι d) (xs : Fin m → Cube ι) (y : Fin m → Bool) :=
  ∀ j, retain G (xs j) → fitted G c (xs j) = y j

def BadFit (F G : Family ι) (d : ℕ) (xs : Fin m → Cube ι) :=
  ∃ c : Coeff ι d, fitted G c ≠ threshold (F \ G) ∧ Matches G c xs (threshold F ∘ xs)

theorem bad_fit_le (h : Valid F) (hg : G ⊆ F) (hr : G.card ≤ r)
    (ho : F.card % 2 = 1) (hd : (F \ G).card ≤ d)
    (hm : fitBudget r d (dimPoly (Fintype.card ι) d) ≤ m) :
    mass (BadFit (m := m) F G d) ≤ 1/6 := by
  let P := fun (xs : Fin m → Cube ι) (c : Coeff ι d) =>
    fitted G c ≠ threshold (F \ G) ∧ Matches G c xs (threshold F ∘ xs)
  let z := 1/(((r:ℝ)+1)*2^d)
  refine le_trans (mass_exists_le P) ?_
  calc
    _ ≤ ∑ _c : Coeff ι d, exp ((m:ℝ) * -z) := by
      apply sum_le_sum
      intro c _
      by_cases hn : fitted G c = threshold (F \ G)
      · simp [P,hn,mass,avg_const,(exp_pos _).le]
      let Q := fun x => retain G x ∧ fitted G c x ≠ threshold F x
      have hl : z ≤ mass Q := reject_probability h hg hr ho hd (degree_poly c) hn
      refine le_trans (mass_mono (Q := fun xs => ∀ j, ¬Q (xs j)) ?_) ?_
      · rintro xs ⟨_,hx⟩ j ⟨h₁,h₂⟩
        exact h₂ (hx j h₁)
      rw [mass_all (fun x => ¬Q x) m,exp_nat_mul]
      apply pow_le_pow_left₀ (mass_nonneg _)
      rw [mass_not]
      linarith [add_one_le_exp (-z)]
    _ = (2:ℝ)^dimPoly (Fintype.card ι) d * exp ((m:ℝ)* -z) := by
      simp only [sum_const,card_univ,Coeff,Cube,Fintype.card_fun,Fintype.card_bool,
        Fintype.card_coe,dim_monomials,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    _ ≤ _ := fit_exponent hm

theorem consistent_exists (h : Valid F) (hg : G ⊆ F)
    (ho : F.card % 2 = 1) (hd : (F \ G).card ≤ d) (xs : Fin m → Cube ι) :
    ∃ c : Coeff ι d, Matches G c xs (threshold F ∘ xs) := by
  obtain ⟨c,hc,_⟩ := poly_complete (degree_threshold (h.sub sdiff_subset) hd)
  refine ⟨c,fun j hj => ?_⟩
  rw [fitted,hc,blank_residual h hg]
  exact (retained_label hg ho hj).symm

end Juntas
