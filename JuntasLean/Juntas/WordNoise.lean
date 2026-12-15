import Juntas.Syndrome
import Juntas.Envelope
import Juntas.Coordinate
import Juntas.Bernoulli

/-! Product envelope and the diagonal estimate for the syndrome channel. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding

variable {K I : Type} [AddCommGroup K] [Fintype K] [DecidableEq K]
  [Fintype I] [DecidableEq I] {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1)
  (c : Codec K)

def cleanNoise := (errors Bits η h₀ h₁).map (capErrors 2)

theorem word_bound {x : Word} (hx : x ≠ zeros _) :
    (cleanNoise h₀ h₁).w x ≤ η := by
  have he : (cleanNoise h₀ h₁).w x ≤ (errors Bits η h₀ h₁).w x := by
    rw [cleanNoise,Law.map_w,← Law.prob_point]
    apply Law.prob_mono
    intro y hy
    unfold capErrors at hy
    split at hy
    · exact hy
    exact (hx hy.symm).elim
  refine he.trans ((errors_point_le h₀ h₁ _).trans ?_)
  have ht := (wt_eq_zero x).not.mpr hx
  simpa using pow_le_pow_of_le_one h₀ h₁ (show 1 ≤ wt x by omega)

def symbolPerm (M : Equiv.Perm Word) := M.trans c.bits.symm
def transformed (M : Equiv.Perm Word) := (cleanNoise h₀ h₁).map (symbolPerm c M)
def majorant (η : ℝ) (x : K) := if x = 0 then 1 else η

omit [Fintype K] [DecidableEq K] in
theorem perm_origin {M : Equiv.Perm Word} (hM : BinaryLinear M) :
    symbolPerm c M (zeros _) = 0 := by
  change c.bits.symm (M (zeros _)) = 0
  rw [hM.zero,c.decode_zero]

omit [DecidableEq K] in
theorem symbol_zero {M : Equiv.Perm Word} (hM : BinaryLinear M) :
    1-512*η ≤ (transformed h₀ h₁ c M).w 0 := by
  refine le_trans (b := (cleanNoise h₀ h₁).w (zeros _)) ?_ ?_
  · simpa only [Bits,Fintype.card_fin,Nat.cast_ofNat] using capped_zero_lb h₀ h₁ Bits 2
  rw [transformed,Law.map_w,← Law.prob_point]
  exact Law.prob_mono _ fun x hx => by rw [hx,perm_origin c hM]

theorem symbol_le {M : Equiv.Perm Word} (hM : BinaryLinear M) (x : K) :
    (transformed h₀ h₁ c M).w x ≤ majorant η x := by
  by_cases hx : x = 0
  · rw [majorant,if_pos hx]; exact Law.w_le_one _ _
  rw [majorant,if_neg hx,transformed,Law.map_w]
  let e := symbolPerm c M
  have hn : e.symm x ≠ zeros _ := fun h => hx ((e.symm_apply_eq.mp h).trans (perm_origin c hM))
  have he := word_bound h₀ h₁ hn
  rw [← Law.prob_point] at he
  exact (Law.prob_mono _ fun _ h => e.eq_symm_apply.mpr h).trans he

def allNoise (I : Type) [Fintype I] [DecidableEq I] :=
  Law.piLaw fun _ : I => cleanNoise h₀ h₁

def envelope (η : ℝ) (z : I → K) := ∏ i, majorant η (z i)

theorem env_total :
    ∑ z : I → K, envelope η z = (1 + ((Fintype.card K:ℝ)-1)*η)^Fintype.card I := by
  have he : ∑ x : K, majorant η x = 1+((Fintype.card K:ℝ)-1)*η := by
    have h (x : K) : majorant η x = η + if x = 0 then 1-η else 0 := by
      by_cases hx : x = 0 <;> simp [majorant,hx]
    simp [h,sum_add_distrib]
    ring
  unfold envelope
  rw [← Fintype.prod_sum (fun _ : I => majorant η)]
  simp [he]

omit [DecidableEq K] in
theorem transform_law (M : I → Equiv.Perm Word) :
    (allNoise h₀ h₁ I).map (transform c M) = Law.piLaw (fun i => transformed h₀ h₁ c (M i)) :=
  Law.pi_map (fun _ : I => cleanNoise h₀ h₁) (fun i => symbolPerm c (M i))

omit [DecidableEq K] in
theorem transform_zero {M : I → Equiv.Perm Word} (hm : ∀ i, BinaryLinear (M i))
    (hη : 512*η ≤ 1) :
    1 - Fintype.card I * (512*η) ≤ ((allNoise h₀ h₁ I).map (transform c M)).w 0 := by
  rw [transform_law]
  have he : 1 - Fintype.card I * (512*η) ≤ (1-512*η)^Fintype.card I := by
    simpa only [mul_neg,sub_eq_add_neg] using
      one_add_mul_le_pow (by linarith : -2 ≤ -(512*η)) (Fintype.card I)
  refine he.trans ?_
  rw [← card_univ (α := I),← prod_const]
  exact prod_le_prod (fun _ _ => by linarith) (fun i _ => symbol_zero h₀ h₁ c (hm i))

theorem transform_le {M : I → Equiv.Perm Word} (hm : ∀ i, BinaryLinear (M i)) (z : I → K) :
    ((allNoise h₀ h₁ I).map (transform c M)).w z ≤ envelope η z := by
  rw [transform_law]
  exact prod_le_prod (fun i _ => (transformed h₀ h₁ c (M i)).nonneg (z i))
    (fun i _ => symbol_le h₀ h₁ c (hm i) (z i))

end Juntas.Decoding
