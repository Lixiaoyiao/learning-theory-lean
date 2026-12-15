import Juntas.Fourier
import Juntas.Law

/-! The paired observation model. The recorded pair (x,y) uniquely
determines the mask by x xor y, so the statistic uses no latent data. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas

def noiseBit (ρ : ℝ) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) : Law Bool where
  w z := (1 + ρ * signBit z) / 2
  nonneg z := by cases z <;> simp [signBit] <;> linarith
  total := by rw [Fintype.sum_bool]; norm_num [signBit]; ring

theorem noiseBit_mean (ρ : ℝ) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) :
    (noiseBit ρ h₀ h₁).mean signBit = ρ := by
  simp [Law.mean,noiseBit,signBit]
  ring

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (ρ : ℝ) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1)

def noiseLaw (ρ : ℝ) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (ι : Type) [Fintype ι] [DecidableEq ι] : Law (Cube ι) :=
  Law.piLaw fun _ => noiseBit ρ h₀ h₁

def pairLaw (ρ : ℝ) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (ι : Type) [Fintype ι] [DecidableEq ι] : Law (Cube ι × Cube ι) :=
  ((noiseLaw ρ h₀ h₁ ι).prodLaw (Law.uniform (Cube ι))).map (fun p => (p.2,shift p.2 p.1))

theorem mean_pairLaw (g : Cube ι × Cube ι → ℝ) :
    (pairLaw ρ h₀ h₁ ι).mean g =
      (noiseLaw ρ h₀ h₁ ι).mean (fun z => avg (fun x => g (x,shift x z))) := by
  simp only [pairLaw,Law.mean_map,Law.mean_prodLaw,Law.mean_uniform]

theorem noise_bit_test (a : Bool) :
    (noiseBit ρ h₀ h₁).mean (fun x => if a then signBit x else 1) =
      if a then ρ else 1 := by
  cases a
  · exact Law.mean_one _
  · exact noiseBit_mean ρ h₀ h₁

theorem noise_bit_cov (a : Bool) :
    (noiseBit ρ h₀ h₁).mean (fun x => (if a then signBit x else 1) * (signBit x - ρ)) =
      if a then 1 - ρ^2 else 0 := by
  cases a <;> simp [Law.mean,noiseBit,signBit] <;> ring

theorem noise_character (s : Cube ι) :
    (noiseLaw ρ h₀ h₁ ι).mean (chi s) = ρ ^ (supp s).card := by
  unfold noiseLaw chi
  rw [Law.mean_piLaw _ (fun i x => if s i then signBit x else 1)]
  simp_rw [noise_bit_test]
  rw [← prod_filter,prod_const]
  rfl

theorem mask_test (s : Cube ι) (i : ι) :
    (noiseLaw ρ h₀ h₁ ι).mean (fun z => chi s z * (signBit (z i) - ρ)) =
      if s i then (1 - ρ^2) * ρ ^ ((supp s).card - 1) else 0 := by
  let F (j : ι) (x : Bool) :=
    (if s j then signBit x else 1) * (if j = i then signBit x - ρ else 1)
  have hp (z : Cube ι) : chi s z * (signBit (z i) - ρ) = ∏ j, F j (z j) := by
    simp only [F,prod_mul_distrib,chi]
    simp
  simp_rw [hp]
  unfold noiseLaw
  rw [Law.mean_piLaw _ F, ← mul_prod_erase _ _ (mem_univ i)]
  have hi : (noiseBit ρ h₀ h₁).mean (F i) = if s i then 1 - ρ^2 else 0 := by
    simpa [F] using noise_bit_cov ρ h₀ h₁ (s i)
  rw [hi]
  by_cases h : s i = true
  · rw [if_pos h, if_pos h]
    congr 1
    calc
      _ = ∏ j ∈ univ.erase i, (if s j then ρ else 1) := by
        apply prod_congr rfl
        intro j hj
        have hne := (mem_erase.mp hj).1
        simpa [F,hne] using noise_bit_test ρ h₀ h₁ (s j)
      _ = ρ ^ ((supp s).card - 1) := by
        rw [← prod_filter,prod_const]
        have he : ((univ.erase i).filter (fun j => s j = true)) = (supp s).erase i := by
          ext j
          simp
        rw [he,card_erase_of_mem (mem_supp.mpr h)]
  · simp [h]

def pairScore (ρ : ℝ) (f : Cube ι → Bool) (i : ι) (p : Cube ι × Cube ι) : ℝ :=
  signBit (f p.1) * signBit (f p.2) * (signBit (p.1 i ^^ p.2 i) - ρ)

/-- Theorem 2, the shared-coordinate moment identity. -/
theorem pair_moment (f : Cube ι → Bool) (i : ι) :
    (pairLaw ρ h₀ h₁ ι).mean (pairScore ρ f i) =
      (1-ρ^2) * ∑ s : Cube ι,
        if s i then hat (signBit ∘ f) s ^ 2 * ρ ^ ((supp s).card-1) else 0 := by
  rw [mean_pairLaw]
  have hm (z : Cube ι) :
      avg (fun x => pairScore ρ f i (x,shift x z)) =
        ∑ s : Cube ι, hat (signBit ∘ f) s ^ 2 * (chi s z * (signBit (z i) - ρ)) := by
    have hx (x : Cube ι) : pairScore ρ f i (x,shift x z) =
        (signBit ∘ f) x * (signBit ∘ f) (shift x z) * (signBit (z i)-ρ) := by
      simp [pairScore,shift]
    simp_rw [hx]
    rw [avg_mul_right,autocorr,sum_mul]
    exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  simp_rw [hm]
  rw [Law.mean_sum _ univ (fun z (s : Cube ι) =>
    hat (signBit ∘ f) s ^ 2 * (chi s z * (signBit (z i) - ρ))), mul_sum]
  apply sum_congr rfl
  intro s _
  rw [Law.mean_smul,mask_test]
  split <;> ring

end Juntas
