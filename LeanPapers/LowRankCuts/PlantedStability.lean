import LeanPapers.LowRankCuts.NoiseEnergy
import LeanPapers.LowRankCuts.UniformProductAverage

/-! The ancillary random-table branch from Appendix G. -/

namespace LeanPapers.LowRankCuts

open scoped Classical BigOperators

noncomputable section

abbrev PlantVariables (I J : Type*) := I ⊕ (J ⊕ Unit)

def plantInput {I J : Type*} (x : Cube I) (z : Cube J) (b : Bool) : Cube (PlantVariables I J) :=
  Sum.elim x (Sum.elim z fun _ => b)

def plantInputEquiv (I J : Type*) : ((Cube I × Cube J) × Bool) ≃ Cube (PlantVariables I J) where
  toFun p := plantInput p.1.1 p.1.2 p.2
  invFun u := ((fun i => u (.inl i), fun j => u (.inr (.inl j))), u (.inr (.inr ())))
  left_inv _ := rfl
  right_inv u := by
    funext a
    rcases a with i | (j | ⟨⟩) <;> rfl

/-- The frozen switch selects the original problem or a truth table on the
ancillary variables. -/
def plantedFunction {I J : Type*} (f : Cube I → ℝ) (g : Cube J → ℝ)
    (u : Cube (PlantVariables I J)) : ℝ :=
  if u (.inr (.inr ())) then g (fun j => u (.inr (.inl j))) else f (fun i => u (.inl i))

theorem plantedFunction_on_branch {I J : Type*} (f : Cube I → ℝ) (g : Cube J → ℝ)
    (x : Cube I) (z : Cube J) (b : Bool) :
    plantedFunction f g (plantInput x z b) = if b then g z else f x := rfl

def ancillaryMask {I J : Type*} (s : Cube J) : Cube (PlantVariables I J) :=
  Sum.elim (fun _ => false) (Sum.elim s (fun _ => false))

theorem ancillaryMask_injective {I J : Type*} : Function.Injective (ancillaryMask (I := I) (J := J)) :=
  fun _ _ h => funext fun j => congrFun h (.inr (.inl j))

private theorem walsh_ancillaryMask {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (s : Cube J) (x : Cube I) (z : Cube J) (b : Bool) :
    walsh (ancillaryMask s) (plantInput x z b) = walsh s z := by
  simp [walsh,ancillaryMask,plantInput,Fintype.prod_sum_type,walshBit]

private theorem walshDegree_ancillaryMask {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (s : Cube J) : walshDegree (ancillaryMask (I := I) s) = walshDegree s := by
  let e : J ↪ PlantVariables I J := ⟨fun j => .inr (.inl j),fun _ _ h => by simpa using h⟩
  have he : Finset.univ.filter (fun u => ancillaryMask (I := I) s u = true) =
      (Finset.univ.filter (fun j => s j = true)).map e := by
    ext u
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    rcases u with i | (j | ⟨⟩)
    · simp [ancillaryMask,e]
    · simp [ancillaryMask,e]
    · simp [ancillaryMask,e]
  simp only [walshDegree,he,Finset.card_map]

private theorem average_bool_branches (g : Bool → ℝ) : average g = (g false + g true)/2 := by
  rw [average,Fintype.card_bool,Fintype.sum_bool]
  norm_num
  ring

private theorem walsh_trivial {I : Type*} [Fintype I] [DecidableEq I] (x : Cube I) :
    walsh (fun _ => false) x = 1 := by simp [walsh,walshBit]

theorem plantedFunction_ancillary_coeff {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (f : Cube I → ℝ) (g : Cube J → ℝ) (s : Cube J) (hs : s ≠ fun _ => false) :
    walshCoeff (plantedFunction f g) (ancillaryMask s) = walshCoeff g s/2 := by
  have hWalshMean : average (walsh s) = 0 := by
    simpa only [correlation,walsh_trivial,one_mul,if_neg hs.symm] using
      (walsh_orthonormal (fun _ => false) s)
  unfold walshCoeff correlation
  rw [← average_equiv (plantInputEquiv I J),average_prod]
  have h (p : Cube I × Cube J) : (average fun b : Bool =>
      plantedFunction f g (plantInputEquiv I J (p,b)) * walsh (ancillaryMask s) (plantInputEquiv I J (p,b))) =
      ((f p.1*walsh s p.2)+(g p.2*walsh s p.2))/2 := by
    simp only [plantInputEquiv,Equiv.coe_fn_mk,plantedFunction_on_branch,walsh_ancillaryMask]
    rw [average_bool_branches]
    rfl
  simp_rw [h,div_eq_mul_inv,average_mul_const,average_add]
  rw [average_prod_mul]
  rw [hWalshMean,mul_zero,zero_add,average_prod]
  simp_rw [average_const]

/-- The ancillary branch alone contributes this amount of noise stability.
No assumptions are needed about the original label function. -/
theorem plantedFunction_noiseStability_lower {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (f : Cube I → ℝ) {g : Cube J → ℝ}
    (hg : IsSigned g) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    ρ^Fintype.card J * (1-(average g)^2)/4 ≤ noiseCorrelation ρ (plantedFunction f g) (plantedFunction f g) := by
  let U := (Finset.univ : Finset (Cube J)).erase (fun _ => false)
  let a : Cube J ↪ Cube (PlantVariables I J) := ⟨ancillaryMask,ancillaryMask_injective⟩
  let c (v : Cube (PlantVariables I J)) := walshCoeff (plantedFunction f g) v
  have hG0 : walshCoeff g (fun _ => false) = average g := by simp [walshCoeff,correlation,walsh_trivial]
  have hG1 : l2Sq g = 1 := by
    have he (z : Cube J) : (g z)^2 = 1 := by rcases hg z with h | h <;> norm_num [h]
    unfold l2Sq
    simp [he,average_const]
  have hMass : (∑ s ∈ U, walshCoeff g s ^ 2) = 1-(average g)^2 := by
    have h := Finset.sum_erase_add (Finset.univ : Finset (Cube J))
      (fun s => walshCoeff g s ^ 2) (Finset.mem_univ (fun _ => false))
    rw [walsh_parseval,hG1] at h
    change (∑ s ∈ U, walshCoeff g s ^ 2)+walshCoeff g (fun _ => false)^2 = 1 at h
    rw [hG0] at h
    exact eq_sub_of_add_eq h
  rw [noiseCorrelation_spectral]
  simp_rw [mul_assoc,← pow_two]
  calc
    _ = ∑ s ∈ U, ρ^Fintype.card J * (walshCoeff g s / 2)^2 := by
      rw [← hMass,div_eq_mul_inv,Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ ≤ ∑ s ∈ U, ρ^walshDegree (a s) * c (a s)^2 := by
      apply Finset.sum_le_sum
      intro s hs
      have hne := (Finset.mem_erase.mp hs).1
      rw [show c (a s) = walshCoeff g s/2 from plantedFunction_ancillary_coeff f g s hne,
        show walshDegree (a s) = walshDegree s from walshDegree_ancillaryMask s]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hρ hρ₁ (Finset.card_filter_le _ _ |>.trans_eq (Finset.card_univ))) (sq_nonneg _)
    _ = ∑ v ∈ U.map a, ρ^walshDegree v * c v^2 := (Finset.sum_map U a (fun v => ρ^walshDegree v * c v^2)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)

/-- The second moment of the likelihood ratio of correlated inputs with
respect to a pair of independent uniform Boolean inputs. -/
theorem noiseInput_likelihood_secondMoment {I : Type*} [Fintype I] [DecidableEq I] (ρ : ℝ) :
    average (fun x : I → Bool × Bool => (∏ i, 4*noiseBitMass ρ (x i))^2) =
      (1+ρ^2)^Fintype.card I := by
  simp_rw [← Finset.prod_pow]
  rw [average_uniform_pi_prod (fun (_ : I) (p : Bool × Bool) => (4*noiseBitMass ρ p)^2)]
  have he : average (fun p : Bool × Bool => (4*noiseBitMass ρ p)^2) = 1+ρ^2 := by
    rw [average_prod]
    simp_rw [average_bool_branches]
    norm_num [noiseBitMass,bitValue]
    ring
  simp [he]

end

end LeanPapers.LowRankCuts
