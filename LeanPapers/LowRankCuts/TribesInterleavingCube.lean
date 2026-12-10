import LeanPapers.LowRankCuts.TribesBlockCoordinates
import LeanPapers.LowRankCuts.TribesInterleavingCoefficientRank

/-! Transfer of the interleaving rank obstruction to the Boolean inputs,
with arbitrary left and right widths in each native block. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix Classical
noncomputable section

/-- A Boolean side encoded by its native blocks and side widths. -/
abbrev TribesBlockSide {I : Type*} (width : I → ℕ) := (i : I) → Cube (Fin (width i))

/-- The unsigned complement on an arbitrary partition into native block sides. -/
def partitionedTribesComplement {I : Type*} [Fintype I] (l r : I → ℕ)
    (z : TribesBlockSide l × TribesBlockSide r) : ℝ :=
  ∏ i, (1 - tribesBlockIndicator (z.1 i)*tribesBlockIndicator (z.2 i))

def partitionedTribesSplit {I : Type*} [Fintype I] (l r : I → ℕ) : Finset I :=
  Finset.univ.filter (fun i => 0 < l i ∧ 0 < r i)

private theorem average_pi_factors {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] (v : (i : I) → X i → ℝ) :
    average (fun x : ∀ i : I, X i => ∏ i, v i (x i)) = ∏ i, average (v i) := by
  simp only [average,Fintype.card_pi,Nat.cast_prod,← Finset.prod_inv_distrib,
    ← Fintype.prod_sum,Finset.prod_mul_distrib]

private theorem correlation_pi_factors {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
    [∀ i, Fintype (X i)] (u v : (i : I) → X i → ℝ) :
    correlation (fun x : ∀ i : I, X i => ∏ i, u i (x i)) (fun x => ∏ i, v i (x i)) =
      ∏ i, correlation (u i) (v i) := by
  unfold correlation
  simp_rw [←Finset.prod_mul_distrib]
  exact average_pi_factors (fun i x => u i x * v i x)

private theorem correlation_pi_prod_factors {I : Type*} [Fintype I] [DecidableEq I] {X Y : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (u v : (i : I) → (X i × Y i) → ℝ) :
    correlation (fun z : (∀ i, X i) × (∀ i, Y i) => ∏ i, u i (z.1 i,z.2 i))
      (fun z => ∏ i, v i (z.1 i,z.2 i)) = ∏ i, correlation (u i) (v i) := by
  unfold correlation
  simp_rw [←Finset.prod_mul_distrib]
  rw [average_prod]
  have h (x : ∀ i, X i) := average_pi_factors (fun i y => u i (x i,y)*v i (x i,y))
  simp_rw [h]
  rw [average_pi_factors (fun i x => average (fun y => u i (x,y)*v i (x,y)))]
  simp_rw [average_prod]

private def inactiveBasis (w : ℕ) (p : ℝ) (x : Cube (Fin w)) : ℝ :=
  (1-tribesBlockIndicator x)/Real.sqrt (1-p)

private theorem inactiveBasis_norm (w : ℕ) {p : ℝ}
    (hp : tribesBlockProbability w = p) (hq : 0 < 1-p) :
    correlation (inactiveBasis w p) (inactiveBasis w p) = 1 := by
  have he (x : Cube (Fin w)) :
      inactiveBasis w p x * inactiveBasis w p x = (1-p)⁻¹*(1-tribesBlockIndicator x)^2 := by
    unfold inactiveBasis
    rw [←sq,div_pow,Real.sq_sqrt hq.le,div_eq_mul_inv,mul_comm]
  simp only [correlation,he,average_const_mul,tribesBlockInactive_sq_mean,hp,inv_mul_cancel₀ hq.ne']

private def blockSideBasis (l r : ℕ) (p : ℝ) (j : Fin 2) (x : Cube (Fin l)) : ℝ :=
  if 0 < l ∧ 0 < r then tribesBlockCoordinates l j x
  else if l = 0 then 1 else inactiveBasis l p x

private theorem blockSideBasis_correlation (l r : ℕ) {p : ℝ} (hq : 0 < 1-p)
    (hp : tribesBlockProbability l * tribesBlockProbability r = p) (i j : Fin 2) :
    correlation (blockSideBasis l r p i) (blockSideBasis l r p j) =
      if 0 < l ∧ 0 < r then (if i=j then 1 else 0) else 1 := by
  by_cases h : 0 < l ∧ 0 < r
  · have hL : blockSideBasis l r p = tribesBlockCoordinates l := by
      funext j x
      unfold blockSideBasis
      rw [if_pos h]
    rw [if_pos h,hL]
    exact tribesBlockCoordinates_orthonormal l h.1 i j
  by_cases hl : l = 0
  · have hL (j) : blockSideBasis l r p j = fun _ => 1 := by
      funext x
      unfold blockSideBasis
      rw [if_neg h,if_pos hl]
    rw [if_neg h,hL i,hL j]
    simpa only [correlation,one_mul] using average_const 1 (Ω := Cube (Fin l))
  have hr : r = 0 := by omega
  have hp' : tribesBlockProbability l = p := by
    simpa [hr,tribesBlockProbability] using hp
  have hL (j) : blockSideBasis l r p j = inactiveBasis l p := by
    funext x
    unfold blockSideBasis
    rw [if_neg h,if_neg hl]
  rw [if_neg h,hL i,hL j]
  exact inactiveBasis_norm l hp' hq

private theorem blockSideFactor_coefficient (l r : ℕ) {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1/4)
    (he : tribesBlockProbability l * tribesBlockProbability r = p) (i j : Fin 2) :
    correlation
      (fun z : Cube (Fin l) × Cube (Fin r) =>
        1-tribesBlockIndicator z.1*tribesBlockIndicator z.2)
      (tensorFamily (blockSideBasis l r p) (blockSideBasis r l p) (i,j)) =
        if 0 < l ∧ 0 < r then
          tribesSplitFactorMatrix (tribesBlockProbability l) (tribesBlockProbability r) i j
        else Real.sqrt (1-p) := by
  have hq : 0 < 1-p := by linarith
  by_cases h : 0 < l ∧ 0 < r
  · have h' : 0 < r ∧ 0 < l := ⟨h.2,h.1⟩
    have hL : blockSideBasis l r p = tribesBlockCoordinates l := by
      funext j x
      unfold blockSideBasis
      rw [if_pos h]
    have hR : blockSideBasis r l p = tribesBlockCoordinates r := by
      funext j x
      unfold blockSideBasis
      rw [if_pos h']
    rw [if_pos h,hL,hR]
    exact tribesBlockFactor_coefficient l r h.1 h.2 i j
  rw [if_neg h]
  have hs : Real.sqrt (1-p) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  have h' : ¬ (0 < r ∧ 0 < l) := fun hn => h ⟨hn.2,hn.1⟩
  by_cases hl : l = 0
  · subst l
    have hpr : tribesBlockProbability r = p := by simpa [tribesBlockProbability] using he
    have hr : r ≠ 0 := by
      rintro rfl
      simp [tribesBlockProbability] at he
      linarith
    have hpoint (z : Cube (Fin 0) × Cube (Fin r)) :
        (1-tribesBlockIndicator z.1*tribesBlockIndicator z.2)*
          tensorFamily (blockSideBasis 0 r p) (blockSideBasis r 0 p) (i,j) z =
            (Real.sqrt (1-p))⁻¹*(1-tribesBlockIndicator z.2)^2 := by
      simp only [tribesBlockZero_active, one_mul, tensorFamily, blockSideBasis, h,h',
        if_false,if_true,hr,inactiveBasis,div_eq_mul_inv]
      ring
    simp_rw [correlation,hpoint]
    rw [average_prod]
    change average (fun _ : Cube (Fin 0) => average (fun y : Cube (Fin r) =>
      (Real.sqrt (1-p))⁻¹*(1-tribesBlockIndicator y)^2)) = _
    simp only [average_const_mul,tribesBlockInactive_sq_mean,hpr,average_const]
    calc
      _ = (Real.sqrt (1-p))⁻¹*(Real.sqrt (1-p))^2 := by rw [Real.sq_sqrt hq.le]
      _ = _ := by rw [sq,←mul_assoc,inv_mul_cancel₀ hs,one_mul]
  · have hr : r = 0 := by omega
    subst r
    have hpl : tribesBlockProbability l = p := by simpa [tribesBlockProbability] using he
    have hpoint (z : Cube (Fin l) × Cube (Fin 0)) :
        (1-tribesBlockIndicator z.1*tribesBlockIndicator z.2)*
          tensorFamily (blockSideBasis l 0 p) (blockSideBasis 0 l p) (i,j) z =
            (Real.sqrt (1-p))⁻¹*(1-tribesBlockIndicator z.1)^2 := by
      simp only [tribesBlockZero_active, mul_one, tensorFamily, blockSideBasis, h,h',
        if_false,if_true,hl,inactiveBasis,div_eq_mul_inv]
      ring
    simp_rw [correlation,hpoint]
    rw [average_prod]
    simp_rw [average_const]
    rw [average_const_mul,tribesBlockInactive_sq_mean,hpl]
    calc
      _ = (Real.sqrt (1-p))⁻¹*(Real.sqrt (1-p))^2 := by rw [Real.sq_sqrt hq.le]
      _ = _ := by rw [sq,←mul_assoc,inv_mul_cancel₀ hs,one_mul]

private def productSideBasis {I : Type*} [Fintype I] (l r : I → ℕ) (p : ℝ)
    (u : partitionedTribesSplit l r → Fin 2) (x : TribesBlockSide l) : ℝ :=
  ∏ i, blockSideBasis (l i) (r i) p (if hi : i ∈ partitionedTribesSplit l r then u ⟨i,hi⟩ else 0) (x i)

private def productRightBasis {I : Type*} [Fintype I] (l r : I → ℕ) (p : ℝ)
    (u : partitionedTribesSplit l r → Fin 2) (x : TribesBlockSide r) : ℝ :=
  ∏ i, blockSideBasis (r i) (l i) p (if hi : i ∈ partitionedTribesSplit l r then u ⟨i,hi⟩ else 0) (x i)

private theorem split_mem {I : Type*} [Fintype I] (l r : I → ℕ) (i : I) :
    i ∈ partitionedTribesSplit l r ↔ 0 < l i ∧ 0 < r i := by
  simp [partitionedTribesSplit]

private theorem productSideBasis_orthonormal {I : Type*} [Fintype I] (l r : I → ℕ)
    {p : ℝ} (hq : 0 < 1-p) (hp : ∀ i, tribesBlockProbability (l i) * tribesBlockProbability (r i) = p) :
    UniformON (productSideBasis l r p) ∧ UniformON (productRightBasis l r p) := by
  have h (w : I → ℕ) (x y : partitionedTribesSplit l r → Fin 2)
      (U : (i : I) → Fin 2 → Cube (Fin (w i)) → ℝ)
      (hU : ∀ i j k, correlation (U i j) (U i k) =
        if i ∈ partitionedTribesSplit l r then (if j=k then 1 else 0) else 1) :
      correlation
        (fun z : TribesBlockSide w => ∏ i, U i (if hi : i ∈ partitionedTribesSplit l r then x ⟨i,hi⟩ else 0) (z i))
        (fun z : TribesBlockSide w => ∏ i, U i (if hi : i ∈ partitionedTribesSplit l r then y ⟨i,hi⟩ else 0) (z i))
      = if x=y then 1 else 0 := by
    rw [correlation_pi_factors]
    simp_rw [hU]
    by_cases he : x=y
    · subst y
      simp
    · obtain ⟨k,hk⟩ : ∃ k, x k ≠ y k := by
        by_contra! hn
        exact he (funext hn)
      rw [if_neg he]
      apply Finset.prod_eq_zero (Finset.mem_univ k.val)
      simp [k.property,hk]
  constructor
  · intro x y
    exact h l x y (fun i => blockSideBasis (l i) (r i) p)
      (fun i j k => by simpa only [split_mem] using blockSideBasis_correlation _ _ hq (hp i) j k)
  · intro x y
    apply h r x y (fun i => blockSideBasis (r i) (l i) p)
    intro i j k
    have hprod : tribesBlockProbability (r i) * tribesBlockProbability (l i) = p :=
      (mul_comm _ _).trans (hp i)
    simpa only [split_mem,and_comm] using blockSideBasis_correlation _ _ hq hprod j k

set_option maxHeartbeats 800000 in
private theorem coefficientMatrix_partitionedTribes {I : Type*} [Fintype I] (l r : I → ℕ)
    {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1/4)
    (he : ∀ i, tribesBlockProbability (l i) * tribesBlockProbability (r i) = p) :
    coefficientMatrix (partitionedTribesComplement l r) (productSideBasis l r p) (productRightBasis l r p) =
      tribesInterleavedCoefficientMatrix (partitionedTribesSplit l r)
        (fun i => tribesBlockProbability (l i)) (fun i => tribesBlockProbability (r i)) p := by
  let S := partitionedTribesSplit l r
  ext x y
  let U (i : I) (z : Cube (Fin (l i)) × Cube (Fin (r i))) : ℝ :=
    1-tribesBlockIndicator z.1*tribesBlockIndicator z.2
  let L (i : I) : Fin 2 := if h : i ∈ S then x ⟨i,h⟩ else 0
  let R (i : I) : Fin 2 := if h : i ∈ S then y ⟨i,h⟩ else 0
  let V (i : I) := tensorFamily (blockSideBasis (l i) (r i) p) (blockSideBasis (r i) (l i) p) (L i,R i)
  have hexp : coefficientMatrix (partitionedTribesComplement l r) (productSideBasis l r p)
      (productRightBasis l r p) x y =
      correlation (fun z : TribesBlockSide l × TribesBlockSide r => ∏ i, U i (z.1 i,z.2 i))
        (fun z => ∏ i, V i (z.1 i,z.2 i)) := by
    unfold coefficientMatrix partitionedTribesComplement productSideBasis productRightBasis
    congr 1
    funext z
    exact Finset.prod_mul_distrib.symm
  rw [hexp,correlation_pi_prod_factors U V]
  unfold tribesInterleavedCoefficientMatrix
  let P (i : I) := tribesSplitFactorMatrix (tribesBlockProbability (l i))
    (tribesBlockProbability (r i)) (if h : i ∈ S then x ⟨i,h⟩ else 0)
    (if h : i ∈ S then y ⟨i,h⟩ else 0)
  have hc (i : I) : correlation (U i) (V i) = if i ∈ S then P i else Real.sqrt (1-p) := by
    unfold U V
    have hh : (i ∈ S) ↔ 0 < l i ∧ 0 < r i := split_mem l r i
    have H := blockSideFactor_coefficient (l i) (r i) hp hp₁ (he i) (L i) (R i)
    by_cases hi : i ∈ S
    · rw [if_pos hi]
      rwa [if_pos (hh.mp hi)] at H
    · rw [if_neg hi]
      rwa [if_neg (fun hn => hi (hh.mpr hn))] at H
  simp_rw [hc]
  rw [Finset.prod_ite,Finset.prod_const, Finset.filter_mem_eq_inter,Finset.univ_inter]
  have hn : (Finset.univ.filter (fun i => i ∉ S)).card = Fintype.card I - S.card := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset I)) (fun i => i ∈ S)
    rw [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.card_univ] at h
    omega
  rw [hn,mul_comm,←Finset.prod_attach S,Finset.attach_eq_univ]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp [P,i.property]

/-- Projection onto the block bases transports the tensor coefficient
obstruction to squared loss on actual Boolean input sides. -/
theorem partitionedTribesComplement_rank_tail {I : Type*} [Fintype I] (l r : I → ℕ) (j : ℕ)
    {p C : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1/4) (hC : (Fintype.card I:ℝ)*p ≤ C)
    (he : ∀ i, tribesBlockProbability (l i) * tribesBlockProbability (r i) = p)
    (A : Matrix (TribesBlockSide l) (TribesBlockSide r) ℝ) :
    Real.exp (-11*C)*(p/4)^j*(((partitionedTribesSplit l r).card.choose j:ℝ)-(cutRank A:ℝ)) ≤
      l2Sq (fun z => partitionedTribesComplement l r z-A z.1 z.2) := by
  let S := partitionedTribesSplit l r
  let φ := productSideBasis l r p
  let ψ := productRightBasis l r p
  let F := partitionedTribesComplement l r
  let B := coefficientMatrix (fun z => A z.1 z.2) φ ψ
  let T := tribesInterleavedCoefficientMatrix S (fun i => tribesBlockProbability (l i))
    (fun i => tribesBlockProbability (r i)) p
  have hT : coefficientMatrix F φ ψ = T := coefficientMatrix_partitionedTribes l r hp hp₁ he
  have hBR : cutRank B ≤ cutRank A := by
    let X := TribesBlockSide l
    let Y := TribesBlockSide r
    let U : Matrix (S → Fin 2) X ℝ := fun i x => (Fintype.card X:ℝ)⁻¹*φ i x
    let V : Matrix Y (S → Fin 2) ℝ := fun y j => (Fintype.card Y:ℝ)⁻¹*ψ j y
    have hEq : B = U*(A*V) := by
      ext i j
      unfold B coefficientMatrix correlation
      rw [average_prod]
      simp only [average, Matrix.mul_apply, U, V, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    rw [hEq]
    exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)
  have hLocal (i : I) (hi : i ∈ S) :
      0 < tribesBlockProbability (l i) ∧ tribesBlockProbability (l i) ≤ 1/2 ∧
        0 < tribesBlockProbability (r i) ∧ tribesBlockProbability (r i) ≤ 1/2 ∧
        tribesBlockProbability (l i)*tribesBlockProbability (r i) = p := by
    obtain ⟨hL,hR⟩ := (split_mem l r i).mp hi
    exact ⟨tribesBlockProbability_pos _, tribesBlockProbability_le_half hL,
      tribesBlockProbability_pos _, tribesBlockProbability_le_half hR, he i⟩
  let E : TribesBlockSide l × TribesBlockSide r → ℝ := fun z => F z-A z.1 z.2
  have helem (i j : S → Fin 2) : T i j-B i j = correlation E (tensorFamily φ ψ (i,j)) := by
    rw [←hT]
    simp only [B,E,coefficientMatrix,correlation,sub_mul,average_sub,tensorFamily]
  obtain ⟨hφ,hψ⟩ := productSideBasis_orthonormal l r (by linarith only [hp₁]) he
  calc
    _ ≤ Real.exp (-11*C)*(p/4)^j*((S.card.choose j:ℝ)-(cutRank B:ℝ)) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left (Nat.cast_le.mpr hBR) _) (by positivity)
    _ ≤ ∑ i, ∑ k, (T i k-B i k)^2 :=
      tribesInterleavedCoefficientMatrix_rank_tail S j _ _ hp hp₁ hC hLocal B
    _ ≤ _ := by
      simp_rw [helem]
      let e := fun z : (S → Fin 2) × (S → Fin 2) => correlation E (tensorFamily φ ψ z)^2
      change (∑ i, ∑ k, e (i,k)) ≤ _
      rw [← Fintype.sum_prod_type e]
      exact uniform_bessel E _ (tensorFamily_orthonormal φ ψ hφ hψ)

end
end LeanPapers.LowRankCuts
