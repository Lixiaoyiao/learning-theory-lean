import LeanPapers.LowRankCuts.NativeClusterMask
import LeanPapers.LowRankCuts.LiftedDNFWitness
import LeanPapers.LowRankCuts.OwnedWitness
import LeanPapers.LowRankCuts.MarkedWitnessProbability

/-! The expectation of the same split grid used by the lifted cut witness. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical
open LeanPapers.DirectSums.Risk (Law)

noncomputable section

variable {A E J P N : Type*} [Fintype A] [Fintype E] [Fintype J] [Fintype P] [DecidableEq N]

omit [DecidableEq N] in
theorem centeredCluster_constantCoeff {I : Type*} [Fintype I] [DecidableEq I]
    (native : N → Conjunction I) (U : Finset N) :
    walshCoeff (centeredCluster native U) (fun _ => false) = 0 := by
  have hW (x : Cube I) : walsh (fun _ => false) x = 1 := by simp [walsh, walshBit]
  unfold walshCoeff correlation centeredCluster
  simp only [hW, mul_one, div_eq_mul_inv, average_mul_const, average_sub, average_const, sub_self, zero_mul]

variable {n : ℕ}

private def nativeModeOwner (S : Finset (Fin (n+1))) (hs : S.Nonempty) (u : Cube (Fin (n+1))) : Fin (n+1) :=
  if h : (modeSupport u).Nonempty ∧ modeWithin S u then (modeSupport u).min' h.1 else S.min' hs

private theorem nativeModeOwner_mem (S : Finset (Fin (n+1))) (hs : S.Nonempty) (u : Cube (Fin (n+1))) :
    nativeModeOwner S hs u ∈ S := by
  unfold nativeModeOwner
  split
  · rename_i h
    exact h.2 _ (Finset.mem_filter.mp (Finset.min'_mem (modeSupport u) h.1)).2
  · exact Finset.min'_mem S hs

private theorem nativeModeOwner_coeff {n : ℕ} (native : N → Conjunction (Fin (n+1))) (U : Finset N)
    (hS : (clusterUnion native U).Nonempty) (hp : average (clusterOr native U) ≤ 1/2)
    (adj : Fin (n+1) → Fin (n+1) → Prop) (marks : Fin (n+1) → ℂ) (u : Cube (Fin (n+1))) :
    markedCliqueCoeff adj marks (fun v => (walshCoeff (centeredCluster native U) v : ℂ)) u =
      (retainedRealModes (cliqueMode adj) (walshCoeff (centeredCluster native U)) u : ℂ) *
        marks (nativeModeOwner (clusterUnion native U) hS u) := by
  by_cases hC : cliqueMode adj u
  · by_cases hV : walshCoeff (centeredCluster native U) u = 0
    · unfold markedCliqueCoeff
      split <;> simp [hV, retainedRealModes, hC]
    · have hS' := centeredCluster_support native U hp u hV
      have hM : (modeSupport u).Nonempty := by
        by_contra h
        have he : u = fun _ => false := by
          funext v
          apply Bool.eq_false_of_not_eq_true
          intro hv
          exact h ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
        exact hV (he ▸ centeredCluster_constantCoeff native U)
      rw [markedCliqueCoeff, dif_pos hM, if_pos hC, retainedRealModes, if_pos hC,
        nativeModeOwner, dif_pos ⟨hM, hS'⟩, mul_comm]
  · unfold markedCliqueCoeff
    split <;> simp [hC, retainedRealModes]

/-- On the grid with one more node than the total number of long factors,
the expected complex witness is precisely the real clique-masked truncated
polynomial. The normalization cancels even when a vertex owns modes from
several clusters. -/
theorem nativeMarkedGridWitness_expect (native : N → Conjunction (Fin (n+1)))
    (exceptional : E → Finset N) (regular : J → Finset N)
    (hS : ∀ i, (clusterUnion native (regular i)).Nonempty)
    (hp : ∀ i, average (clusterOr native (regular i)) ≤ 1/2)
    (r : ℕ) (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ clusterUnion native (regular i))).card ≤ r)
    (adj : Fin (n+1) → Fin (n+1) → Prop) (mass : P → ℝ) (mark : P → ℂ)
    (hMass : (∑ p, mass p) = 1)
    (hMark : ∀ b, 0 < b → b ≤ r → (∑ p, (mass p : ℂ) * mark p ^ b) = 1)
    (ℓ : ℕ) (R : ℝ) (hR : R ≠ 0) (a₀ : ℝ) (P₀ : Cube (Fin (n+1)) → ℝ) (x : Cube (Fin (n+1))) :
    let s := Fintype.card E + Fintype.card J
    let coeff (i : J) (u : Cube (Fin (n+1))) := (walshCoeff (centeredCluster native (regular i)) u : ℂ)
    let g (σ : Fin (n+1) → P) i := complexWalshExpansion
      (markedCliqueCoeff adj (fun v => mark (σ v) / (R : ℂ)) (coeff i))
    let a : E ⊕ J → Cube (Fin (n+1)) → ℝ :=
      Sum.elim (fun i => walshCoeff (centeredCluster native (exceptional i)))
        (fun i => retainedRealModes (cliqueMode adj) (walshCoeff (centeredCluster native (regular i))))
    (∑ σ : Fin (n+1) → P, (∏ v, (mass (σ v) : ℂ)) *
      gridWitness ℓ R (a₀ : ℂ) (fun x => (P₀ x : ℂ))
        (splitGridProduct native exceptional (g σ) : RootGridIndex s → Cube (Fin (n+1)) → ℂ) x) =
      (fiberClusterApproximant ℓ a₀ P₀ a x : ℂ) := by
  dsimp only
  let s := Fintype.card E + Fintype.card J
  let flag : E ⊕ J → Bool := Sum.elim (fun _ => false) (fun _ => true)
  let K : E ⊕ J → Type
    | .inl _ => Unit
    | .inr _ => Cube (Fin (n+1))
  letI : ∀ i, Fintype (K i) := fun
    | .inl _ => inferInstanceAs (Fintype Unit)
    | .inr _ => inferInstanceAs (Fintype (Cube (Fin (n+1))))
  let owner (i : E ⊕ J) : K i → Fin (n+1) := match i with
    | .inl _ => fun _ => 0
    | .inr j => nativeModeOwner (clusterUnion native (regular j)) (hS j)
  let support : E ⊕ J → Finset (Fin (n+1)) := Sum.elim (fun _ => ∅) (fun j => clusterUnion native (regular j))
  let a : E ⊕ J → Cube (Fin (n+1)) → ℝ := Sum.elim (fun i => walshCoeff (centeredCluster native (exceptional i)))
    (fun i => retainedRealModes (cliqueMode adj) (walshCoeff (centeredCluster native (regular i))))
  let c (i : E ⊕ J) : K i → Cube (Fin (n+1)) → ℂ := match i with
    | .inl j => fun _ y => (centeredCluster native (exceptional j) y : ℂ)
    | .inr j => fun u y => (a (.inr j) u * walsh u y : ℝ)
  let g (σ : Fin (n+1) → P) (i : J) := complexWalshExpansion
    (markedCliqueCoeff adj (fun v => mark (σ v) / (R : ℂ))
      (fun u => (walshCoeff (centeredCluster native (regular i)) u : ℂ)))
  have ho : ∀ i u, flag i → owner i u ∈ support i := by
    intro i u hi
    cases i with
    | inl i => exact (by cases hi)
    | inr i => exact nativeModeOwner_mem _ _ u
  have hrd (v : Fin (n+1)) : (Finset.univ.filter (fun i => v ∈ support i)).card ≤ r := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_sum_type]
    have he (j : E) : (if v ∈ support (.inl j) then 1 else 0 : ℕ) = 0 := by simp [support]
    simp only [he, Finset.sum_const_zero, zero_add]
    simpa only [support, Sum.elim_inr, Finset.sum_filter, Finset.card_eq_sum_ones] using hread v
  have hc (i : E ⊕ J) (y : Cube (Fin (n+1))) : (∑ u, c i u y) = (realWalshExpansion (a i) y : ℂ) := by
    cases i with
    | inl i =>
      have hw := walsh_inversion (centeredCluster native (exceptional i)) y
      simpa [c, realWalshExpansion, a] using congrArg Complex.ofReal hw
    | inr i =>
      simp only [c, realWalshExpansion, a, Sum.elim_inr, Complex.ofReal_sum]
      exact Finset.sum_congr (Finset.ext fun u => by simp) (fun _ _ => rfl)
  have he (v : Fin (n+1) → ℂ) (i : E) (y : Cube (Fin (n+1))) :
      ownedFactor flag owner (fun j u => c j u y) v (.inl i) =
        (centeredCluster native (exceptional i) y : ℂ) := by
    simp [ownedFactor, flag, c]
  have hj (σ : Fin (n+1) → P) (i : J) (y : Cube (Fin (n+1))) :
      ownedFactor flag owner (fun j u => c j u y) (fun v => mark (σ v) / (R : ℂ)) (.inr i) =
        g σ i y := by
    simp only [ownedFactor, flag, Sum.elim_inr, if_true, g, complexWalshExpansion]
    apply Finset.sum_congr rfl
    intro u _
    rw [nativeModeOwner_coeff native (regular i) (hS i) (hp i)]
    simp only [c, a, Sum.elim_inr, Complex.ofReal_mul, owner]
    ring
  have hG (σ : (Fin (n+1)) → P) (k : RootGridIndex (Fintype.card (E ⊕ J))) (y : Cube (Fin (n+1))) :
      markerProduct flag (ownedFactor flag owner (fun j u => c j u y) (fun v => mark (σ v) / (R : ℂ)))
        (rootGridNode _ k.1) (rootGridNode _ k.2) =
      splitGridProduct native exceptional (g σ) (s := Fintype.card (E ⊕ J)) k y := by
    unfold markerProduct splitGridProduct splitGridRegularProduct
    rw [Fintype.prod_sum_type]
    simp only [flag, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, if_false, if_true, he, hj, mul_one]
  have h := ownedGridWitness_expect flag owner c support r (fun v => by convert hrd v) ho mass mark hMass hMark
    ℓ R hR (a₀ : ℂ) (fun y => (P₀ y : ℂ)) x
  simp_rw [hG, hc] at h
  have hft : @Pi.instFintype (Fin (n+1)) (fun _ => P)
      (fun a b => Classical.propDecidable (a = b)) inferInstance (fun _ => inferInstance) =
        (inferInstance : Fintype (Fin (n+1) → P)) := Subsingleton.elim _ _
  rw [hft, Fintype.card_sum] at h
  change (∑ σ : (Fin (n+1)) → P, (∏ v, (mass (σ v) : ℂ)) *
      gridWitness ℓ R (a₀ : ℂ) (fun x => (P₀ x : ℂ))
        (splitGridProduct native exceptional (g σ) : RootGridIndex s → Cube (Fin (n+1)) → ℂ) x) =
      (fiberClusterApproximant ℓ a₀ P₀ a x : ℂ)
  refine h.trans ?_
  unfold fiberClusterApproximant clusterSlice trimmedClusterSubsets
  push_cast
  simp only [Finset.sum_filter, Finset.powerset_univ]

/-- The unbiased grid identity persists after taking the real part and
pairing with the same residual used to estimate the graph. -/
theorem nativeMarkedGridWitness_expected_correlation (native : N → Conjunction (Fin (n+1)))
    (exceptional : E → Finset N) (regular : J → Finset N)
    (hS : ∀ i, (clusterUnion native (regular i)).Nonempty)
    (hp : ∀ i, average (clusterOr native (regular i)) ≤ 1/2)
    (r : ℕ) (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ clusterUnion native (regular i))).card ≤ r)
    (adj : Fin (n+1) → Fin (n+1) → Prop) (p : Law P) (mark : P → ℂ)
    (hMark : ∀ b, 0 < b → b ≤ r → (∑ j, (p.mass j : ℂ) * mark j ^ b) = 1)
    (ℓ : ℕ) (R : ℝ) (hR : R ≠ 0) (a₀ : ℝ) (P₀ f : Cube (Fin (n+1)) → ℝ) :
    let s := Fintype.card E + Fintype.card J
    let a : E ⊕ J → Cube (Fin (n+1)) → ℝ :=
      Sum.elim (fun i => walshCoeff (centeredCluster native (exceptional i)))
        (fun i => retainedRealModes (cliqueMode adj) (walshCoeff (centeredCluster native (regular i))))
    let g (σ : Fin (n+1) → P) (i : J) := complexWalshExpansion
      (markedCliqueCoeff adj (fun v => mark (σ v) / (R : ℂ))
        (fun u => (walshCoeff (centeredCluster native (regular i)) u : ℂ)))
    let score (σ : Fin (n+1) → P) := correlation f (fun x =>
      (gridWitness ℓ R (a₀ : ℂ) (fun x => (P₀ x : ℂ))
        (splitGridProduct native exceptional (g σ) : RootGridIndex s → Cube (Fin (n+1)) → ℂ) x).re)
    (Law.pi (fun _ : Fin (n+1) => p)).expect score =
      correlation f (fiberClusterApproximant ℓ a₀ P₀ a) := by
  let s := Fintype.card E + Fintype.card J
  let a : E ⊕ J → Cube (Fin (n+1)) → ℝ := Sum.elim
    (fun i => walshCoeff (centeredCluster native (exceptional i)))
    (fun i => retainedRealModes (cliqueMode adj) (walshCoeff (centeredCluster native (regular i))))
  let g (σ : Fin (n+1) → P) (i : J) := complexWalshExpansion
    (markedCliqueCoeff adj (fun v => mark (σ v) / (R : ℂ))
      (fun u => (walshCoeff (centeredCluster native (regular i)) u : ℂ)))
  let w (σ : Fin (n+1) → P) (x : Cube (Fin (n+1))) :=
    gridWitness ℓ R (a₀ : ℂ) (fun x => (P₀ x : ℂ))
      (splitGridProduct native exceptional (g σ) : RootGridIndex s → Cube (Fin (n+1)) → ℂ) x
  let μ := Law.pi (fun _ : Fin (n+1) => p)
  have hpoint (x : Cube (Fin (n+1))) : (∑ σ, μ.mass σ * (w σ x).re) = fiberClusterApproximant ℓ a₀ P₀ a x := by
    have h := nativeMarkedGridWitness_expect native exceptional regular hS hp r hread adj p.mass mark
      p.sum_mass hMark ℓ R hR a₀ P₀ x
    dsimp only at h
    have hw (σ : Fin (n+1) → P) : ((μ.mass σ : ℝ) : ℂ) = ∏ v, (p.mass (σ v) : ℂ) := by
      simp [μ, Law.pi, Complex.ofReal_prod]
    simp_rw [← hw] at h
    simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using
      congrArg Complex.re h
  change μ.expect (fun σ => correlation f (fun x => (w σ x).re)) = correlation f (fiberClusterApproximant ℓ a₀ P₀ a)
  unfold Law.expect correlation
  simp_rw [← average_const_mul, ← average_finset_sum]
  apply congrArg average
  funext x
  simp_rw [show ∀ σ : Fin (n+1) → P, μ.mass σ * (f x * (w σ x).re) = f x * (μ.mass σ * (w σ x).re) from
    fun σ => by ring]
  rw [← Finset.mul_sum, hpoint]

end
end LeanPapers.LowRankCuts
