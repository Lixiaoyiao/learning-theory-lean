import LeanPapers.LowRankCuts.PreparedWitnessNorm

/-! Uniform cut rank and error for the prepared witness, on the sampled order. -/

namespace LeanPapers.LowRankCuts
open scoped BigOperators Classical
noncomputable section

def preparedWitnessRank (s r : ℕ) (γ T : ℝ) : ℕ :=
  2+2*(s+1)^2*shortCutRankBudget (preparedShortCount r γ) (dnfShortDegree r γ) *
    exceptionalCutRankBudget (preparedExceptionCount r γ) r (dnfLongDegree r γ) *
    ⌈Real.exp (((dnfClusterWidthFactor r:ℝ)+1)*Real.log 2*T+dnfDenseMass r γ)⌉₊

def preparedWitnessErrorScale (r : ℕ) (γ R : ℝ) : ℝ :=
  4*(((dnfLongDegree r γ:ℝ)+1)^2*R^dnfLongDegree r γ) *
    exceptionalCutNormBudget (preparedExceptionCount r γ) (dnfLongDegree r γ)

def preparedWitnessErrorOffset (r K : ℕ) (γ : ℝ) : ℝ :=
  localCutMomentConstant (4*r) (nativeTiltCount r) 2 * (dnfDenseMass r γ+K*r)/(4*(r:ℝ))

private theorem shortCutRankBudget_mono {a b : ℕ} (h : a ≤ b) (d : ℕ) :
    shortCutRankBudget a d ≤ shortCutRankBudget b d := by
  unfold shortCutRankBudget
  apply Nat.ceil_mono
  apply Real.exp_le_exp.mpr
  have hlog := Real.log_le_log (show 0 < (a:ℝ)+1 by positivity)
    (show (a:ℝ)+1 ≤ (b:ℝ)+1 by exact_mod_cast Nat.add_le_add_right h 1)
  linarith [mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (α := ℝ) d)]

private theorem exceptionalCutRankBudget_mono {a b : ℕ} (h : a ≤ b) (r d : ℕ) :
    exceptionalCutRankBudget a r d ≤ exceptionalCutRankBudget b r d := by
  unfold exceptionalCutRankBudget
  apply Nat.ceil_mono
  apply Real.exp_le_exp.mpr
  have hlog := Real.log_le_log (show 0 < (a:ℝ)*(1+2^r)+1 by positivity)
    (add_le_add (mul_le_mul_of_nonneg_right (show (a:ℝ) ≤ b by exact_mod_cast h) (show 0 ≤ 1+(2:ℝ)^r by positivity)) (show (1:ℝ) ≤ 1 by rfl))
  linarith [mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (α := ℝ) d)]

private theorem exceptionalCutNormBudget_mono {a b : ℕ} (h : a ≤ b) (d : ℕ) :
    exceptionalCutNormBudget a d ≤ exceptionalCutNormBudget b d := by
  unfold exceptionalCutNormBudget
  apply Real.exp_le_exp.mpr
  have hlog := Real.log_le_log (show 0 < (a:ℝ)+1 by positivity)
    (show (a:ℝ)+1 ≤ (b:ℝ)+1 by exact_mod_cast Nat.add_le_add_right h 1)
  linarith [mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (α := ℝ) d)]

variable {H N : Type*} [Fintype H] [DecidableEq H] [Fintype N] [DecidableEq N]
variable {n m : ℕ}

theorem preparedLiftedWitness_rank (e : H ⊕ Fin n ≃ Fin m) (head : Cube H)
    (C : N → Conjunction (Fin n)) (U : Finset N) {r : ℕ} (hr : 0 < r)
    {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (R : ℝ) (hR : 1 ≤ R)
    (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ (C i).support)).card ≤ r)
    (adj : Fin m → Fin m → Prop) (bag : Fin m → Finset (Fin m))
    (hself : ∀ v, v ∈ bag v) (hbag : ∀ u v, adj u v → v ∈ bag u)
    (sel : Finset (Fin m)) (marks : Fin m → ℂ) (hsel : ∀ v, marks v ≠ 0 → v ∈ sel)
    (hmarks : ∀ v, ‖marks v‖ ≤ 1)
    (K₀ : ℕ) (hsize : ∀ b : BagComponent bag sel, (bagComponentCenters bag sel b).card ≤ K₀)
    (order : Equiv.Perm (Fin m))
    (hcontig : ∀ b : BagComponent bag sel,
      contiguousBlock (fun x => (order x).val) (componentBagUnion bag sel b))
    (T : ℝ) :
    HasLowRankCuts order.symm (preparedLiftedWitness e head C U r γ R adj marks)
      (preparedWitnessRank (Fintype.card N) r γ T)
      (preparedWitnessErrorScale r γ R * Real.exp (-regularCutTilt r*T + preparedWitnessErrorOffset r K₀ γ)) := by
  let E := PreparedExceptional C U r γ
  let J := PreparedRegular C U r γ
  let A := ↥(preparedDNFShortTerms C U r γ)
  let t := preparedDNFClusterTerms C U r γ
  let w (i : J) := preparedClusterWidth C U r γ i.val
  let native (i : N) := embedTailConjunction e (C i)
  let exceptional (i : E) := t i.val
  let regular (i : J) := t i.val
  let short (i : A) := embedTailConjunction e (C i.val)
  let a₀ := preparedDNFScale C U r γ
  let ℓ := dnfLongDegree r γ
  let ℓ₀ := dnfShortDegree r γ
  let s := preparedGridSize C U r γ
  let mass := dnfDenseMass r γ
  have hmin (i : J) (j : N) (hj : j ∈ regular i) : w i ≤ (native j).support.card := by
    rw [show (native j).support.card = (C j).support.card from embedTailConjunction_card e (C j)]
    exact preparedCluster_width_min C U r γ i.val j hj
  have hwidth (i : J) : (clusterUnion native (regular i)).card ≤ dnfClusterWidthFactor r*w i := by
    simp only [native, clusterUnion_embedTail, Finset.card_map]
    exact preparedClusterOr_support_width C U r γ hread i.val
  have hrd₀ (v : Fin n) : (Finset.univ.filter (fun i : J => v ∈ clusterUnion C (regular i))).card ≤ r :=
    (Finset.card_le_card_of_injOn (fun i : J => i.val)
      (t := Finset.univ.filter (fun i => v ∈ clusterUnion C (t i)))
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩)
      Subtype.val_injective.injOn).trans (preparedClusterOr_read C U r γ hread v)
  have hrd (v : Fin m) : (Finset.univ.filter (fun i : J => v ∈ clusterUnion native (regular i))).card ≤ r := by
    simp only [native,clusterUnion_embedTail]
    exact embedTail_read_supports e (fun i => clusterUnion C (regular i)) r hrd₀ v
  have hm : (∑ i, dyadicMass (w i)) ≤ mass := by
    let g := fun i : PreparedCluster C U r γ => dyadicMass (preparedClusterWidth C U r γ i)
    calc
      _ = ∑ i ∈ (Finset.univ : Finset J).map ⟨Subtype.val,Subtype.val_injective⟩, g i :=
        (Finset.sum_map _ _ g).symm
      _ ≤ ∑ i, g i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => (dyadicMass_pos _).le)
      _ ≤ _ := preparedCluster_width_mass C U r hγ hγ₁
  have hp (i : PreparedCluster C U r γ) : average (clusterOr native (t i)) ≤ 1/2 := by
    rw [average_clusterOr_embedTail]
    exact preparedClusterOr_probability C U r γ hread i
  have h := nativeLiftedMarkedWitness_rank hr (s := s) le_rfl (headAssignmentConjunction e head)
    short ℓ₀ ℓ (preparedShort_embed_fourth e C U hr hγ hγ₁ hread) R hR a₀
    (preparedDNFScale_bounds C U r γ hread) native exceptional regular
    (fun i => preparedClusterTerms_card C U r γ hread i.val)
    (fun i => preparedClusterTerms_card C U r γ hread i.val)
    (fun i => hp i.val) (fun i => hp i.val) w hmin hwidth hrd mass hm
    adj bag hself hbag sel marks hsel hmarks hsize order hcontig
  dsimp only at h
  let q := ⌈Real.exp (((dnfClusterWidthFactor r:ℝ)+1)*Real.log 2*T+mass)⌉₊
  let tail := Real.exp (-regularCutTilt r*T + preparedWitnessErrorOffset r K₀ γ)
  have hcA : Fintype.card A ≤ preparedShortCount r γ := by
    simpa only [A,Fintype.card_coe] using preparedShort_card C U r hγ hγ₁
  have hcE : Fintype.card E ≤ preparedExceptionCount r γ := preparedException_card C U r hγ hγ₁ hread
  have hs := preparedGridSize_le C U r γ
  have hRank : 2+2*(s+1)^2*shortCutRankBudget (Fintype.card A) ℓ₀ *
      exceptionalCutRankBudget (Fintype.card E) r ℓ*q ≤ preparedWitnessRank (Fintype.card N) r γ T := by
    unfold preparedWitnessRank
    change _ ≤ 2+2*(Fintype.card N+1)^2*shortCutRankBudget (preparedShortCount r γ) ℓ₀ *
      exceptionalCutRankBudget (preparedExceptionCount r γ) r ℓ*q
    gcongr
    · exact shortCutRankBudget_mono hcA _
    · exact exceptionalCutRankBudget_mono hcE _ _
  have hErr : 4*(((ℓ:ℝ)+1)^2*R^ℓ)*exceptionalCutNormBudget (Fintype.card E) ℓ*tail ≤
      preparedWitnessErrorScale r γ R * tail := by
    unfold preparedWitnessErrorScale
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (exceptionalCutNormBudget_mono hcE ℓ) (by positivity)) (Real.exp_pos _).le
  intro j hj hj'
  obtain ⟨M,hM,hε⟩ := h T j hj hj'
  exact ⟨M,hM.trans hRank,hε.trans hErr⟩

end
end LeanPapers.LowRankCuts
