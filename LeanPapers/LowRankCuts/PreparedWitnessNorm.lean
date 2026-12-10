import LeanPapers.LowRankCuts.PreparedNativeWitness

/-! The uniform norm bound for the complete prepared witness, before testing
the size of the sampled bag components. -/

namespace LeanPapers.LowRankCuts
open scoped BigOperators Classical
noncomputable section

variable {H N : Type*} [Fintype H] [DecidableEq H] [Fintype N] [DecidableEq N]
variable {n m : ℕ}

def preparedWitnessNormBudget (r : ℕ) (γ R : ℝ) : ℝ :=
  1+4*((((dnfLongDegree r γ : ℕ):ℝ)+1)^2*R^dnfLongDegree r γ)*dnfIndependentL4 r γ

theorem preparedWitnessNorm_positive (r : ℕ) (γ R : ℝ) (hR : 1 ≤ R) :
    0 < preparedWitnessNormBudget r γ R := by unfold preparedWitnessNormBudget dnfIndependentL4; positivity

theorem preparedWitnessNorm_ge_one (r : ℕ) (γ R : ℝ) (hR : 1 ≤ R) :
    1 ≤ preparedWitnessNormBudget r γ R := by
  unfold preparedWitnessNormBudget dnfIndependentL4
  exact le_add_of_nonneg_right (by positivity)

private def cliqueMarkerMultiplier (adj : Fin m → Fin m → Prop) (marks : Fin m → ℂ)
    (u : Cube (Fin m)) : ℂ :=
  if h : (modeSupport u).Nonempty then
    if cliqueMode adj u then marks ((modeSupport u).min' h) else 0
  else 0

private theorem cliqueMarkerMultiplier_norm (adj : Fin m → Fin m → Prop) (marks : Fin m → ℂ)
    (hmarks : ∀ v, ‖marks v‖ ≤ 1) (u : Cube (Fin m)) :
    ‖cliqueMarkerMultiplier adj marks u‖ ≤ 1 := by
  unfold cliqueMarkerMultiplier
  split
  · split
    · exact hmarks _
    · simp
  · simp

private theorem cliqueMarkerMultiplier_apply (adj : Fin m → Fin m → Prop) (marks : Fin m → ℂ)
    (a : Cube (Fin m) → ℂ) (u : Cube (Fin m)) :
    cliqueMarkerMultiplier adj marks u * a u = markedCliqueCoeff adj marks a u := by
  unfold cliqueMarkerMultiplier markedCliqueCoeff
  split <;> simp_all

omit [DecidableEq N] in
theorem preparedShort_embed_fourth (e : H ⊕ Fin n ≃ Fin m)
    (C : N → Conjunction (Fin n)) (U : Finset N) {r : ℕ} (hr : 0 < r)
    {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ (C i).support)).card ≤ r) :
    let short := fun i : ↥(preparedDNFShortTerms C U r γ) => embedTailConjunction e (C i.val)
    average (fun x => ((∏ i, (1-indicator (short i).holds x)) -
      shortConjunctionPolynomial short (dnfShortDegree r γ) x)^4) ≤ 1 := by
  let A := ↥(preparedDNFShortTerms C U r γ)
  let tail (i : A) := C i.val
  have hi (i : A) (x : Cube (Fin m)) :
      indicator (embedTailConjunction e (tail i)).holds x =
        indicator (tail i).holds (tailProjection e x) := by
    unfold indicator
    by_cases h : (tail i).holds (tailProjection e x) <;>
      simp only [embedTailConjunction_holds, h, if_true, if_false]
  change average (fun x => ((∏ i : A, (1-indicator (embedTailConjunction e (tail i)).holds x)) -
    shortConjunctionPolynomial (fun i => embedTailConjunction e (tail i)) (dnfShortDegree r γ) x)^4) ≤ 1
  simp only [hi, shortConjunctionPolynomial_embedTail]
  exact (average_tailProjection e _).le.trans (preparedShort_fourth_le C U hr hγ hγ₁ hread)

theorem preparedLiftedWitness_norm (e : H ⊕ Fin n ≃ Fin m) (head : Cube H)
    (C : N → Conjunction (Fin n)) (U : Finset N) {r : ℕ} (hr : 0 < r)
    {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (R : ℝ) (hR : 1 ≤ R)
    (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ (C i).support)).card ≤ r)
    (adj : Fin m → Fin m → Prop) (marks : Fin m → ℂ) (hmarks : ∀ v, ‖marks v‖ ≤ 1) :
    l2Norm (preparedLiftedWitness e head C U r γ R adj marks) ≤ preparedWitnessNormBudget r γ R := by
  let E := PreparedExceptional C U r γ
  let J := PreparedRegular C U r γ
  let t := preparedDNFClusterTerms C U r γ
  let w := preparedClusterWidth C U r γ
  let index : E ⊕ J ≃ PreparedCluster C U r γ := splitClusterIndex (preparedDNFRegular C U r γ)
  let native (i : N) := embedTailConjunction e (C i)
  let exceptional (i : E) := t i.val
  let regular (i : J) := t i.val
  let terms := Sum.elim exceptional regular
  let short := fun i : ↥(preparedDNFShortTerms C U r γ) => embedTailConjunction e (C i.val)
  let a₀ := preparedDNFScale C U r γ
  let ℓ := dnfLongDegree r γ
  let s := preparedGridSize C U r γ
  have ht (i : E ⊕ J) : terms i = t (index i) := by cases i <;> rfl
  have hdis (i j : E ⊕ J) (hne : i ≠ j) : Disjoint (terms i) (terms j) := by
    rw [ht,ht]
    exact preparedClusterTerms_disjoint C U r γ _ _ (fun h => hne (index.injective h))
  have hprob (i : E ⊕ J) : average (clusterOr native (terms i)) ≤ 1/2 := by
    rw [ht, average_clusterOr_embedTail]
    exact preparedClusterOr_probability C U r γ hread (index i)
  have hrd (v : Fin m) : ((Finset.univ.biUnion terms).filter (fun i => v ∈ (native i).support)).card ≤ r :=
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans
      (embedTail_read_supports e (fun i => (C i).support) r hread v)
  have hcount (i : E ⊕ J) :
      2*(((terms i).powerset.erase ∅).card:ℝ) ≤ dnfEnvelopeNorm r := by
    rw [ht]
    have hc := (Finset.card_le_card (Finset.erase_subset (∅ : Finset N) (t (index i)).powerset)).trans
      ((Finset.card_powerset (t (index i))).le.trans
        (Nat.pow_le_pow_right (by decide) (preparedClusterTerms_card C U r γ hread (index i))))
    unfold dnfEnvelopeNorm
    exact_mod_cast Nat.mul_le_mul_left 2 hc
  have hmass : (∑ i : E ⊕ J, ∑ U' ∈ (terms i).powerset.erase ∅,
      ((2:ℝ)^((clusterUnion native U').card))⁻¹) ≤ dnfEnvelopeMass r γ := by
    have he (U' : Finset N) : (clusterUnion native U').card = (clusterUnion C U').card := by
      simp only [native,clusterUnion_embedTail,Finset.card_map]
    simp only [he,ht]
    change (∑ i : E ⊕ J, ∑ U' ∈ (t (index i)).powerset.erase ∅, dyadicMass (clusterUnion C U').card) ≤ _
    rw [index.sum_comp (fun i => ∑ U' ∈ (t i).powerset.erase ∅, dyadicMass (clusterUnion C U').card)]
    refine (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
      cluster_envelope_mass_le_minWidth C (t i) (preparedClusterTerms_card C U r γ hread i)
        (fun j hj => preparedCluster_width_min C U r γ i j hj))).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (preparedCluster_width_mass C U r hγ hγ₁) (by positivity)
  let g (i : J) := complexWalshExpansion (markedCliqueCoeff adj marks
    (fun u => (walshCoeff (centeredCluster native (regular i)) u : ℂ)))
  have hgrid (k : RootGridIndex s) :
      average (fun x => ‖splitGridProduct native exceptional g k x‖^4) ≤ dnfIndependentL4 r γ ^ 4 := by
    have h := splitGridProduct_fourthMoment (s := s) hr native exceptional regular hdis hrd hprob
      (fun _ => cliqueMarkerMultiplier adj marks) (fun _ => cliqueMarkerMultiplier_norm adj marks hmarks)
      (by unfold dnfEnvelopeNorm; positivity) hcount hmass k
    dsimp only at h
    let mask (u : Cube (Fin m)) := cliqueMarkerMultiplier adj marks u
    have hG : (fun i => complexWalshExpansion (fun u => mask u *
        (walshCoeff (centeredCluster native (regular i)) u : ℂ))) = g := by
      funext i
      unfold g
      apply congrArg complexWalshExpansion
      funext u
      exact cliqueMarkerMultiplier_apply adj marks (fun v => (walshCoeff (centeredCluster native (regular i)) v : ℂ)) u
    change average (fun x => ‖splitGridProduct native exceptional
      (fun i => complexWalshExpansion (fun u => mask u * (walshCoeff (centeredCluster native (regular i)) u : ℂ)))
      k x‖^4) ≤ _ at h
    rw [hG] at h
    exact h.trans (dnfIndependentL4_exact r γ).le
  have ha₀ := preparedDNFScale_bounds C U r γ hread
  have ha : ‖(a₀:ℂ)‖ ≤ 1 := by simpa [a₀,Real.norm_eq_abs,abs_of_nonneg ha₀.1] using ha₀.2
  exact liftedSplitGridWitness_norm_le (headAssignmentConjunction e head) short (dnfShortDegree r γ) ℓ
    (preparedShort_embed_fourth e C U hr hγ hγ₁ hread) R hR _ ha native exceptional g _
    (Real.exp_pos _).le hgrid

end
end LeanPapers.LowRankCuts
