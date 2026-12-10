import LeanPapers.LowRankCuts.EmbeddedWalshMask
import LeanPapers.LowRankCuts.PreparedWitnessData
import LeanPapers.LowRankCuts.NativeLiftedRank

/-! The masked prepared fiber is the expectation of its actual full-cube witness. -/

namespace LeanPapers.LowRankCuts
open scoped BigOperators Classical
open LeanPapers.DirectSums.Risk (Law)
noncomputable section

variable {H N P : Type*} [Fintype H] [DecidableEq H] [Fintype N] [DecidableEq N] [Fintype P]
variable {n m : ℕ}

def preparedGridSize (C : N → Conjunction (Fin n)) (U : Finset N) (r : ℕ) (γ : ℝ) : ℕ :=
  Fintype.card (PreparedExceptional C U r γ) + Fintype.card (PreparedRegular C U r γ)

theorem preparedGridSize_le (C : N → Conjunction (Fin n)) (U : Finset N) (r : ℕ) (γ : ℝ) :
    preparedGridSize C U r γ ≤ Fintype.card N := by
  unfold preparedGridSize
  rw [splitClusterIndex_card (preparedDNFRegular C U r γ)]
  exact preparedCluster_card C U r γ

def preparedLiftedWitness (e : H ⊕ Fin n ≃ Fin m) (head : Cube H)
    (C : N → Conjunction (Fin n)) (U : Finset N) (r : ℕ) (γ R : ℝ)
    (adj : Fin m → Fin m → Prop) (marks : Fin m → ℂ) : Cube (Fin m) → ℝ :=
  let native i := embedTailConjunction e (C i)
  let short i : Conjunction (Fin m) := native (i : ↥(preparedDNFShortTerms C U r γ)).val
  let exceptional (i : PreparedExceptional C U r γ) := preparedDNFClusterTerms C U r γ i.val
  let regular (i : PreparedRegular C U r γ) := preparedDNFClusterTerms C U r γ i.val
  let g (i : PreparedRegular C U r γ) := complexWalshExpansion (markedCliqueCoeff adj marks
    (fun u => (walshCoeff (centeredCluster native (regular i)) u : ℂ)))
  liftedSplitGridWitness (preparedGridSize C U r γ) (headAssignmentConjunction e head) short
    (dnfShortDegree r γ) (dnfLongDegree r γ) R (preparedDNFScale C U r γ : ℂ) native exceptional g

omit [Fintype H] [DecidableEq H] in
theorem embedTail_read_supports {J : Type*} [Fintype J] (e : H ⊕ Fin n ≃ Fin m)
    (S : J → Finset (Fin n)) (r : ℕ)
    (hread : ∀ x, (Finset.univ.filter (fun i => x ∈ S i)).card ≤ r) (v : Fin m) :
    (Finset.univ.filter (fun i => v ∈ (S i).map (tailEmbedding e))).card ≤ r := by
  obtain ⟨v,rfl⟩ := e.surjective v
  cases v with
  | inl v =>
    have h (i : J) (hi : i ∈ Finset.univ) : ¬e (.inl v) ∈ (S i).map (tailEmbedding e) := by
      intro hh
      obtain ⟨x,_,hx⟩ := Finset.mem_map.mp hh
      have he : (Sum.inr x : H ⊕ Fin n) = Sum.inl v := e.injective hx
      cases he
    rw [Finset.filter_false_of_mem h,Finset.card_empty]
    exact Nat.zero_le _
  | inr v =>
    have he (i : J) : e (.inr v) ∈ (S i).map (tailEmbedding e) ↔ v ∈ S i := by
      change tailEmbedding e v ∈ (S i).map (tailEmbedding e) ↔ _
      exact Finset.mem_map' (tailEmbedding e)
    have hF : (Finset.univ.filter (fun i => e (.inr v) ∈ (S i).map (tailEmbedding e))) =
        (Finset.univ.filter (fun i => v ∈ S i)) := by
      ext i
      simp only [Finset.mem_filter,he]
    rw [hF]
    exact hread v

private theorem preparedRegular_support_nonempty (C : N → Conjunction (Fin n)) (U : Finset N)
    (r : ℕ) (γ : ℝ) (i : PreparedCluster C U r γ) :
    (clusterUnion C (preparedDNFClusterTerms C U r γ i)).Nonempty := by
  obtain ⟨t,ht⟩ := preparedClusterTerms_nonempty C U r γ i
  have ht' := activeClusterTerms_subset (fun t => (C t).support)
    (longDNFTerms C (dnfShortWidth r γ) (dnfWidthCutoff (Fintype.card N) γ))
    (preparedDNFTerms C U r γ) (dnfCloseThreshold r) i ht
  have hw : dnfShortWidth r γ ≤ (C t).support.card :=
    (Finset.mem_filter.mp (Finset.mem_inter.mp ht').1).2.1
  have hpos : 0 < (C t).support.card :=
    (Nat.zero_lt_succ r).trans_le ((dnfShortWidth_ge r γ).trans hw)
  obtain ⟨v,hv⟩ := Finset.card_pos.mp hpos
  exact ⟨v,Finset.mem_biUnion.mpr ⟨t,ht,hv⟩⟩

/-- The expectation of the very same lifted witness used for the rank
certificate. The loss in correlation is exactly the head-fiber mass. -/
theorem preparedLiftedWitness_expect (e : H ⊕ Fin n ≃ Fin (m+1)) (head : Cube H)
    (C : N → Conjunction (Fin n)) (U : Finset N) (r : ℕ) (γ R : ℝ) (hR : R ≠ 0)
    (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ (C i).support)).card ≤ r)
    (adj : Fin (m+1) → Fin (m+1) → Prop) (f : Cube (Fin (m+1)) → ℝ) (p : Law P) (mark : P → ℂ)
    (hMark : ∀ b, 0 < b → b ≤ r → (∑ j, (p.mass j : ℂ) * mark j ^ b) = 1) :
    (Law.pi (fun _ : Fin (m+1) => p)).expect (fun σ =>
      correlation f (preparedLiftedWitness e head C U r γ R adj (fun v => mark (σ v) / (R : ℂ)))) =
      dyadicMass (Fintype.card H) *
        correlation (fun x => f (joinCube e head x)) (preparedDNFMasked C U r γ (tailGraph e adj)) := by
  let E := PreparedExceptional C U r γ
  let J := PreparedRegular C U r γ
  let s := preparedGridSize C U r γ
  let native (i : N) := embedTailConjunction e (C i)
  let terms := preparedDNFClusterTerms C U r γ
  let exceptional (i : E) := terms i.val
  let regular (i : J) := terms i.val
  let P₀ := shortConjunctionPolynomial (fun i : ↥(preparedDNFShortTerms C U r γ) => native i.val)
    (dnfShortDegree r γ)
  let a₀ := preparedDNFScale C U r γ
  let ℓ := dnfLongDegree r γ
  let f₀ (x : Cube (Fin (m+1))) := f x * indicator (headAssignmentConjunction e head).holds x
  let b : E ⊕ J → Cube (Fin (m+1)) → ℝ :=
    Sum.elim (fun i => walshCoeff (centeredCluster native (exceptional i)))
      (fun i => retainedRealModes (cliqueMode adj) (walshCoeff (centeredCluster native (regular i))))
  let g (σ : Fin (m+1) → P) (i : J) := complexWalshExpansion
    (markedCliqueCoeff adj (fun v => mark (σ v) / (R : ℂ))
      (fun u => (walshCoeff (centeredCluster native (regular i)) u : ℂ)))
  have hS (i : J) : (clusterUnion native (regular i)).Nonempty := by
    rw [clusterUnion_embedTail]
    obtain ⟨v,hv⟩ := preparedRegular_support_nonempty C U r γ i.val
    exact ⟨tailEmbedding e v,Finset.mem_map.mpr ⟨v,hv,rfl⟩⟩
  have hp (i : J) : average (clusterOr native (regular i)) ≤ 1/2 := by
    rw [average_clusterOr_embedTail]
    exact preparedClusterOr_probability C U r γ hread i.val
  have ht (v : Fin n) : (Finset.univ.filter (fun i : J => v ∈ clusterUnion C (regular i))).card ≤ r := by
    refine (Finset.card_le_card_of_injOn (fun i : J => i.val)
      (t := Finset.univ.filter (fun i => v ∈ clusterUnion C (terms i))) ?_
      Subtype.val_injective.injOn).trans (preparedClusterOr_read C U r γ hread v)
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  have hrd (v : Fin (m+1)) : (Finset.univ.filter (fun i => v ∈ clusterUnion native (regular i))).card ≤ r := by
    simp only [native,clusterUnion_embedTail]
    exact embedTail_read_supports e (fun i => clusterUnion C (regular i)) r ht v
  have he := nativeMarkedGridWitness_expected_correlation native exceptional regular hS hp r hrd adj p mark hMark
      ℓ R hR a₀ P₀ f₀
  dsimp only at he
  have hleft (σ : Fin (m+1) → P) :
      correlation f (preparedLiftedWitness e head C U r γ R adj (fun v => mark (σ v) / (R : ℂ))) =
        correlation f₀ (fun x => (gridWitness ℓ R (a₀ : ℂ) (fun y => (P₀ y : ℂ))
          (splitGridProduct native exceptional (g σ) : RootGridIndex s → Cube (Fin (m+1)) → ℂ) x).re) := by
    unfold correlation
    apply congrArg average
    funext x
    change f x*(indicator (headAssignmentConjunction e head).holds x * _) =
      (f x * indicator (headAssignmentConjunction e head).holds x)*_
    rw [mul_assoc]
  have hrhs (x : Cube (Fin (m+1))) :
      fiberClusterApproximant ℓ a₀ P₀ b x =
        preparedDNFMasked C U r γ (tailGraph e adj) (tailProjection e x) := by
    unfold preparedDNFMasked
    apply fiberClusterApproximant_transport (splitClusterIndex (preparedDNFRegular C U r γ))
    · exact shortConjunctionPolynomial_embedTail e _ _ _
    · intro i
      cases i with
      | inl i =>
        change realWalshExpansion (walshCoeff (centeredCluster native (exceptional i))) x =
          realWalshExpansion (retainedRealModes (clusterCliqueKeep (preparedDNFRegular C U r γ)
            (tailGraph e adj) i.val) (walshCoeff (centeredCluster C (exceptional i)))) (tailProjection e x)
        have hc (u : Cube (Fin n)) : clusterCliqueKeep (preparedDNFRegular C U r γ) (tailGraph e adj) i.val u := by
          intro hr
          exact (i.property hr).elim
        have he : retainedRealModes (clusterCliqueKeep (preparedDNFRegular C U r γ) (tailGraph e adj) i.val)
            (walshCoeff (centeredCluster C (exceptional i))) = walshCoeff (centeredCluster C (exceptional i)) := by
          funext u
          exact if_pos (hc u)
        rw [he]
        exact (walsh_inversion _ _).symm.trans ((centeredCluster_embedTail e C _ _).trans (walsh_inversion _ _))
      | inr i =>
        change realWalshExpansion (retainedRealModes (cliqueMode adj)
            (walshCoeff (centeredCluster native (regular i)))) x =
          realWalshExpansion (retainedRealModes (clusterCliqueKeep (preparedDNFRegular C U r γ)
            (tailGraph e adj) i.val) (walshCoeff (centeredCluster C (regular i)))) (tailProjection e x)
        have hc (u : Cube (Fin n)) : clusterCliqueKeep (preparedDNFRegular C U r γ) (tailGraph e adj) i.val u ↔
            cliqueMode (tailGraph e adj) u := ⟨fun h => h i.property,fun h _ => h⟩
        have he : retainedRealModes (clusterCliqueKeep (preparedDNFRegular C U r γ) (tailGraph e adj) i.val)
            (walshCoeff (centeredCluster C (regular i))) =
            retainedRealModes (cliqueMode (tailGraph e adj)) (walshCoeff (centeredCluster C (regular i))) := by
          funext u
          unfold retainedRealModes
          by_cases h : cliqueMode (tailGraph e adj) u
          · rw [if_pos ((hc u).mpr h),if_pos h]
          · rw [if_neg (mt (hc u).mp h),if_neg h]
        rw [he]
        exact embeddedMaskedClusterExpansion e adj C (regular i) x
  have hm : correlation f₀ (fiberClusterApproximant ℓ a₀ P₀ b) =
      dyadicMass (Fintype.card H)*correlation (fun x => f (joinCube e head x))
        (preparedDNFMasked C U r γ (tailGraph e adj)) := by
    unfold dyadicMass
    rw [← correlation_embeddedFiber e head f]
    unfold correlation
    apply congrArg average
    funext x
    rw [hrhs]
    exact mul_assoc _ _ _
  simp_rw [hleft]
  exact he.trans hm

end
end LeanPapers.LowRankCuts
