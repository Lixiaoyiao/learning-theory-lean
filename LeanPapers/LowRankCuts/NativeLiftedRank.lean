import LeanPapers.LowRankCuts.LiftedDNFWitness
import LeanPapers.LowRankCuts.DNFMaskParameters

/-! The native long-cluster envelopes in the lifted cut-rank estimate. -/

namespace LeanPapers.LowRankCuts
open scoped BigOperators Classical
noncomputable section

variable {A E J N : Type*} [Fintype A] [Fintype E] [Fintype J] [DecidableEq N]

def nativeTiltCount (r : ℕ) : ℕ := 3*2^r+(2^r)^2

theorem nativeTiltCount_le {K : Type*} [Fintype K] {r : ℕ} (h : Fintype.card K ≤ 2^r) :
    Fintype.card (TiltEnvelopeIndex K) ≤ nativeTiltCount r := by
  simp only [TiltEnvelopeIndex, Fintype.card_sum, Fintype.card_prod, nativeTiltCount, pow_two]
  have ht := Nat.mul_le_mul h h
  omega

/-- The full witness has bounded rank and error on each cut along the same
bag order. The envelope is obtained directly from actual conjunctions. -/
theorem nativeLiftedMarkedWitness_rank {n r K₀ s : ℕ} (hr : 0 < r)
    (hs : Fintype.card E+Fintype.card J ≤ s) (head : Conjunction (Fin n))
    (short : A → Conjunction (Fin n)) (ℓ₀ ℓ : ℕ)
    (hshort : average (fun x => ((∏ i, (1-indicator (short i).holds x)) - shortConjunctionPolynomial short ℓ₀ x)^4) ≤ 1)
    (R : ℝ) (hR : 1 ≤ R) (a₀ : ℝ) (ha₀ : 0 ≤ a₀ ∧ a₀ ≤ 1)
    (native : N → Conjunction (Fin n)) (exceptional : E → Finset N) (regular : J → Finset N)
    (hecard : ∀ i, (exceptional i).card ≤ r) (hregcard : ∀ i, (regular i).card ≤ r)
    (hep : ∀ i, average (clusterOr native (exceptional i)) ≤ 1/2)
    (hregp : ∀ i, average (clusterOr native (regular i)) ≤ 1/2)
    (w : J → ℕ) (hw : ∀ i t, t ∈ regular i → w i ≤ (native t).support.card)
    (hwidth : ∀ i, (clusterUnion native (regular i)).card ≤ dnfClusterWidthFactor r*w i)
    (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ clusterUnion native (regular i))).card ≤ r)
    (massBudget : ℝ) (hmass : (∑ i, dyadicMass (w i)) ≤ massBudget)
    (adj : Fin n → Fin n → Prop) (bag : Fin n → Finset (Fin n))
    (hself : ∀ v, v ∈ bag v) (hbag : ∀ u v, adj u v → v ∈ bag u)
    (sel : Finset (Fin n)) (marks : Fin n → ℂ) (hsel : ∀ v, marks v ≠ 0 → v ∈ sel)
    (hmarks : ∀ v, ‖marks v‖ ≤ 1)
    (hsize : ∀ b : BagComponent bag sel, (bagComponentCenters bag sel b).card ≤ K₀)
    (order : Equiv.Perm (Fin n))
    (hcontig : ∀ b : BagComponent bag sel,
      contiguousBlock (fun x => (order x).val) (componentBagUnion bag sel b)) :
    let g (i : J) := complexWalshExpansion (markedCliqueCoeff adj marks
      (fun u => (walshCoeff (centeredCluster native (regular i)) u : ℂ)))
    let v := liftedSplitGridWitness s head short ℓ₀ ℓ R (a₀ : ℂ) native exceptional g
    ∀ T : ℝ,
      let q := ⌈Real.exp (((dnfClusterWidthFactor r:ℝ)+1)*Real.log 2*T+massBudget)⌉₊
      let Btail := Real.exp (-regularCutTilt r*T + localCutMomentConstant (4*r) (nativeTiltCount r) 2 *
        (massBudget+K₀*r)/(4*(r:ℝ)))
      HasLowRankCuts order.symm v (2+2*(s+1)^2*shortCutRankBudget (Fintype.card A) ℓ₀*
        exceptionalCutRankBudget (Fintype.card E) r ℓ*q)
        (4*(((ℓ:ℝ)+1)^2*R^ℓ)*exceptionalCutNormBudget (Fintype.card E) ℓ*Btail) := by
  let K (i : J) := ↥((regular i).powerset.erase ∅)
  let B (i : J) (k : K i) := clusterUnion native k.val
  let c (i : J) (_ : K i) : ℝ := 2
  let a (i : J) (u : Cube (Fin n)) : ℂ := walshCoeff (centeredCluster native (regular i)) u
  let S (i : J) := clusterUnion native (regular i)
  have hCoeff (i : J) (u : Cube (Fin n)) : ‖a i u‖ ≤ ∑ k, c i k * envelopeCoeff (B i k) u := by
    rw [show ‖a i u‖ = |walshCoeff (centeredCluster native (regular i)) u| by simp [a,Real.norm_eq_abs]]
    rw [Finset.univ_eq_attach]
    exact (centeredCluster_admissible native (regular i) (hregp i) u).trans_eq
      (Finset.sum_attach _ (fun t => 2*envelopeCoeff (clusterUnion native t) u)).symm
  have hSub (i : J) (k : K i) : B i k ⊆ S i := by
    intro v hv
    obtain ⟨t,ht,hv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_biUnion.mpr ⟨t,Finset.mem_powerset.mp (Finset.mem_erase.mp k.property).2 ht,hv⟩
  have hMin (i : J) (k : K i) : w i ≤ (B i k).card := by
    obtain ⟨t,ht⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp k.property).1
    exact (hw i t (Finset.mem_powerset.mp (Finset.mem_erase.mp k.property).2 ht)).trans
      (Finset.card_le_card (fun v hv => Finset.mem_biUnion.mpr ⟨t,ht,hv⟩))
  have hCount (i : J) : Fintype.card (TiltEnvelopeIndex (K i)) ≤ nativeTiltCount r := by
    apply nativeTiltCount_le
    rw [Fintype.card_coe]
    exact (Finset.card_le_card (Finset.erase_subset _ _)).trans
      ((Finset.card_powerset _).le.trans (Nat.pow_le_pow_right (by decide) (hregcard i)))
  have hScale : ‖(a₀ : ℂ)‖ ≤ 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg ha₀.1] using ha₀.2
  exact liftedMarkedWitness_hasLowRankCuts_for_order hr hs head short ℓ₀ ℓ hshort R hR _ hScale
    native exceptional hecard hep adj bag hself hbag sel marks hsel hmarks hsize a B c (C := 2)
    zero_le_two (fun _ _ => zero_le_two) (fun _ _ => le_rfl) hCoeff S hSub hread w hMin hwidth hCount hmass order hcontig

end
end LeanPapers.LowRankCuts
