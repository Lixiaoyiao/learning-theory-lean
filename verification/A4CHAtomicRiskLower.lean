import A4CHAtomicGridPrior

/-! The shared first-order risk lower cut holds in an atomic experiment
whenever a supported finite prior has sufficiently small Bayes accuracy. -/

open LeanPapers.DirectSums.Risk A4SectionRisk Lattice
open scoped bSet Flypitch Classical BigOperators

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem finiteBoolean_masks_cover {F : Type} [Fintype F] (P : F → B) :
    (⊤ : B) ≤ ⨆ mask : F → Bool, ⨅ i, if mask i then P i else (P i)ᶜ := by
  let e : Fin (Fintype.card F) ≃ F := (Fintype.equivFin F).symm
  let f (i : F) (b : Bool) : B := if b then P i else (P i)ᶜ
  have ht (i : F) : (⊤ : B) ≤ ⨆ b : Bool, f i b := by
    rw [iSup_bool_eq]
    exact (sup_compl_eq_top (x := P i)).ge
  refine ((le_iInf (fun j => ht (e j))).trans (finite_choice_cover (f ∘ e))).trans ?_
  apply iSup_le
  intro mask
  apply le_iSup_of_le (mask ∘ e.symm)
  apply le_iInf
  intro i
  simpa only [Equiv.apply_symm_apply,Function.comp_apply,f] using
    (iInf_le (fun j => f (e j) (mask j)) (e.symm i))

set_option maxHeartbeats 2200000 in
/-- The finite-prior Bayes lower bound forces membership in the actual
first-order risk lower cut. Quantification over all admissible named rules
is handled by a finite partition of the rule's atomwise successes. -/
theorem atomicNamedPrior_riskLower {Tr Te Θ O Y : Type}
    [Fintype Tr] [Fintype Te] [Fintype Θ] [Fintype O] [Fintype Y] [Nonempty Y]
    {Γ : B} (d : ModelRiskCutNames B) (arith : AtomicGridArithmetic d)
    (π : Law Θ) (t : Θ → bSet B) (train : Tr → bSet B) (test : Te → bSet B)
    (u : Tr → ℚ) (v : Te → ℚ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (huTotal : ∑ i, u i = 1) (hvTotal : ∑ i, v i = 1)
    (hTrain : d.training = atomicCarrier train) (hTest : d.testing = atomicCarrier test)
    (hTrainLaw : d.trainMeasure = atomicProbabilityGraph train (fun i => (u i:ℝ)))
    (hTestLaw : d.testMeasure = atomicProbabilityGraph test (fun i => (v i:ℝ)))
    (hTrainSep : ∀ i j, i ≠ j → (train i =ᴮ train j) = ⊥) (hTestSep : ∀ i j, i ≠ j → (test i =ᴮ test j) = ⊥)
    (obs : Tr → Te → Θ → O) (label : Tr → Te → Θ → Y) (a : O → bSet B) (y : Y → bSet B)
    (hSep : ∀ u v, u ≠ v → (y u =ᴮ y v) = ⊥)
    (hTargets : ∀ i, Γ ≤ t i ∈ᴮ d.targets)
    (hObs : Γ ≤ bSet.is_func d.obsGraph) (hLab : Γ ≤ bSet.is_func d.labelGraph)
    (hO : ∀ j k i, Γ ≤ bSet.pair (bSet.pair (t i) (bSet.pair (train j) (test k))) (a (obs j k i)) ∈ᴮ d.obsGraph)
    (hL : ∀ j k i, Γ ≤ bSet.pair (bSet.pair (t i) (bSet.pair (train j) (test k))) (y (label j k i)) ∈ᴮ d.labelGraph)
    (threshold q : ℚ) (hQ : Γ ≤ groundRatTag B q ∈ᴮ d.rationals)
    (hLess : Γ ≤ bSet.pair (groundRatTag B threshold) (groundRatTag B q) ∈ᴮ d.ratLess)
    (hBayes : atomicTestFirstBayes (rationalAtomLaw u hu huTotal) (rationalAtomLaw v hv hvTotal) π obs label < 1-(q:ℝ)) :
    Γ ≤ riskLowerValue d (groundRatTag B threshold) := by
  unfold riskLowerValue
  refine le_iSup_of_le (groundRatTag B q) (le_inf hQ (le_inf hLess (le_iInf fun rule => ?_)))
  rw [← deduction]
  let Δ := Γ ⊓ d.admissible rule
  let P (p : Tr × Te × Θ) := successAtValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier
    (t p.2.2) (train p.1) (test p.2.1)
  refine (le_inf le_rfl (le_top.trans (finiteBoolean_masks_cover P))).trans ?_
  rw [inf_iSup_eq']
  apply iSup_le
  intro chosen
  let Ξ := Δ ⊓ ⨅ p : Tr × Te × Θ, if chosen p then P p else (P p)ᶜ
  by_cases hz : Ξ = ⊥
  · change Ξ ≤ _
    rw [hz]
    exact bot_le
  have hΓ : Ξ ≤ Γ := inf_le_left.trans inf_le_left
  have hRule : Ξ ≤ bSet.is_func rule := inf_le_left.trans (inf_le_right.trans (inf_le_left.trans inf_le_left))
  let mask (j : Tr) (k : Te) (i : Θ) := chosen (j,k,i)
  have hMask (j : Tr) (k : Te) (i : Θ) : Ξ ≤ if mask j k i then
      successAtValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier (t i) (train j) (test k)
      else (successAtValue rule d.obsGraph d.labelGraph d.obsCarrier d.labelCarrier (t i) (train j) (test k))ᶜ :=
    inf_le_right.trans (iInf_le (fun p => if chosen p then P p else (P p)ᶜ) (j,k,i))
  obtain ⟨i,m,hm,hWitness⟩ := atomicNamedPrior_grid_witness hz d arith π rule t train test u v hu hv huTotal hvTotal
    hTrain hTest hTrainLaw hTestLaw hTrainSep hTestSep obs label a y hSep (hΓ.trans hObs) (hΓ.trans hLab) hRule
    (fun j k i => hΓ.trans (hO j k i)) (fun j k i => hΓ.trans (hL j k i)) mask hMask q hBayes
  have hmNe : Ξ ≤ ((bSet.of_nat m : bSet B) =ᴮ d.natZero)ᶜ := by
    rw [arith.natZero,bSet.of_nat_inj' (Nat.ne_of_gt hm),compl_bot]
    exact le_top
  exact le_iSup_of_le (t i) (le_inf (hΓ.trans (hTargets i))
    (le_iSup_of_le (bSet.of_nat m) (le_inf bSet.of_nat_mem_omega (le_inf hmNe hWitness))))

#print axioms atomicNamedPrior_riskLower

end A4CH
