import A4CHAtomicExperiment

/-! Independent finite products in the actual named atomic experiment.
The supported product prior has the exact product Bayes value. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.FinitePrior A4SectionRisk Lattice
open scoped bSet Flypitch Classical BigOperators

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

def atomicTupleName : (r : ℕ) → (Fin r → bSet B) → bSet B
  | 0, _ => ∅
  | r+1, f => bSet.pair (f 0) (atomicTupleName r (f ∘ Fin.succ))

private theorem atomicTupleName_component_eq (r : ℕ) (f g : Fin r → bSet B) (i : Fin r) :
    (atomicTupleName r f =ᴮ atomicTupleName r g) ≤ (f i =ᴮ g i) := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ r ih =>
    have h := bSet.pair_eq_pair_iff.mp (show (atomicTupleName (r+1) f =ᴮ atomicTupleName (r+1) g) ≤
      bSet.pair (f 0) (atomicTupleName r (f ∘ Fin.succ)) =ᴮ
        bSet.pair (g 0) (atomicTupleName r (g ∘ Fin.succ)) from le_rfl)
    induction i using Fin.cases with
    | zero => exact h.1
    | succ i => exact h.2.trans (ih _ _ i)

def iidAtomicNames {F : Type} (r : ℕ) (x : F → bSet B) (p : Fin r → F) : bSet B :=
  atomicTupleName r (x ∘ p)

theorem iidAtomicNames_separated {F : Type} (r : ℕ) (x : F → bSet B)
    (hSep : ∀ a b, a ≠ b → (x a =ᴮ x b) = ⊥) :
    ∀ p q, p ≠ q → (iidAtomicNames r x p =ᴮ iidAtomicNames r x q) = ⊥ := by
  intro p q hpq
  obtain ⟨i,hi⟩ := not_forall.mp (fun h => hpq (funext h))
  exact le_antisymm ((atomicTupleName_component_eq r (x ∘ p) (x ∘ q) i).trans_eq (hSep _ _ hi)) bot_le

def iidAtomicWeights {F : Type} (r : ℕ) (w : F → ℚ) (p : Fin r → F) : ℚ :=
  ∏ i, w (p i)

theorem iidAtomicWeights_nonneg {F : Type} (r : ℕ) (w : F → ℚ) (hw : ∀ x, 0 ≤ w x) :
    ∀ p, 0 ≤ iidAtomicWeights r w p :=
  fun _ => Finset.prod_nonneg fun _ _ => hw _

theorem iidAtomicWeights_sum {F : Type} [Fintype F] (r : ℕ) (w : F → ℚ) (hw : ∑ i, w i = 1) :
    ∑ p, iidAtomicWeights r w p = 1 := by
  unfold iidAtomicWeights
  rw [← Fintype.prod_sum (fun (_ : Fin r) (x : F) => w x)]
  simp only [hw,Finset.prod_const_one]

theorem rationalAtomLaw_iid {F : Type} [Fintype F] (r : ℕ) (w : F → ℚ) (hW : ∀ i, 0 ≤ w i) (hTot : ∑ i, w i = 1) :
    rationalAtomLaw (iidAtomicWeights r w) (iidAtomicWeights_nonneg r w hW) (iidAtomicWeights_sum r w hTot) =
      Law.pi (fun _ : Fin r => rationalAtomLaw w hW hTot) := by
  ext p
  change (iidAtomicWeights r w p : ℝ) = ∏ i, (w (p i):ℝ)
  unfold iidAtomicWeights
  push_cast
  rfl

variable {Tr Te Θ O Y : Type} [Fintype Tr] [Fintype Te] [Fintype Θ] [Fintype O] [Fintype Y] [Nonempty Y]

def iidPointData {W : Type} (r : ℕ) (f : Tr → Te → Θ → W)
    (t : Fin r → Tr) (x : Fin r → Te) (θ : Fin r → Θ) (i : Fin r) : W :=
  f (t i) (x i) (θ i)

/-- The Bayes value in test-first order factors over independent atomic
training and test draws and an independent product prior. -/
theorem atomicTestFirstBayes_iid (r : ℕ) (train : Law Tr) (test : Law Te) (π : Law Θ)
    (obs : Tr → Te → Θ → O) (lab : Tr → Te → Θ → Y) :
    atomicTestFirstBayes (Law.pi (fun _ : Fin r => train)) (Law.pi (fun _ : Fin r => test))
      (Law.pi (fun _ : Fin r => π)) (iidPointData r obs) (iidPointData r lab) =
      (atomicTestFirstBayes train test π obs lab)^r := by
  have hFactor (s : Fin r → Tr) (x : Fin r → Te) :
      bayesAccuracy (pointExperiment (iidPointData r obs s x) (iidPointData r lab s x)) (Law.pi (fun _ : Fin r => π)) =
        ∏ i, bayesAccuracy (pointExperiment (obs (s i) (x i)) (lab (s i) (x i))) π := by
    unfold iidPointData
    rw [pointExperiment_product,bayesAccuracy_product]
  unfold atomicTestFirstBayes
  simp_rw [hFactor]
  have hInner (s : Fin r → Tr) :
      (Law.pi (fun _ : Fin r => test)).expect
        (fun x => ∏ i, bayesAccuracy (pointExperiment (obs (s i) (x i)) (lab (s i) (x i))) π) =
        ∏ i : Fin r, test.expect (fun x => bayesAccuracy (pointExperiment (obs (s i) x) (lab (s i) x)) π) :=
    Law.expect_pi (fun _ : Fin r => test)
      (fun i x => bayesAccuracy (pointExperiment (obs (s i) x) (lab (s i) x)) π)
  simp_rw [hInner]
  rw [Law.expect_pi (fun _ : Fin r => train)
    (fun _ s => test.expect (fun x => bayesAccuracy (pointExperiment (obs s x) (lab s x)) π))]
  simp only [Finset.prod_const,Fintype.card_fin,Finset.card_univ]

set_option maxHeartbeats 1300000 in
/-- The exact iid Bayes power bounds the risk of every admissible named
rule in the actual atomic product experiment. -/
theorem namedAtomicExperiment_iid_riskLower {Γ : B} (d : ModelRiskCutNames B) (r : ℕ)
    (π : Law Θ) (t : Θ → bSet B) (train : Tr → bSet B) (test : Te → bSet B)
    (u : Tr → ℚ) (v : Te → ℚ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (huTotal : ∑ i, u i = 1) (hvTotal : ∑ i, v i = 1)
    (hTrainSep : ∀ i j, i ≠ j → (train i =ᴮ train j) = ⊥)
    (hTestSep : ∀ i j, i ≠ j → (test i =ᴮ test j) = ⊥)
    (obs : Tr → Te → Θ → O) (label : Tr → Te → Θ → Y) (a : O → bSet B) (y : Y → bSet B)
    (hSep : ∀ u v, u ≠ v → (y u =ᴮ y v) = ⊥)
    (hTargets : ∀ i, Γ ≤ iidAtomicNames r t i ∈ᴮ d.targets)
    (hObs : Γ ≤ bSet.is_func d.obsGraph) (hLab : Γ ≤ bSet.is_func d.labelGraph)
    (hO : ∀ j k i, Γ ≤ bSet.pair
      (bSet.pair (iidAtomicNames r t i) (bSet.pair (iidAtomicNames r train j) (iidAtomicNames r test k)))
      (iidAtomicNames r a (iidPointData r obs j k i)) ∈ᴮ d.obsGraph)
    (hL : ∀ j k i, Γ ≤ bSet.pair
      (bSet.pair (iidAtomicNames r t i) (bSet.pair (iidAtomicNames r train j) (iidAtomicNames r test k)))
      (iidAtomicNames r y (iidPointData r label j k i)) ∈ᴮ d.labelGraph)
    (threshold q : ℚ) (hQ : threshold < q)
    (hBayes : (atomicTestFirstBayes (rationalAtomLaw u hu huTotal) (rationalAtomLaw v hv hvTotal) π obs label)^r
      < 1-(q:ℝ)) :
    Γ ≤ riskLowerValue (namedAtomicExperiment d (iidAtomicNames r train) (iidAtomicNames r test)
      (iidAtomicWeights r u) (iidAtomicWeights r v)) (groundRatTag B threshold) := by
  refine namedAtomicExperiment_riskLower d (Law.pi (fun _ : Fin r => π)) (iidAtomicNames r t)
    (iidAtomicNames r train) (iidAtomicNames r test) (iidAtomicWeights r u) (iidAtomicWeights r v)
    (iidAtomicWeights_nonneg r u hu) (iidAtomicWeights_nonneg r v hv)
    (iidAtomicWeights_sum r u huTotal) (iidAtomicWeights_sum r v hvTotal)
    (iidAtomicNames_separated r train hTrainSep) (iidAtomicNames_separated r test hTestSep)
    (iidPointData r obs) (iidPointData r label) (iidAtomicNames r a) (iidAtomicNames r y)
    (iidAtomicNames_separated r y hSep) hTargets hObs hLab hO hL threshold q hQ ?_
  rw [rationalAtomLaw_iid,rationalAtomLaw_iid,atomicTestFirstBayes_iid]
  exact hBayes

#print axioms iidAtomicNames_separated
#print axioms rationalAtomLaw_iid
#print axioms atomicTestFirstBayes_iid
#print axioms namedAtomicExperiment_iid_riskLower

end A4CH
