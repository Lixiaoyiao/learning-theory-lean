import LeanPapers.DirectSums.Risk.FixedMarginalCofullProductRisk

/-! The exact single-task risk with an independent seed. -/

namespace LeanPapers.DirectSums.Risk.CofullMarker

open Set MeasureTheory Classical
open scoped ENNReal

noncomputable section

local instance measurableSpaceFixedMarginalCofullSeededSingle : MeasurableSpace G :=
  fixedMarginalCofullIdeal.space

/-- The seed-averaged scalar loss of a marked single-task rule at a
fixed training sample. -/
def seededSingleTestLoss {n : ℕ} (ν : MarkedSeedLaw)
    (A : ν.Seed → (Fin n → Record) → Point → Label)
    (t : Target) (x : Fin n → Point) : ℝ :=
  letI := ν.space
  ∫ ω, markedTestLoss (A ω) t x ∂ν.law

/-- Targetwise admissibility for the two scalar integrations of a
marked single-task learner with an independent seed. -/
def SeededSingleAdmissible {n : ℕ} (ν : MarkedSeedLaw)
    (A : ν.Seed → (Fin n → Record) → Point → Label) : Prop :=
  (∀ t x, letI := ν.space; AEMeasurable (fun ω => markedTestLoss (A ω) t x) ν.law) ∧
  ∀ t, AEMeasurable (seededSingleTestLoss ν A t) (Measure.pi (fun _ : Fin n => marginal))

private def singleRow {n : ℕ} (x : Fin 1 × Fin n → Point) : Fin n → Point :=
  fun i => x (0,i)

private theorem singleRow_measurable (n : ℕ) : Measurable (singleRow (n := n)) :=
  measurable_pi_iff.mpr (fun i => measurable_pi_apply (0,i))

private theorem singleRow_map (n : ℕ) :
    (markedProductTrain 1 n).map singleRow = Measure.pi (fun _ : Fin n => marginal) := by
  let e : Fin 1 × Fin n ≃ Fin n := Equiv.uniqueProd (Fin n) (Fin 1)
  have he : (MeasurableEquiv.piCongrLeft (fun _ : Fin n => Point) e :
      (Fin 1 × Fin n → Point) → (Fin n → Point)) = singleRow := by
    funext x i
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    change x j = x (0,e j)
    exact congrArg x (Prod.ext (Subsingleton.elim _ _) rfl)
  rw [← he,markedProductTrain]
  exact Measure.pi_map_piCongrLeft e (fun _ => marginal)

private def liftSingleRule {n : ℕ} (A : (Fin n → Record) → Point → Label) :
    MarkedProductLearner 1 n :=
  fun S q j => A (S 0) (q j)

private theorem singleRule_productTestLoss {n : ℕ} (A : (Fin n → Record) → Point → Label)
    (targets : Fin 1 → Target) (x : Fin 1 × Fin n → Point) :
    markedProductTestLoss (liftSingleRule A) targets x = markedTestLoss A (targets 0) (singleRow x) := by
  unfold markedProductTestLoss markedTestLoss vectorTestError vectorTargetLabel liftSingleRule
  let T := {q | A (fun i => trainingRecord (targets 0) (singleRow x i)) q ≠
    targetLabel (targets 0) q}
  have he : {q : Fin 1 → Point |
      (fun j => A (trainingColumns targets (fun j i => x (j,i)) 0) (q j)) ≠
        (fun j => targetLabel (targets j) (q j))} = univ.pi (fun _ => T) := by
    ext q
    change (fun j => A (trainingColumns targets (fun j i => x (j,i)) 0) (q j)) ≠
      (fun j => targetLabel (targets j) (q j)) ↔ q ∈ univ.pi (fun _ => T)
    constructor
    · intro h j _
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      intro hEq
      apply h
      funext j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      exact hEq
    · intro h he
      exact h 0 (mem_univ _) (congrFun he 0)
  rw [he,Measure.pi_pi]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_one,T]

private theorem seededSingle_productTestLoss {n : ℕ} (ν : MarkedSeedLaw)
    (A : ν.Seed → (Fin n → Record) → Point → Label) (t : Fin 1 → Target)
    (x : Fin 1 × Fin n → Point) :
    seededProductTestLoss ν (fun ω => liftSingleRule (A ω)) t x =
      seededSingleTestLoss ν A (t 0) (singleRow x) := by
  letI := ν.space
  unfold seededProductTestLoss seededSingleTestLoss
  simp_rw [singleRule_productTestLoss]

/-- The seeded product lower bound at one coordinate is the original
single-task lower bound on the marked iid experiment. -/
theorem markedSeededSingleRisk_lower {n : ℕ} (ν : MarkedSeedLaw)
    (A : ν.Seed → (Fin n → Record) → Point → Label) (hA : SeededSingleAdmissible ν A) :
    ∃ t, (1/2 : ℝ)^n*(1/2) ≤
      ∫ x, seededSingleTestLoss ν A t x ∂Measure.pi (fun _ : Fin n => marginal) := by
  have hSeeded : SeededProductAdmissible ν (fun ω => liftSingleRule (A ω)) := by
    constructor
    · intro t x
      simp only [singleRule_productTestLoss]
      exact hA.1 (t 0) (singleRow x)
    · intro t
      rw [show seededProductTestLoss ν (fun ω => liftSingleRule (A ω)) t =
          (fun x => seededSingleTestLoss ν A (t 0) (singleRow x)) from
        funext (seededSingle_productTestLoss ν A t)]
      have hM : AEMeasurable (seededSingleTestLoss ν A (t 0))
          ((markedProductTrain 1 n).map singleRow) := by
        rw [singleRow_map]
        exact hA.2 (t 0)
      exact hM.comp_measurable (singleRow_measurable n)
  obtain ⟨t,ht⟩ := markedSeededProductRisk_lower ν (fun ω => liftSingleRule (A ω)) hSeeded
  refine ⟨t 0,?_⟩
  have hM : AEMeasurable (seededSingleTestLoss ν A (t 0))
      ((markedProductTrain 1 n).map singleRow) := by
    rw [singleRow_map]
    exact hA.2 (t 0)
  simp_rw [seededSingle_productTestLoss] at ht
  rw [← integral_map (singleRow_measurable n).aemeasurable hM.aestronglyMeasurable,singleRow_map] at ht
  exact ht

private theorem singlePrediction_loss_aemeasurable (n : ℕ) (t : Target) :
    AEMeasurable (markedTestLoss (singlePrediction (n := n)) t)
      (Measure.pi (fun _ : Fin (n+1) => marginal)) := by
  have hEq : markedTestLoss singlePrediction t =
      (markerFree (n+1)).indicator (fun _ => (1/2 : ℝ)) := by
    funext x
    by_cases hx : x ∈ markerFree (n+1)
    · obtain ⟨u,_,he⟩ := singlePrediction_of_markerFree t hx
      unfold markedTestLoss
      rw [he,guessFromOrdinary_error,indicator_of_mem hx,ENNReal.toReal_div]
      norm_num
    · have hM : ∃ i, x i = .inr () := by
        by_contra! h
        apply hx
        intro i _
        cases he : x i with
        | inl u => exact ⟨u,rfl⟩
        | inr u => cases u; exact False.elim (h i he)
      unfold markedTestLoss
      rw [singlePrediction_of_marker t hM,indicator_of_notMem hx]
      simp
  rw [hEq]
  exact (measurable_const.indicator (markerFree_measurable _)).aemeasurable

/-- Minimax single-task risk over deterministic rules with an arbitrary
independent probability seed. -/
def markedSeededSingleMinimax (n : ℕ) : ℝ :=
  sInf {e | ∃ (ν : MarkedSeedLaw) (A : ν.Seed → (Fin n → Record) → Point → Label),
    SeededSingleAdmissible ν A ∧
    ∀ t, ∫ x, seededSingleTestLoss ν A t x ∂Measure.pi (fun _ : Fin n => marginal) ≤ e}

/-- The original marked single-task minimax value is unchanged by
allowing an independent seed. -/
theorem markedSeededSingleMinimax_exact (n : ℕ) :
    markedSeededSingleMinimax (n+1) = (1/2 : ℝ)^(n+1)*(1/2) := by
  let S : Set ℝ := {e | ∃ (ν : MarkedSeedLaw)
      (A : ν.Seed → (Fin (n+1) → Record) → Point → Label),
    SeededSingleAdmissible ν A ∧
    ∀ t, ∫ x, seededSingleTestLoss ν A t x ∂Measure.pi (fun _ : Fin (n+1) => marginal) ≤ e}
  let c : ℝ := (1/2)^(n+1)*(1/2)
  have hL : ∀ e ∈ S, c ≤ e := by
    rintro e ⟨ν,A,hA,hE⟩
    obtain ⟨t,ht⟩ := markedSeededSingleRisk_lower ν A hA
    exact ht.trans (hE t)
  let ν : MarkedSeedLaw := ⟨Unit,inferInstance,Measure.dirac (),inferInstance⟩
  have he (t : Target) : seededSingleTestLoss ν (fun _ => singlePrediction (n := n)) t =
      markedTestLoss singlePrediction t := by
    funext x
    simp [seededSingleTestLoss,ν]
  have hU : c ∈ S := by
    refine ⟨ν,fun _ => singlePrediction,⟨fun _ _ => aemeasurable_const,fun t => ?_⟩,fun t => ?_⟩
    · rw [he]
      exact singlePrediction_loss_aemeasurable n t
    · simp_rw [he]
      exact (singlePrediction_expected_error t).le
  exact le_antisymm (csInf_le ⟨c,hL⟩ hU) (le_csInf ⟨c,hU⟩ hL)

end

end LeanPapers.DirectSums.Risk.CofullMarker
