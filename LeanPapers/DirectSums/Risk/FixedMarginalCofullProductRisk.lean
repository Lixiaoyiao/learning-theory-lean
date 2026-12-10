import LeanPapers.DirectSums.Risk.FixedMarginalCofullProductLower

/-! Deterministic and randomized product risk for the cofull marginal. -/

namespace LeanPapers.DirectSums.Risk.CofullMarker

open Set MeasureTheory Filter
open scoped ENNReal

noncomputable section

local instance measurableSpaceFixedMarginalCofullProductRisk : MeasurableSpace G :=
  fixedMarginalCofullIdeal.space

/-- The prefix learner as a standard vector-valued prediction rule. -/
def markedPrefixLearner (r n : ℕ) : MarkedProductLearner r (n+1) :=
  fun S q j => prefixProductPrediction S j (q j)

theorem markedPrefixLearner_aemeasurable {r n : ℕ} (targets : Fin r → Target) :
    AEMeasurable (markedProductTestLoss (markedPrefixLearner r n) targets)
      (markedProductTrain r (n+1)) :=
  (prefixProductTestError_aemeasurable targets).ennreal_toReal

/-- The upper bound in the actual iterated-risk convention. -/
theorem markedPrefixLearner_expected_upper {r n : ℕ} (targets : Fin r → Target) :
    ∫ x, markedProductTestLoss (markedPrefixLearner r n) targets x
        ∂markedProductTrain r (n+1) ≤ (1/2 : ℝ)^(n+1) := by
  change ∫ x, (prefixProductTestError targets x).toReal
      ∂markedProductTrain r (n+1) ≤ _
  rw [integral_toReal (prefixProductTestError_aemeasurable targets)
    (Eventually.of_forall (fun _ => prob_le_one.trans_lt ENNReal.one_lt_top))]
  have h := ENNReal.toReal_mono (b := (1/2 : ℝ≥0∞)^(n+1)) (by simp)
    (prefixProduct_upper (n := n) targets)
  simpa [ENNReal.toReal_pow] using h

/-- Infimum of uniform target-risk bounds attained by deterministic rules. -/
def markedDeterministicProductMinimax (r n : ℕ) : ℝ :=
  sInf {e | ∃ A : MarkedProductLearner r n,
    (∀ targets, AEMeasurable (markedProductTestLoss A targets) (markedProductTrain r n)) ∧
    ∀ targets, ∫ x, markedProductTestLoss A targets x ∂markedProductTrain r n ≤ e}

/-- Both product bounds for deterministic rules, for positive sample
size and a nonempty product. -/
theorem markedDeterministicProductMinimax_bounds (r n : ℕ) :
    (1/2 : ℝ)^(n+1)*(1/2) ≤ markedDeterministicProductMinimax (r+1) (n+1) ∧
    markedDeterministicProductMinimax (r+1) (n+1) ≤ (1/2 : ℝ)^(n+1) := by
  let S : Set ℝ := {e | ∃ A : MarkedProductLearner (r+1) (n+1),
    (∀ targets, AEMeasurable (markedProductTestLoss A targets) (markedProductTrain (r+1) (n+1))) ∧
    ∀ targets, ∫ x, markedProductTestLoss A targets x ∂markedProductTrain (r+1) (n+1) ≤ e}
  have hL : ∀ e ∈ S, (1/2 : ℝ)^(n+1)*(1/2) ≤ e := by
    rintro e ⟨A,hA,hE⟩
    obtain ⟨t,ht⟩ := markedProductDeterministicRisk_lower A hA
    exact ht.trans (hE t)
  have hU : (1/2 : ℝ)^(n+1) ∈ S :=
    ⟨markedPrefixLearner _ _,markedPrefixLearner_aemeasurable,markedPrefixLearner_expected_upper⟩
  exact ⟨le_csInf ⟨_,hU⟩ hL,csInf_le ⟨_,hL⟩ hU⟩

/-- A probability law on an independent seed. -/
structure MarkedSeedLaw where
  Seed : Type
  space : MeasurableSpace Seed
  law : @Measure Seed space
  probability : @IsProbabilityMeasure Seed space law

/-- Average scalar test loss over the fixed seed law, conditional on
the training inputs. -/
def seededProductTestLoss {r n : ℕ} (ν : MarkedSeedLaw)
    (A : ν.Seed → MarkedProductLearner r n)
    (targets : Fin r → Target) (x : Fin r × Fin n → Point) : ℝ :=
  letI := ν.space
  ∫ ω, markedProductTestLoss (A ω) targets x ∂ν.law

/-- Targetwise measurability of the seed and training integrations. -/
def SeededProductAdmissible {r n : ℕ} (ν : MarkedSeedLaw)
    (A : ν.Seed → MarkedProductLearner r n) : Prop :=
  (∀ targets x, letI := ν.space; AEMeasurable
    (fun ω => markedProductTestLoss (A ω) targets x) ν.law) ∧
  ∀ targets, AEMeasurable (seededProductTestLoss ν A targets) (markedProductTrain r n)

private theorem markedProductTestLoss_bounds {r n : ℕ} (A : MarkedProductLearner r n)
    (targets : Fin r → Target) (x : Fin r × Fin n → Point) :
    0 ≤ markedProductTestLoss A targets x ∧ markedProductTestLoss A targets x ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg,?_⟩
  unfold markedProductTestLoss
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

private theorem markedProductTestLoss_comparison {r n : ℕ} (A : MarkedProductLearner r n)
    (a b : Fin r → Target) (x : Fin r × Fin n → Point) (hne : a ≠ b)
    (he : trainingColumns a (fun j i => x (j,i)) = trainingColumns b (fun j i => x (j,i))) :
    1 ≤ markedProductTestLoss A a x + markedProductTestLoss A b x := by
  unfold markedProductTestLoss
  rw [he]
  let p := A (trainingColumns b (fun j i => x (j,i)))
  have hh := vectorTestError_pair_ge_one p hne
  have ha : vectorTestError p a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one
  have hb : vectorTestError p b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one
  have h := (ENNReal.toReal_le_toReal ENNReal.one_ne_top
    (ENNReal.add_ne_top.mpr ⟨ha,hb⟩)).mpr hh
  simpa only [ENNReal.toReal_add ha hb,ENNReal.toReal_one] using h

/-- Every admissible randomized learner has worst-target marked
product risk at least (2^{-n-1}). -/
theorem markedSeededProductRisk_lower {r n : ℕ} (ν : MarkedSeedLaw)
    (A : ν.Seed → MarkedProductLearner (r+1) n) (hA : SeededProductAdmissible ν A) :
    ∃ t, (1/2 : ℝ)^n*(1/2) ≤
      ∫ x, seededProductTestLoss ν A t x ∂markedProductTrain (r+1) n := by
  letI := ν.space
  letI := ν.probability
  have hI (t : Fin (r+1) → Target) (x : Fin (r+1) × Fin n → Point) :
      Integrable (fun ω => markedProductTestLoss (A ω) t x) ν.law := by
    refine (integrable_const (1 : ℝ)).mono' (hA.1 t x).aestronglyMeasurable ?_
    exact Eventually.of_forall (fun ω => by
      have hh := markedProductTestLoss_bounds (A ω) t x
      rw [Real.norm_of_nonneg hh.1]
      exact hh.2)
  apply markedProduct_comparison_lower _ hA.2
  · intro t x
    unfold seededProductTestLoss
    refine ⟨integral_nonneg (fun ω => (markedProductTestLoss_bounds (A ω) t x).1),?_⟩
    have h := integral_mono (hI t x) (integrable_const (1:ℝ))
      (fun ω => (markedProductTestLoss_bounds (A ω) t x).2)
    simpa using h
  · intro a b x hne he
    have h := integral_mono (integrable_const (1:ℝ)) ((hI a x).add (hI b x))
      (fun ω => markedProductTestLoss_comparison (A ω) a b x hne he)
    change (∫ _ : ν.Seed, (1:ℝ) ∂ν.law) ≤
      ∫ ω, markedProductTestLoss (A ω) a x + markedProductTestLoss (A ω) b x ∂ν.law at h
    rw [integral_add (hI a x) (hI b x)] at h
    simpa [seededProductTestLoss] using h

/-- The upper rule is an admissible randomized rule that ignores the seed. -/
theorem markedSeededPrefix_admissible (r n : ℕ) (ν : MarkedSeedLaw) :
    SeededProductAdmissible ν (fun _ => markedPrefixLearner r n) := by
  letI := ν.space
  letI := ν.probability
  refine ⟨fun _ _ => aemeasurable_const,fun t => ?_⟩
  have he : seededProductTestLoss ν (fun _ => markedPrefixLearner r n) t =
      markedProductTestLoss (markedPrefixLearner r n) t := by
    funext x
    simp [seededProductTestLoss]
  rw [he]
  exact markedPrefixLearner_aemeasurable t

/-- Infimum of uniform target-risk bounds attained by randomized rules. -/
def markedSeededProductMinimax (r n : ℕ) : ℝ :=
  sInf {e | ∃ (ν : MarkedSeedLaw) (A : ν.Seed → MarkedProductLearner r n),
    SeededProductAdmissible ν A ∧
    ∀ targets, ∫ x, seededProductTestLoss ν A targets x ∂markedProductTrain r n ≤ e}

/-- Both product bounds for independent-seed randomized rules. -/
theorem markedSeededProductMinimax_bounds (r n : ℕ) :
    (1/2 : ℝ)^(n+1)*(1/2) ≤ markedSeededProductMinimax (r+1) (n+1) ∧
    markedSeededProductMinimax (r+1) (n+1) ≤ (1/2 : ℝ)^(n+1) := by
  let S : Set ℝ := {e | ∃ (ν : MarkedSeedLaw)
      (A : ν.Seed → MarkedProductLearner (r+1) (n+1)),
    SeededProductAdmissible ν A ∧
    ∀ targets, ∫ x, seededProductTestLoss ν A targets x ∂markedProductTrain (r+1) (n+1) ≤ e}
  have hL : ∀ e ∈ S, (1/2 : ℝ)^(n+1)*(1/2) ≤ e := by
    rintro e ⟨ν,A,hA,hE⟩
    obtain ⟨t,ht⟩ := markedSeededProductRisk_lower ν A hA
    exact ht.trans (hE t)
  let ν : MarkedSeedLaw := ⟨Unit,inferInstance,Measure.dirac (),inferInstance⟩
  have hU : (1/2 : ℝ)^(n+1) ∈ S := by
    refine ⟨ν,fun _ => markedPrefixLearner (r+1) n,markedSeededPrefix_admissible _ _ ν,fun t => ?_⟩
    have he : seededProductTestLoss ν (fun _ => markedPrefixLearner (r+1) n) t =
        markedProductTestLoss (markedPrefixLearner (r+1) n) t := by
      funext x
      simp [seededProductTestLoss,ν]
    rw [he]
    exact markedPrefixLearner_expected_upper t
  exact ⟨le_csInf ⟨_,hU⟩ hL,csInf_le ⟨_,hL⟩ hU⟩

end

end LeanPapers.DirectSums.Risk.CofullMarker
