import LeanPapers.DirectSums.OmegaOneTagInseparable
import LeanPapers.DirectSums.Risk.NamedOrdinalTagProduct

/-! The standard Borel counterexample of Theorem A.5, from actual named tags
through single-task and product minimax risk. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped Ordinal Topology Classical

noncomputable section

namespace LeanPapers.DirectSums.OmegaOne.NamedTags

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.OrderedTagReader

variable (S : Set Ordinal.{0}) (names : Node ↪ (ℕ → Bool))

theorem noMeasurableTagDecision_of_namedCopies
    (hsep : ¬ ∃ D : Tag → Bool, Measurable D ∧
      ∀ a t, ValidAt S names t a → (D t = true ↔ a ∈ S)) :
    NoMeasurableTagDecision (validTags S names) (tagBit S names) := by
  intro D hD
  by_contra! h
  apply hsep
  refine ⟨D,hD,fun a t ht => ?_⟩
  have hEqual := h t (show t ∈ validTags S names from ⟨a,ht⟩)
  have hHeight := validAt_unique S names (validAt_tagHeight S names ⟨a,ht⟩) ht
  rw [hEqual,tagBit,decide_eq_true_eq,hHeight]

private theorem quarter_nonneg : (0 : ℝ) ≤ 1/4 := by norm_num
private theorem quarter_le_one : (1/4 : ℝ) ≤ 1 := by norm_num
private theorem one_sub_quarter : (1 : ℝ)-1/4 = 3/4 := by norm_num

def namedSingleDeterministicRisk (n : ℕ) : ℝ :=
  sInf {v | ∃ A : Learner Bool (Tag ⊕ Bool) n,
    Measurable (fun sx : LabeledSample Bool (Tag ⊕ Bool) n × Bool => A sx.1 sx.2) ∧
    ∀ t ∈ validTags S names, twoPointTagLoss (1/4) quarter_nonneg quarter_le_one (tagBit S names) t A ≤ v}

def namedSingleRandomizedRisk (n : ℕ) : ℝ :=
  sInf {v | ∃ κ : Kernel (LabeledSample Bool (Tag ⊕ Bool) n × Bool) (Tag ⊕ Bool),
    IsMarkovKernel κ ∧ ∀ t ∈ validTags S names,
      twoPointTagKernelLoss (1/4) quarter_nonneg quarter_le_one (tagBit S names) t κ ≤ v}

abbrev namedProductDeterministicRisk (r n : ℕ) : ℝ :=
  productDeterministicRisk (validTags S names) (tagBit S names) r n (1/4) quarter_nonneg quarter_le_one

abbrev namedProductRandomizedRisk (r n : ℕ) : ℝ :=
  productRandomizedRisk (validTags S names) (tagBit S names) r n (1/4) quarter_nonneg quarter_le_one

theorem namedTag_singleRisk_exact (h : NoMeasurableTagDecision (validTags S names) (tagBit S names)) (n : ℕ) :
    namedSingleDeterministicRisk S names n = (1/4 : ℝ)*(3/4)^n+(3/4)*(1/4)^n ∧
    namedSingleRandomizedRisk S names n = (1/4 : ℝ)*(3/4)^n/2+(3/4)*(1/4)^n := by
  constructor
  · simpa only [one_sub_quarter] using twoPointTagDeterministicRisk_eq h n quarter_nonneg quarter_le_one
  · simpa only [one_sub_quarter] using twoPointTagRandomizedRisk_eq h n quarter_nonneg quarter_le_one

theorem namedTag_productRisk_at_quarter {r n : ℕ} (hn : (3/4 : ℝ)^n ≤ 1/2) :
    namedProductDeterministicRisk S names (r+1) n ≤ (1/4 : ℝ)*(3/4)^n+(r+1 : ℕ)*(1/4)^n ∧
    namedProductRandomizedRisk S names (r+1) n ≤ (1/4 : ℝ)*(3/4)^n/2+(r+1 : ℕ)*(1/4)^n := by
  simpa only [one_sub_quarter] using (namedTag_productRisk_upper S names (r := r) (n := n)
    quarter_nonneg quarter_le_one (by simpa only [one_sub_quarter] using hn))

/-- The ordered-tag construction gives a fixed standard Borel counterexample
for both deterministic learners and Markov kernels. -/
theorem exists_namedTag_fixedMarginal_counterexample :
    ∃ (S : Set Ordinal.{0}) (names : Node ↪ (ℕ → Bool)),
      StandardBorelSpace (Tag ⊕ Bool) ∧
      (∀ n : ℕ,
        namedSingleDeterministicRisk S names n = (1/4 : ℝ)*(3/4)^n+(3/4)*(1/4)^n ∧
        namedSingleRandomizedRisk S names n = (1/4 : ℝ)*(3/4)^n/2+(3/4)*(1/4)^n) ∧
      (∀ r n : ℕ, (3/4 : ℝ)^n ≤ 1/2 →
        namedProductDeterministicRisk S names (r+1) n ≤ (1/4 : ℝ)*(3/4)^n+(r+1 : ℕ)*(1/4)^n ∧
        namedProductRandomizedRisk S names (r+1) n ≤ (1/4 : ℝ)*(3/4)^n/2+(r+1 : ℕ)*(1/4)^n) := by
  obtain ⟨S,names,h⟩ := exists_borel_inseparable_named_tags
  exact ⟨S,names,tagLabels_standardBorel,
    namedTag_singleRisk_exact S names (noMeasurableTagDecision_of_namedCopies S names h),
    fun _ _ => namedTag_productRisk_at_quarter S names⟩

/-- An explicit schedule exhibits asymptotic separation from the capped sum
of the marginal risks, with the learning problem and its input law fixed. -/
theorem exists_namedTag_fixedMarginal_asymptoticSeparation :
    ∃ (S : Set Ordinal.{0}) (names : Node ↪ (ℕ → Bool)), StandardBorelSpace (Tag ⊕ Bool) ∧
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
        namedProductDeterministicRisk S names (2^n) n < ε ∧
        namedProductRandomizedRisk S names (2^n) n < ε ∧
        (1/8 : ℝ) ≤ min 1 (((2^n : ℕ) : ℝ)*namedSingleDeterministicRisk S names n) ∧
        (1/8 : ℝ) ≤ min 1 (((2^n : ℕ) : ℝ)*namedSingleRandomizedRisk S names n) := by
  obtain ⟨S,names,h⟩ := exists_borel_inseparable_named_tags
  refine ⟨S,names,tagLabels_standardBorel,fun ε hε => ?_⟩
  have hSmall := (tendsto_order.mp namedTag_schedule_envelope_tendsto_zero).2 ε hε
  filter_upwards [eventually_ge_atTop 3,hSmall] with n hn hSmall
  obtain ⟨hD,hR⟩ := namedTag_productRisk_schedule S names n hn
  obtain ⟨hSingleD,hSingleR⟩ := namedTag_singleRisk_exact S names
    (noMeasurableTagDecision_of_namedCopies S names h) n
  have hLine : (1/8 : ℝ)*(3/4)^n+(1/2)^n ≤ (1/4 : ℝ)*(3/4)^n+(1/2)^n := by
    gcongr
    norm_num
  refine ⟨hD.trans_lt hSmall,hR.trans_lt (hLine.trans_lt hSmall),?_,?_⟩
  · rw [hSingleD]
    apply (capped_aggregate_single_randomized_lower n).trans
    gcongr
    linarith [show 0 ≤ (1/4 : ℝ)*(3/4)^n by positivity]
  · rw [hSingleR]
    exact capped_aggregate_single_randomized_lower n

end LeanPapers.DirectSums.OmegaOne.NamedTags
