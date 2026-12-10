import LeanPapers.DirectSums.Risk.OrderedTagProductLaw

/-! Whole-vector loss of the ordered tag learner under the iid product law. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal

noncomputable section

namespace LeanPapers.DirectSums.Risk.OrderedTagReader

variable {T H : Type*} [MeasurableSpace T] [LinearOrder H]
variable {valid : Set T} {bit : T → Bool} {height : T → H}
variable (R : OrderedTagReader valid bit height)

def productLoss {r n : ℕ} (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (bit : T → Bool)
    (tags : Fin r → T) (A : TagProductData T r n → Fin r → T ⊕ Bool) : ℝ :=
  (productLaw r n p hp hp').expect fun x => error (A (labeledOutcome bit tags x)) (productTarget bit tags x)

def productKernelLoss {r n : ℕ} (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (bit : T → Bool)
    (tags : Fin r → T) (κ : Kernel (TagProductData T r n) (Fin r → T ⊕ Bool)) : ℝ :=
  (productLaw r n p hp hp').expect fun x => 1 - (κ (labeledOutcome bit tags x) {productTarget bit tags x}).toReal

private def maximalColumns {r : ℕ} (tags : Fin (r+1) → T) : Finset (Fin (r+1)) :=
  Finset.univ.filter (fun j => height (tags j) = height (R.topTag tags))

private theorem exposed_tags {r n : ℕ} {x : Outcome r n} (h : ¬missingTag x) :
    ∀ j, ∃ i, (x j).1 i = false := by
  intro j
  by_contra! hbad
  refine h ⟨j,fun i => ?_⟩
  have hi := hbad i
  cases he : (x j).1 i <;> simp_all

private theorem productDecision_correct {r n : ℕ} (default : T) (fallback : Bool)
    (tags : Fin (r+1) → T) (hv : ∀ j, tags j ∈ valid) (x : Outcome (r+1) n)
    (hObs : ¬missingTag x) (hGood : fallback = bit (R.topTag tags) ∨ ¬needsSharedGuess (R.maximalColumns tags) x) :
    R.productDecision default fallback (labeledOutcome bit tags x) = productTarget bit tags x := by
  have hV : R.topTag tags ∈ valid := by
    obtain ⟨⟨i,hi⟩,_⟩ := R.topTag_spec tags hv
    exact hi.symm ▸ hv i
  funext j
  rw [R.productDecision_labeled default fallback tags hv x (exposed_tags hObs)]
  split
  · rename_i hj
    have hShared : (if ∃ k i, height (tags k) = height (R.topTag tags) ∧ (x k).1 i = true
      then bit (R.topTag tags) else fallback) = bit (R.topTag tags) := by
      rcases hGood with hCorrect | hNoEvent
      · simp [hCorrect]
      · apply if_pos
        by_contra hNoExposure
        apply hNoEvent
        refine ⟨fun k hk i => ?_,⟨j,?_ ,hj.2⟩⟩
        · apply Bool.eq_false_of_not_eq_true
          exact fun he => hNoExposure ⟨k,i,(Finset.mem_filter.mp hk).2,he⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj.1⟩
    rw [hShared]
    simpa [productTarget,hj.2,twoPointTagTarget] using congrArg (Sum.inr : Bool → T ⊕ Bool)
      (R.sameHeight (hv j) hV hj.1).symm
  · rfl

private theorem expect_le_two_events {Ω : Type*} [Fintype Ω] (p : Law Ω) (A B : Ω → Prop)
    (c : ℝ) (loss : Ω → ℝ)
    (h : ∀ z, loss z ≤ (if A z then 1 else 0) + (if B z then c else 0)) :
    p.expect loss ≤ p.eventMass A + p.eventMass B*c := by
  have he : (fun z => if B z then c else 0) = (fun z => (if B z then (1 : ℝ) else 0)*c) := by
    funext z
    by_cases hz : B z <;> simp [hz]
  apply (p.expect_mono h).trans_eq
  rw [Law.expect_add,he,Law.eventMass,Law.eventMass]
  simp only [Law.expect,Finset.sum_mul,mul_assoc]

theorem productLoss_upper {r n : ℕ} (default : T) (tags : Fin (r+1) → T) (hv : ∀ j, tags j ∈ valid)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hsmall : (1-p)^n ≤ 1/2) :
    productLoss p hp hp' bit tags (R.productDecision (n := n) default false) ≤ p*(1-p)^n+(r+1 : ℕ)*p^n := by
  let μ := productLaw (r+1) n p hp hp'
  let M := R.maximalColumns tags
  have h (x : Outcome (r+1) n) :
      error (R.productDecision default false (labeledOutcome bit tags x)) (productTarget bit tags x) ≤
      (if missingTag x then 1 else 0) + (if needsSharedGuess M x then 1 else 0) := by
    by_cases ha : missingTag x
    · have hNonneg : (0 : ℝ) ≤ if needsSharedGuess M x then 1 else 0 := by split <;> norm_num
      rw [if_pos ha]
      exact (error_le_one _ _).trans (le_add_of_nonneg_right hNonneg)
    · by_cases hb : needsSharedGuess M x
      · simpa [ha,hb] using error_le_one (R.productDecision default false (labeledOutcome bit tags x)) (productTarget bit tags x)
      · simp [ha,hb,R.productDecision_correct default false tags hv x ha (Or.inr hb),error]
  calc
    _ ≤ μ.eventMass missingTag + μ.eventMass (needsSharedGuess M)*1 :=
      expect_le_two_events μ missingTag (needsSharedGuess M) 1 _ h
    _ ≤ (r+1 : ℕ)*p^n+p*(1-p)^n := by
      rw [mul_one]
      exact add_le_add (missingTag_mass_le p hp hp') (needsSharedGuess_mass_le hp hp' hsmall M)
    _ = _ := add_comm _ _

attribute [local instance] tagSumSingleton

private theorem coin_loss_eq {A Y : Type*} [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {f g : A → Y} (hf : Measurable f) (hg : Measurable g) (x : A) (y : Y) :
    1 - ((tagCoinKernel f g hf hg) x {y}).toReal = (error (f x) y + error (g x) y)/2 := by
  rw [tagCoinKernel_apply]
  have hhalf : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by simpa using ENNReal.add_halves (1 : ℝ≥0∞)
  by_cases h₀ : f x = y <;> by_cases h₁ : g x = y <;>
    norm_num [h₀,h₁,error,hhalf,ENNReal.toReal_div]

/-- A shared fair fallback is one Borel Markov kernel on whole-vector labels. -/
def productCoinKernel [MeasurableSingletonClass T] {r n : ℕ} (default : T) :
    Kernel (TagProductData T (r+1) n) (Fin (r+1) → T ⊕ Bool) :=
  tagCoinKernel (R.productDecision default false) (R.productDecision default true)
    (R.productDecision_measurable default false) (R.productDecision_measurable default true)

theorem productCoinKernel_markov [MeasurableSingletonClass T] {r n : ℕ} (default : T) :
    IsMarkovKernel (R.productCoinKernel (r := r) (n := n) default) :=
  tagCoinKernel_markov _ _ _ _

theorem productKernelLoss_upper [MeasurableSingletonClass T] {r n : ℕ}
    (default : T) (tags : Fin (r+1) → T) (hv : ∀ j, tags j ∈ valid)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hsmall : (1-p)^n ≤ 1/2) :
    productKernelLoss p hp hp' bit tags (R.productCoinKernel (n := n) default) ≤ p*(1-p)^n/2+(r+1 : ℕ)*p^n := by
  let μ := productLaw (r+1) n p hp hp'
  let M := R.maximalColumns tags
  let err (x : Outcome (r+1) n) (b : Bool) :=
    error (R.productDecision default b (labeledOutcome bit tags x)) (productTarget bit tags x)
  have he (x) : 1 - ((R.productCoinKernel default) (labeledOutcome bit tags x) {productTarget bit tags x}).toReal =
      (err x false + err x true)/2 := coin_loss_eq _ _ _ _
  have h (x : Outcome (r+1) n) :
      (err x false + err x true)/2 ≤ (if missingTag x then 1 else 0) + (if needsSharedGuess M x then 1/2 else 0) := by
    have hBound (b) : err x b ≤ 1 := error_le_one _ _
    have hExact (b) (ha : ¬missingTag x) (he : b = bit (R.topTag tags) ∨ ¬needsSharedGuess M x) : err x b = 0 := by
      simp only [err,R.productDecision_correct default b tags hv x ha he]
      simp [error]
    by_cases ha : missingTag x
    · have hh : (0 : ℝ) ≤ if needsSharedGuess M x then 1/2 else 0 := by split <;> norm_num
      rw [if_pos ha]
      linarith [hBound false,hBound true]
    · by_cases hb : needsSharedGuess M x
      · rw [if_neg ha,if_pos hb,zero_add]
        cases hc : bit (R.topTag tags)
        · linarith [hExact false ha (Or.inl hc.symm),hBound true]
        · linarith [hExact true ha (Or.inl hc.symm),hBound false]
      · simp [ha,hb,hExact false ha (Or.inr hb),hExact true ha (Or.inr hb)]
  change μ.expect _ ≤ _
  simp_rw [he]
  calc
    _ ≤ μ.eventMass missingTag + μ.eventMass (needsSharedGuess M)*(1/2) :=
      expect_le_two_events μ missingTag (needsSharedGuess M) (1/2) _ h
    _ ≤ (r+1 : ℕ)*p^n+(p*(1-p)^n)*(1/2) := add_le_add (missingTag_mass_le p hp hp')
      (mul_le_mul_of_nonneg_right (needsSharedGuess_mass_le hp hp' hsmall M) (by norm_num))
    _ = _ := by ring

/-- Fixed-marginal minimax risk for the class of tuples of valid tags. -/
def productDeterministicRisk (valid : Set T) (bit : T → Bool) (r n : ℕ) (p : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) : ℝ :=
  sInf {v | ∃ A : TagProductData T r n → Fin r → T ⊕ Bool,
    Measurable A ∧ ∀ tags : Fin r → T, (∀ j, tags j ∈ valid) → productLoss p hp hp' bit tags A ≤ v}

def productRandomizedRisk (valid : Set T) (bit : T → Bool) (r n : ℕ) (p : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) : ℝ :=
  sInf {v | ∃ κ : Kernel (TagProductData T r n) (Fin r → T ⊕ Bool),
    IsMarkovKernel κ ∧ ∀ tags : Fin r → T, (∀ j, tags j ∈ valid) → productKernelLoss p hp hp' bit tags κ ≤ v}

include R in
theorem productDeterministicRisk_upper {r n : ℕ} (default : T) (hvalid : valid.Nonempty)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hsmall : (1-p)^n ≤ 1/2) :
    productDeterministicRisk valid bit (r+1) n p hp hp' ≤ p*(1-p)^n+(r+1 : ℕ)*p^n := by
  unfold productDeterministicRisk
  refine csInf_le ⟨0,?_⟩
    ⟨R.productDecision default false,R.productDecision_measurable default false,
      fun tags hv => R.productLoss_upper default tags hv hp hp' hsmall⟩
  rintro v ⟨A,_,hA⟩
  obtain ⟨t,ht⟩ := hvalid
  exact ((productLaw (r+1) n p hp hp').expect_nonneg _ (fun _ => error_nonneg _ _)).trans (hA (fun _ => t) (fun _ => ht))

include R in
theorem productRandomizedRisk_upper [MeasurableSingletonClass T] {r n : ℕ}
    (default : T) (hvalid : valid.Nonempty) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hsmall : (1-p)^n ≤ 1/2) :
    productRandomizedRisk valid bit (r+1) n p hp hp' ≤ p*(1-p)^n/2+(r+1 : ℕ)*p^n := by
  unfold productRandomizedRisk
  refine csInf_le ⟨0,?_⟩
    ⟨R.productCoinKernel default,R.productCoinKernel_markov default,
      fun tags hv => R.productKernelLoss_upper default tags hv hp hp' hsmall⟩
  rintro v ⟨κ,hκ,hA⟩
  letI := hκ
  obtain ⟨t,ht⟩ := hvalid
  have hnonneg (x : Outcome (r+1) n) :
      0 ≤ 1 - (κ (labeledOutcome bit (fun _ => t) x) {productTarget bit (fun _ => t) x}).toReal := by
    apply sub_nonneg.mpr
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) prob_le_one
  exact ((productLaw (r+1) n p hp hp').expect_nonneg _ hnonneg).trans (hA (fun _ => t) (fun _ => ht))

end LeanPapers.DirectSums.Risk.OrderedTagReader
