import LeanPapers.DirectSums.Risk.PAC
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Probability.Kernel.Basic

/-! The deterministic two-point experiment in Theorem A.5, given the
measurable inseparability property of the valid tags. -/

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

namespace LeanPapers.DirectSums.Risk

/-- No measurable bit decision reads the bit from every valid tag. -/
def NoMeasurableTagDecision {T : Type*} [MeasurableSpace T] (valid : Set T) (bit : T → Bool) : Prop :=
  ∀ b : T → Bool, Measurable b → ∃ t ∈ valid, b t ≠ bit t

theorem NoMeasurableTagDecision.exists_outside_countable {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] {valid : Set T} {bit : T → Bool}
    (h : NoMeasurableTagDecision valid bit) {S : Set T} (hS : S.Countable)
    {b : T → Bool} (hb : Measurable b) : ∃ t ∈ valid, t ∉ S ∧ b t ≠ bit t := by
  classical
  let patched : T → Bool := fun t => if t ∈ S then bit t else b t
  have hm : Measurable patched := hb.measurable_of_countable_ne (hS.mono (by
    intro t ht
    by_contra hn
    exact ht (if_neg hn).symm))
  obtain ⟨t,ht,hwrong⟩ := h patched hm
  have hnot : t ∉ S := fun hs => hwrong (if_pos hs)
  exact ⟨t,ht,hnot, (if_neg hnot : patched t = b t) ▸ hwrong⟩

def tagInputLaw (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : Law Bool where
  mass := fun z => if z then p else 1-p
  mass_nonneg := fun z => by cases z <;> simp [hp₀,hp₁]
  sum_mass := by simp

def twoPointTagTarget {T : Type*} (bit : T → Bool) (t : T) : Bool → T ⊕ Bool
  | false => Sum.inl t
  | true => Sum.inr (bit t)

/-- The expected test error, with `n` iid labeled inputs and a fresh iid test
input. Only the inputs are sampled; the tag space itself can be uncountable. -/
def twoPointTagLoss {T : Type*} {n : ℕ} (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (bit : T → Bool) (t : T) (A : Learner Bool (T ⊕ Bool) n) : ℝ :=
  ((Law.pi fun _ : Fin n => tagInputLaw p hp₀ hp₁).prod (tagInputLaw p hp₀ hp₁)).expect
    (fun z => error (A (fun i => (z.1 i,twoPointTagTarget bit t (z.1 i))) z.2)
      (twoPointTagTarget bit t z.2))

private def tagUnseenEvents {n : ℕ} (z : (Fin n → Bool) × Bool) : Prop :=
  z = (fun _ => false,true) ∨ z = (fun _ => true,false)

private instance {n : ℕ} (z : (Fin n → Bool) × Bool) : Decidable (tagUnseenEvents z) := by
  unfold tagUnseenEvents
  infer_instance

private theorem unseenMass {n : ℕ} (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    ((Law.pi fun _ : Fin n => tagInputLaw p hp₀ hp₁).prod (tagInputLaw p hp₀ hp₁)).expect
      (fun z => if tagUnseenEvents z then 1 else 0) = p*(1-p)^n+(1-p)*p^n := by
  classical
  let f : (Fin n → Bool) × Bool := (fun _ => false,true)
  let g : (Fin n → Bool) × Bool := (fun _ => true,false)
  have hfg : f ≠ g := by intro he; cases (congrArg Prod.snd he)
  have he (z) : (if tagUnseenEvents z then (1 : ℝ) else 0) =
      (if z = f then 1 else 0) + (if z = g then 1 else 0) := by
    change (if z = f ∨ z = g then (1 : ℝ) else 0) = _
    by_cases hf : z = f
    · have hg : z ≠ g := fun hg => hfg (hf.symm.trans hg)
      rw [if_pos (Or.inl hf),if_pos hf,if_neg hg,add_zero]
    · by_cases hg : z = g
      · rw [if_pos (Or.inr hg),if_neg hf,if_pos hg,zero_add]
      · rw [if_neg (fun h => h.elim hf hg),if_neg hf,if_neg hg,zero_add]
  rw [Law.expect]
  simp_rw [he,mul_add,Finset.sum_add_distrib,mul_ite,mul_one,mul_zero]
  simp [f,g,Law.prod,Law.pi,tagInputLaw,mul_comm]

private theorem measurable_tagGuess {T : Type*} [MeasurableSpace T] :
    Measurable (Sum.elim (fun _ : T => false) (id : Bool → Bool)) := by
  apply measurable_fun_sum
  · exact measurable_const
  · exact measurable_id

/-- If the tags are inseparable by a measurable bit test, every jointly
measurable deterministic learner incurs both missing-label terms on one tag. -/
theorem exists_twoPointTagLoss_lower {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T]
    {valid : Set T} {bit : T → Bool} (hbit : NoMeasurableTagDecision valid bit)
    {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {A : Learner Bool (T ⊕ Bool) n}
    (hA : Measurable (fun z : LabeledSample Bool (T ⊕ Bool) n × Bool => A z.1 z.2)) :
    ∃ t ∈ valid, p*(1-p)^n+(1-p)*p^n ≤ twoPointTagLoss p hp₀ hp₁ bit t A := by
  classical
  let aGuess (t : T) := A (fun _ => (false,Sum.inl t)) true
  let bGuess (b : Bool) := A (fun _ => (true,Sum.inr b)) false
  let bad : Set T := {t | ∃ b, Sum.inl t = bGuess b}
  have hBad : bad.Countable := by
    apply ((countable_range bGuess).preimage Sum.inl_injective).mono
    rintro t ⟨b,hb⟩
    exact ⟨b,hb.symm⟩
  have hGuess : Measurable aGuess := hA.comp
    ((measurable_pi_lambda _ (fun _ => measurable_const.prodMk measurable_inl)).prodMk measurable_const)
  obtain ⟨t,ht,htBad,htInfer⟩ := hbit.exists_outside_countable hBad (measurable_tagGuess.comp hGuess)
  have haWrong : aGuess t ≠ Sum.inr (bit t) := by
    intro he
    exact htInfer (by simp [he])
  have hbWrong : bGuess (bit t) ≠ Sum.inl t := fun he => htBad ⟨bit t,he.symm⟩
  refine ⟨t,ht,?_⟩
  rw [← unseenMass (n := n) p hp₀ hp₁]
  apply Law.expect_mono
  intro z
  by_cases hz : tagUnseenEvents z
  · rw [if_pos hz]
    rcases hz with rfl | rfl <;> simp only [twoPointTagTarget]
    · rw [show A (fun _ => (false,Sum.inl t)) true = aGuess t from rfl]
      simp [error,haWrong]
    · rw [show A (fun _ => (true,Sum.inr (bit t))) false = bGuess (bit t) from rfl]
      simp [error,hbWrong]
  · exact (if_neg hz).trans_le (error_nonneg _ _)

private def copySeen {Y : Type*} {n : ℕ} (fallback : Bool → Y)
    (s : LabeledSample Bool Y n) (x : Bool) (seen : List (Fin n)) : Y :=
  seen.foldr (fun i y => if (s i).1 = x then (s i).2 else y) (fallback x)

private theorem measurable_copySeen {Y : Type*} [MeasurableSpace Y] {n : ℕ}
    (fallback : Bool → Y) (seen : List (Fin n)) :
    Measurable (fun sx : LabeledSample Bool Y n × Bool => copySeen fallback sx.1 sx.2 seen) := by
  induction seen with
  | nil => exact (measurable_of_countable fallback).comp measurable_snd
  | cons i seen ih =>
    have hx : Measurable (fun sx : LabeledSample Bool Y n × Bool => sx.1 i) :=
      (measurable_pi_apply i).comp measurable_fst
    have he : MeasurableSet {sx : LabeledSample Bool Y n × Bool | (sx.1 i).1 = sx.2} :=
      measurableSet_eq_fun (measurable_fst.comp hx) measurable_snd
    exact Measurable.ite he (measurable_snd.comp hx) ih

private theorem copySeen_eq_of_seen {Y : Type*} {n : ℕ} (fallback : Bool → Y)
    (h : Bool → Y) (z : Fin n → Bool) (x : Bool) (seen : List (Fin n))
    (hSeen : ∃ i ∈ seen, z i = x) :
    copySeen fallback (fun i => (z i,h (z i))) x seen = h x := by
  induction seen with
  | nil => simp at hSeen
  | cons i seen ih =>
    change (if z i = x then h (z i) else copySeen fallback (fun i => (z i,h (z i))) x seen) = h x
    by_cases he : z i = x
    · simp [he]
    · rw [if_neg he]
      obtain ⟨j,hj,hjz⟩ := hSeen
      exact ih ⟨j,(List.mem_cons.mp hj).resolve_left (fun hji => he (hji ▸ hjz)),hjz⟩

private theorem exists_seen_of_not_unseen {n : ℕ} {z : (Fin n → Bool) × Bool}
    (hz : ¬tagUnseenEvents z) : ∃ i ∈ List.finRange n, z.1 i = z.2 := by
  by_contra! he
  have hOpp (i) : z.1 i = !z.2 := by
    have hi := he i (List.mem_finRange i)
    cases h1 : z.1 i <;> cases h2 : z.2 <;> simp_all
  apply hz
  cases hx : z.2
  · exact Or.inr (Prod.ext (funext (fun i => by simp [hOpp i,hx])) hx)
  · exact Or.inl (Prod.ext (funext (fun i => by simp [hOpp i,hx])) hx)

/-- Copying the observed labels attains the matching upper bound on every
valid tag; the fallbacks are fixed independently of the data. -/
theorem exists_twoPointTagLoss_upper {T : Type*} [MeasurableSpace T] (defaultTag : T)
    (bit : T → Bool) (n : ℕ) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    ∃ A : Learner Bool (T ⊕ Bool) n,
      Measurable (fun z : LabeledSample Bool (T ⊕ Bool) n × Bool => A z.1 z.2) ∧
      ∀ t, twoPointTagLoss p hp₀ hp₁ bit t A ≤ p*(1-p)^n+(1-p)*p^n := by
  let fallback : Bool → T ⊕ Bool := fun x => if x then Sum.inr false else Sum.inl defaultTag
  refine ⟨fun s x => copySeen fallback s x (List.finRange n),measurable_copySeen fallback _,fun t => ?_⟩
  rw [← unseenMass (n := n) p hp₀ hp₁]
  apply Law.expect_mono
  intro z
  by_cases hz : tagUnseenEvents z
  · rw [if_pos hz]
    exact error_le_one _ _
  · rw [if_neg hz]
    change error (copySeen fallback (fun i => (z.1 i, twoPointTagTarget bit t (z.1 i))) z.2
      (List.finRange n)) (twoPointTagTarget bit t z.2) ≤ 0
    rw [copySeen_eq_of_seen fallback (twoPointTagTarget bit t) z.1 z.2 _ (exists_seen_of_not_unseen hz)]
    simp [error]

/-- Exact deterministic minimax error for the two-point experiment, conditional
on the tag inseparability required in Theorem A.5. -/
theorem twoPointTagDeterministicRisk_eq {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T]
    {valid : Set T} {bit : T → Bool} (hbit : NoMeasurableTagDecision valid bit)
    (n : ℕ) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    sInf {r | ∃ A : Learner Bool (T ⊕ Bool) n,
      Measurable (fun z : LabeledSample Bool (T ⊕ Bool) n × Bool => A z.1 z.2) ∧
      ∀ t ∈ valid, twoPointTagLoss p hp₀ hp₁ bit t A ≤ r} = p*(1-p)^n+(1-p)*p^n := by
  obtain ⟨defaultTag,_,_⟩ := hbit (fun _ => false) measurable_const
  obtain ⟨A,hA,hUP⟩ := exists_twoPointTagLoss_upper defaultTag bit n hp₀ hp₁
  have hUpper : p*(1-p)^n+(1-p)*p^n ∈ {r | ∃ A : Learner Bool (T ⊕ Bool) n,
      Measurable (fun z : LabeledSample Bool (T ⊕ Bool) n × Bool => A z.1 z.2) ∧
      ∀ t ∈ valid, twoPointTagLoss p hp₀ hp₁ bit t A ≤ r} := ⟨A,hA,fun t _ => hUP t⟩
  have hLower (r : ℝ) (hr : ∃ A : Learner Bool (T ⊕ Bool) n,
      Measurable (fun z : LabeledSample Bool (T ⊕ Bool) n × Bool => A z.1 z.2) ∧
      ∀ t ∈ valid, twoPointTagLoss p hp₀ hp₁ bit t A ≤ r) : p*(1-p)^n+(1-p)*p^n ≤ r := by
    obtain ⟨B,hB,hV⟩ := hr
    obtain ⟨t,ht,hL⟩ := exists_twoPointTagLoss_lower hbit hp₀ hp₁ hB
    exact hL.trans (hV t ht)
  exact le_antisymm (csInf_le ⟨_,fun r hr => hLower r hr⟩ hUpper)
    (le_csInf ⟨_,hUpper⟩ hLower)

/-- Expected error for a jointly measurable randomized predictor. -/
def twoPointTagKernelLoss {T : Type*} [MeasurableSpace T] {n : ℕ}
    (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (bit : T → Bool) (t : T)
    (κ : Kernel (LabeledSample Bool (T ⊕ Bool) n × Bool) (T ⊕ Bool)) : ℝ :=
  ((Law.pi fun _ : Fin n => tagInputLaw p hp₀ hp₁).prod (tagInputLaw p hp₀ hp₁)).expect
    (fun z => 1 - (κ ((fun i => (z.1 i,twoPointTagTarget bit t (z.1 i))),z.2)
      {twoPointTagTarget bit t z.2}).toReal)

private def tagKernelPenalty {n : ℕ} (z : (Fin n → Bool) × Bool) : ℝ :=
  (if z = (fun _ => false,true) then 1/2 else 0) + (if z = (fun _ => true,false) then 1 else 0)

private theorem tagKernelPenalty_expect {n : ℕ} (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    ((Law.pi fun _ : Fin n => tagInputLaw p hp₀ hp₁).prod (tagInputLaw p hp₀ hp₁)).expect
      tagKernelPenalty = p*(1-p)^n/2+(1-p)*p^n := by
  rw [Law.expect]
  simp_rw [tagKernelPenalty,mul_add,Finset.sum_add_distrib,mul_ite,mul_one,mul_zero]
  simp [Law.prod,Law.pi,tagInputLaw,mul_comm,div_eq_mul_inv]

abbrev tagSumSingleton {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] :
    MeasurableSingletonClass (T ⊕ Bool) where
  measurableSet_singleton y := by
    cases y with
    | inl t => simpa only [image_singleton] using (measurableSet_singleton t).inl_image (β := Bool)
    | inr b => simpa only [image_singleton] using (measurableSet_singleton b).inr_image (α := T)

attribute [local instance] tagSumSingleton

private theorem tagAtoms_countable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T]
    (μ : Measure (T ⊕ Bool)) [IsProbabilityMeasure μ] :
    {t : T | 0 < μ {Sum.inl t}}.Countable :=
  Measure.countable_meas_pos_of_disjoint_iUnion (fun t => measurableSet_singleton (Sum.inl t))
    (fun _ _ h => disjoint_singleton.mpr (fun he => h (Sum.inl_injective he)))

private theorem probability_toReal_le_one {T : Type*} [MeasurableSpace T]
    (μ : Measure T) [IsProbabilityMeasure μ] (S : Set T) : (μ S).toReal ≤ 1 := by
  simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) prob_le_one

private theorem tagBitPr_sum_le_one {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T]
    (μ : Measure (T ⊕ Bool)) [IsProbabilityMeasure μ] :
    (μ {Sum.inr true}).toReal + (μ {Sum.inr false}).toReal ≤ 1 := by
  have hu := probability_toReal_le_one μ ({Sum.inr true} ∪ {Sum.inr false})
  rw [measure_union (disjoint_singleton.mpr (by simp)) (measurableSet_singleton _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hu
  exact hu

/-- The paper's randomized single-task lower bound for arbitrary Borel kernels.
The hard tag avoids the countably many atoms of both all-bit output laws. -/
theorem exists_twoPointTagKernelLoss_lower {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T]
    {valid : Set T} {bit : T → Bool} (hbit : NoMeasurableTagDecision valid bit)
    {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (κ : Kernel (LabeledSample Bool (T ⊕ Bool) n × Bool) (T ⊕ Bool)) [IsMarkovKernel κ] :
    ∃ t ∈ valid, p*(1-p)^n/2+(1-p)*p^n ≤ twoPointTagKernelLoss p hp₀ hp₁ bit t κ := by
  classical
  let tagObs (t : T) : LabeledSample Bool (T ⊕ Bool) n × Bool := ((fun _ => (false,Sum.inl t)),true)
  let bitObs (b : Bool) : LabeledSample Bool (T ⊕ Bool) n × Bool := ((fun _ => (true,Sum.inr b)),false)
  let trueProb (t : T) : ℝ := (κ (tagObs t) {Sum.inr true}).toReal
  let decision (t : T) : Bool := decide ((1/2 : ℝ) < trueProb t)
  have hObs : Measurable tagObs :=
    (measurable_pi_lambda _ (fun _ => measurable_const.prodMk measurable_inl)).prodMk measurable_const
  have hPr : Measurable trueProb := ((κ.measurable_coe (measurableSet_singleton _)).comp hObs).ennreal_toReal
  have hDecision : Measurable decision := by
    apply measurable_to_bool
    simpa only [preimage, mem_singleton_iff,decision,decide_eq_true_eq] using
      measurableSet_lt (f := fun _ : T => (1/2 : ℝ)) measurable_const hPr
  let bad := {t : T | 0 < κ (bitObs false) {Sum.inl t}} ∪ {t : T | 0 < κ (bitObs true) {Sum.inl t}}
  have hbad : bad.Countable := (tagAtoms_countable (κ (bitObs false))).union (tagAtoms_countable (κ (bitObs true)))
  obtain ⟨t,ht,hNot,hMistake⟩ := hbit.exists_outside_countable hbad hDecision
  have hAllTag : (κ (tagObs t) {Sum.inr (bit t)}).toReal ≤ 1/2 := by
    cases hb : bit t
    · have hD : decision t = true := by simpa only [hb, Bool.not_eq_false] using hMistake
      have hT : (1/2 : ℝ) < trueProb t := decide_eq_true_eq.mp hD
      have h := tagBitPr_sum_le_one (κ (tagObs t))
      dsimp only [trueProb] at hT
      linarith
    · have hD : decision t ≠ true := hb ▸ hMistake
      have hT : trueProb t ≤ 1/2 := le_of_not_gt (fun he => hD (decide_eq_true_eq.mpr he))
      simpa only [trueProb] using hT
  have hAllBit : κ (bitObs (bit t)) {Sum.inl t} = 0 := by
    apply nonpos_iff_eq_zero.mp
    apply le_of_not_gt
    intro h
    apply hNot
    cases hb : bit t
    · exact Or.inl (hb ▸ h)
    · exact Or.inr (hb ▸ h)
  refine ⟨t,ht,?_⟩
  rw [← tagKernelPenalty_expect (n := n) p hp₀ hp₁]
  apply Law.expect_mono
  intro z
  by_cases hf : z = (fun _ => false,true)
  · have hg : z ≠ (fun _ => true,false) := by
      intro he
      have hh := congrArg Prod.snd (hf.symm.trans he)
      cases hh
    rw [tagKernelPenalty, if_pos hf, if_neg hg, add_zero]
    subst z
    change 1/2 ≤ 1 - (κ (tagObs t) {Sum.inr (bit t)}).toReal
    linarith
  · by_cases hg : z = (fun _ => true,false)
    · rw [tagKernelPenalty, if_neg hf, if_pos hg, zero_add]
      subst z
      change 1 ≤ 1 - (κ (bitObs (bit t)) {Sum.inl t}).toReal
      simp [hAllBit]
    · rw [tagKernelPenalty, if_neg hf, if_neg hg, zero_add]
      exact sub_nonneg.mpr (probability_toReal_le_one _ _)

def tagCoinKernel {A Y : Type*} [MeasurableSpace A] [MeasurableSpace Y]
    (f g : A → Y) (hf : Measurable f) (hg : Measurable g) : Kernel A Y where
  toFun z := (1/2 : ℝ≥0∞) • Measure.dirac (f z) + (1/2 : ℝ≥0∞) • Measure.dirac (g z)
  measurable' := Measure.measurable_of_measurable_coe _ (fun s hs => by
    simp only [Measure.add_apply,Measure.smul_apply,smul_eq_mul]
    exact (((Kernel.deterministic f hf).measurable_coe hs).const_mul _).add
      (((Kernel.deterministic g hg).measurable_coe hs).const_mul _))

theorem tagCoinKernel_markov {A Y : Type*} [MeasurableSpace A] [MeasurableSpace Y]
    (f g : A → Y) (hf : Measurable f) (hg : Measurable g) : IsMarkovKernel (tagCoinKernel f g hf hg) := by
  refine ⟨fun z => ⟨?_⟩⟩
  change (((1/2 : ℝ≥0∞) • Measure.dirac (f z)) + (1/2 : ℝ≥0∞) • Measure.dirac (g z)) univ = 1
  simpa using ENNReal.add_halves (1 : ℝ≥0∞)

open scoped Classical in
theorem tagCoinKernel_apply {A Y : Type*} [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {f g : A → Y} (hf : Measurable f) (hg : Measurable g) (z : A) (y : Y) :
    (tagCoinKernel f g hf hg) z {y} =
      (if f z = y then 1/2 else 0) + (if g z = y then 1/2 else 0) := by
  classical
  change (((1/2 : ℝ≥0∞) • Measure.dirac (f z)) + (1/2 : ℝ≥0∞) • Measure.dirac (g z)) {y} = _
  by_cases hf' : f z = y <;> by_cases hg' : g z = y <;>
    simp [Measure.dirac_apply' _ (measurableSet_singleton _), hf',hg']

private theorem copySeen_eq_of_unseen {Y : Type*} {n : ℕ} (fallback : Bool → Y)
    (h : Bool → Y) (z : Fin n → Bool) (x : Bool) (seen : List (Fin n))
    (hUnseen : ∀ i ∈ seen, z i ≠ x) :
    copySeen fallback (fun i => (z i,h (z i))) x seen = fallback x := by
  induction seen with
  | nil => rfl
  | cons i seen ih =>
    change (if z i = x then h (z i) else copySeen fallback (fun i => (z i,h (z i))) x seen) = _
    rw [if_neg (hUnseen i (by simp))]
    exact ih (fun j hj => hUnseen j (List.mem_cons_of_mem _ hj))

/-- The upper bound attained by copying observed labels and using a fair bit
for an unseen bit. The arbitrary unseen tag is fixed before observing data. -/
theorem exists_twoPointTagKernelLoss_upper {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T]
    (defaultTag : T) (bit : T → Bool) (n : ℕ) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    ∃ κ : Kernel (LabeledSample Bool (T ⊕ Bool) n × Bool) (T ⊕ Bool),
      IsMarkovKernel κ ∧ ∀ t, twoPointTagKernelLoss p hp₀ hp₁ bit t κ ≤ p*(1-p)^n/2+(1-p)*p^n := by
  classical
  let fallback (b x : Bool) : T ⊕ Bool := if x then Sum.inr b else Sum.inl defaultTag
  let A (b : Bool) (sx : LabeledSample Bool (T ⊕ Bool) n × Bool) :=
    copySeen (fallback b) sx.1 sx.2 (List.finRange n)
  have hA (b : Bool) : Measurable (A b) := measurable_copySeen (fallback b) _
  let κ := tagCoinKernel (A false) (A true) (hA false) (hA true)
  letI : IsMarkovKernel κ := tagCoinKernel_markov _ _ _ _
  refine ⟨κ,inferInstance,fun t => ?_⟩
  rw [← tagKernelPenalty_expect (n := n) p hp₀ hp₁]
  apply Law.expect_mono
  intro z
  let sx := ((fun i => (z.1 i,twoPointTagTarget bit t (z.1 i))),z.2)
  change 1 - (κ sx {twoPointTagTarget bit t z.2}).toReal ≤ tagKernelPenalty z
  by_cases hf : z = (fun _ => false,true)
  · have hg : z ≠ (fun _ => true,false) := by
      intro he
      cases (congrArg Prod.snd (hf.symm.trans he))
    rw [tagKernelPenalty, if_pos hf, if_neg hg, add_zero]
    have hGuess (b : Bool) : A b sx = Sum.inr b := by
      change copySeen (fallback b) (fun i => (z.1 i, twoPointTagTarget bit t (z.1 i))) z.2 _ = _
      rw [hf,copySeen_eq_of_unseen]
      · rfl
      · simp
    have hPr := tagCoinKernel_apply (hA false) (hA true) sx (twoPointTagTarget bit t z.2)
    change κ sx _ = _ at hPr
    rw [hGuess false,hGuess true] at hPr
    have hb : z.2 = true := congrArg Prod.snd hf
    rw [hb] at hPr
    have hHalf : κ sx {twoPointTagTarget bit t true} = 1/2 := by
      cases he : bit t <;> simpa [he,twoPointTagTarget] using hPr
    rw [hb,hHalf]
    norm_num
  · by_cases hg : z = (fun _ => true,false)
    · rw [tagKernelPenalty, if_neg hf, if_pos hg, zero_add]
      exact sub_le_self _ ENNReal.toReal_nonneg
    · rw [tagKernelPenalty,if_neg hf,if_neg hg,zero_add]
      have hSeen := exists_seen_of_not_unseen (fun h => h.elim hf hg)
      have hCopy (b : Bool) : A b sx = twoPointTagTarget bit t z.2 :=
        copySeen_eq_of_seen _ _ _ _ _ hSeen
      rw [show κ sx {twoPointTagTarget bit t z.2} = 1 by
        dsimp only [κ]
        rw [tagCoinKernel_apply,hCopy false,hCopy true,if_pos rfl,ENNReal.add_halves]]
      simp

/-- Exact randomized minimax error of the two-point experiment. -/
theorem twoPointTagRandomizedRisk_eq {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T]
    {valid : Set T} {bit : T → Bool} (hbit : NoMeasurableTagDecision valid bit)
    (n : ℕ) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    sInf {r | ∃ κ : Kernel (LabeledSample Bool (T ⊕ Bool) n × Bool) (T ⊕ Bool),
      IsMarkovKernel κ ∧ ∀ t ∈ valid, twoPointTagKernelLoss p hp₀ hp₁ bit t κ ≤ r} =
      p*(1-p)^n/2+(1-p)*p^n := by
  obtain ⟨defaultTag,_,_⟩ := hbit (fun _ => false) measurable_const
  obtain ⟨κ,hκ,hUP⟩ := exists_twoPointTagKernelLoss_upper defaultTag bit n hp₀ hp₁
  have hUpper : p*(1-p)^n/2+(1-p)*p^n ∈
      {r | ∃ κ : Kernel (LabeledSample Bool (T ⊕ Bool) n × Bool) (T ⊕ Bool),
        IsMarkovKernel κ ∧ ∀ t ∈ valid, twoPointTagKernelLoss p hp₀ hp₁ bit t κ ≤ r} :=
    ⟨κ,hκ,fun t _ => hUP t⟩
  have hLower (r : ℝ) (hr : ∃ κ : Kernel (LabeledSample Bool (T ⊕ Bool) n × Bool) (T ⊕ Bool),
      IsMarkovKernel κ ∧ ∀ t ∈ valid, twoPointTagKernelLoss p hp₀ hp₁ bit t κ ≤ r) :
      p*(1-p)^n/2+(1-p)*p^n ≤ r := by
    obtain ⟨B,hB,hV⟩ := hr
    letI := hB
    obtain ⟨t,ht,hL⟩ := exists_twoPointTagKernelLoss_lower hbit hp₀ hp₁ B
    exact hL.trans (hV t ht)
  exact le_antisymm (csInf_le ⟨_,fun r hr => hLower r hr⟩ hUpper)
    (le_csInf ⟨_,hUpper⟩ hLower)

/-- The joint event that none of the `m` maximal-tag columns reveals its bit
in training and some such column needs the bit at test time. -/
theorem maximalTagEvent_probability_le {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) {n : ℕ}
    (hHalf : q^n ≤ 1/2) (m : ℕ) : q^(n*m)*(1-q^m) ≤ (1-q)*q^n := by
  have hp : 0 ≤ 1-q := sub_nonneg.mpr hq₁
  have hu (k : ℕ) : 1-q^k ≤ (k : ℝ)*(1-q) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hqpow : q^k ≤ 1 := pow_le_one₀ hq₀ hq₁
      have he := mul_le_mul_of_nonneg_right hqpow hp
      simp only [pow_succ,Nat.cast_succ]
      linarith
  have h₀ : 0 ≤ q^n := pow_nonneg hq₀ _
  have hx (k : ℕ) : ((k : ℝ)+1)*(q^n)^(k+1) ≤ q^n := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he : ((k : ℝ)+1+1)*(q^n) ≤ (k : ℝ)+1 := by
        have h := mul_le_mul_of_nonneg_left hHalf (show 0 ≤ (k : ℝ)+1+1 by positivity)
        linarith [Nat.cast_nonneg (α := ℝ) k]
      calc
        _ = (((k : ℝ)+1+1)*(q^n))*(q^n)^(k+1) := by rw [Nat.cast_succ,pow_succ]; ring
        _ ≤ ((k : ℝ)+1)*(q^n)^(k+1) := mul_le_mul_of_nonneg_right he (pow_nonneg h₀ _)
        _ ≤ q^n := ih
  calc
    q^(n*m)*(1-q^m) ≤ q^(n*m)*((m : ℝ)*(1-q)) :=
      mul_le_mul_of_nonneg_left (hu m) (pow_nonneg hq₀ _)
    _ = (1-q)*((m : ℝ)*(q^n)^m) := by rw [pow_mul]; ring
    _ ≤ (1-q)*q^n := by
      apply mul_le_mul_of_nonneg_left _ hp
      cases m with
      | zero => simpa using h₀
      | succ k => simpa only [Nat.cast_succ] using hx k

end LeanPapers.DirectSums.Risk
