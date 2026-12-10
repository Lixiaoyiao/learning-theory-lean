import LeanPapers.DirectSums.Risk.DiffuseMatchedAgnostic
import LeanPapers.DirectSums.Risk.FiniteSentinelAgnostic
import LeanPapers.DirectSums.Risk.CountableLogFreeLower

/-! The finite-hypothesis agnostic upper bound for arbitrary measurable data laws. -/

open MeasureTheory
open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

open FiniteHypothesisQuotient

/-- A probability measure on a finite discrete space, expressed as a finite law. -/
def finiteProbabilityLaw {Z : Type*} [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (μ : Measure Z) [IsProbabilityMeasure μ] : Law Z where
  mass z := μ.real {z}
  mass_nonneg _ := ENNReal.toReal_nonneg
  sum_mass := by
    simpa only [integral_const,probReal_univ,one_smul,smul_eq_mul,mul_one] using
      (integral_fintype (integrable_const (μ := μ) (1 : ℝ))).symm

private theorem finiteProbabilityLaw_integral {Z : Type*} [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (μ : Measure Z) [IsProbabilityMeasure μ] (f : Z → ℝ) :
    (∫ z, f z ∂μ) = (finiteProbabilityLaw μ).expect f := by
  rw [integral_fintype .of_finite]
  rfl

/-- Integrating against an iid finite measure agrees with the finite-law expectation. -/
theorem finiteProbabilityLaw_iid_integral {Z : Type*} [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    (n : ℕ) (f : (Fin n → Z) → ℝ) :
    (∫ s, f s ∂Measure.pi (fun _ : Fin n => μ)) =
      (Law.pi (fun _ : Fin n => finiteProbabilityLaw μ)).expect f := by
  rw [integral_fintype .of_finite]
  unfold Law.expect
  apply Finset.sum_congr rfl
  intro a _
  simp only [measureReal_def,Measure.pi_singleton,ENNReal.toReal_prod,
    smul_eq_mul,Law.pi,finiteProbabilityLaw]

private theorem finiteProbabilityLaw_excess {U V : Type*} [Fintype U] [Fintype V]
    [MeasurableSpace U] [MeasurableSingletonClass U] [MeasurableSpace V] [MeasurableSingletonClass V]
    (μ : Measure (U×V)) [IsProbabilityMeasure μ] {n : ℕ}
    (F : Set (U → V)) (A : Learner U V n) :
    measuredAgnosticExcess F μ A = agnosticExcess F (finiteProbabilityLaw μ) A := by
  unfold measuredAgnosticExcess agnosticExcess expectedLoss populationLoss
  simp_rw [finiteProbabilityLaw_integral μ]
  rw [finiteProbabilityLaw_iid_integral,Law.expect_iid_insert (finiteProbabilityLaw μ) 0]
  simp [Fin.insertNth_zero',Fin.tail_def]

private theorem encoded_ne_empty {X Y : Type*} {H : Set (X → Y)}
    (f : ↥H) (u : Input H) : encoded H f u ≠ (fun _ => false) := by
  have he : (encoded H f u) f = true := by
    rw [← input_representative H u,encoded_input]
    simp [label]
  intro h
  rw [h] at he
  exact Bool.noConfusion he

private theorem decode_error_le_of_nonemptyCode {X Y : Type*} {H : Set (X → Y)}
    (default : ↥H) (z : X × Y) (w : Label H) (hw : w ≠ (fun _ => false)) :
    error (decode H default z.1 w) z.2 ≤ error w (label H z) := by
  by_cases hs : ∃ f : ↥H, f.val z.1 = z.2
  · exact error_decode_le_of_match H default z.1 z.2 w hs
  · have he : label H z = fun _ => false := by
      funext f
      exact decide_eq_false (fun h => hs ⟨f,h⟩)
    simpa [he,error,hw] using error_le_one (decode H default z.1 w) z.2

set_option maxHeartbeats 1500000 in
/-- Finite measurable classes on arbitrary data spaces admit one jointly
measurable deterministic learner for every joint law and an explicit split budget. -/
theorem exists_measurable_finiteClass_agnosticUpper_scheduled {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y]
    {H : Set (X → Y)} [Finite ↥H] (hH : H.Nonempty) (hMeas : ∀ f ∈ H, Measurable f)
    {d v n : ℕ} (hd : 0 < d) (hD : DS.AtMost H 1 d) (hN : natarajanAtMost H v)
    (hv : 0 < v) (hn : 0 < n) (reserve K : ℕ) :
    ∃ A : Learner X Y ((reserve+1)+n),
      Measurable (fun sx : LabeledSample X Y ((reserve+1)+n) × X => A sx.1 sx.2) ∧
      ∀ μ : Measure (X × Y), IsProbabilityMeasure μ → measuredAgnosticExcess H μ A ≤
        finiteAgnosticUpperConstant*agnosticEnvelope (n : ℝ) (d : ℝ) (v : ℝ) +
          ((K : ℝ)+1)⁻¹ + 2/((reserve : ℝ)+1) := by
  letI : Fintype (Input H) := Fintype.ofFinite _
  letI : Fintype (Label H) := Fintype.ofFinite _
  let default : ↥H := ⟨hH.choose,hH.choose_spec⟩
  letI : Nonempty ↥H := ⟨default⟩
  let Z := quotientClass H
  have hZ : Z.Nonempty := Set.range_nonempty (encoded H)
  have hAvoid (f : Input H → Label H) (hf : f ∈ Z) (u : Input H) : f u ≠ (fun _ => false) := by
    obtain ⟨g,rfl⟩ := hf
    exact encoded_ne_empty g u
  obtain ⟨B,hSafe,hB⟩ := exists_deterministic_sentinel_agnosticUpper hZ (fun _ => false)
    (encoded H default) (encoded_ne_empty default) hAvoid hd (ds_atMost_quotient default hD)
    (natarajan_atMost_quotient default hN) hv hn reserve K
  let m := (reserve+1)+n
  let compress (z : X × Y) : Input H × Label H := (input H z.1,label H z)
  have hCompress : Measurable compress :=
    ((measurable_input hMeas).comp measurable_fst).prodMk (measurable_label hMeas)
  let A : Learner X Y m := fun s x => decode H default x (B (fun i => compress (s i)) (input H x))
  refine ⟨A,?_,fun μ hμ => ?_⟩
  · have hT : Measurable (fun v : LabeledSample X Y m × X => fun i => compress (v.1 i)) :=
      measurable_pi_iff.mpr (fun i => hCompress.comp ((measurable_pi_apply i).comp measurable_fst))
    have hp : Measurable (fun v : LabeledSample X Y m × X =>
        B (fun i => compress (v.1 i)) (input H v.2)) :=
      (measurable_of_countable (fun sx : LabeledSample (Input H) (Label H) m × Input H =>
        B sx.1 sx.2)).comp (hT.prodMk ((measurable_input hMeas).comp measurable_snd))
    exact (measurable_decode hMeas default).comp (measurable_snd.prodMk hp)
  letI : IsProbabilityMeasure μ := hμ
  let ν := μ.map compress
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hCompress.aemeasurable
  have hPop (f : ↥H) :
      (∫ z, error (encoded H f z.1) z.2 ∂ν) = ∫ z, error (f.val z.1) z.2 ∂μ := by
    rw [show ν = μ.map compress from rfl,integral_map hCompress.aemeasurable
      (measurable_of_countable (fun z : Input H × Label H => error (encoded H f z.1) z.2)).aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all μ (error_encoded_eq H f))
  have hComp : ((fun g : Input H → Label H => ∫ z, error (g z.1) z.2 ∂ν) '' Z) =
      ((fun f : X → Y => ∫ z, error (f z.1) z.2 ∂μ) '' H) := by
    ext r
    constructor
    · rintro ⟨_,⟨f,rfl⟩,rfl⟩
      exact ⟨f.val,f.property,(hPop f).symm⟩
    · rintro ⟨f,hf,rfl⟩
      exact ⟨encoded H ⟨f,hf⟩,⟨⟨f,hf⟩,rfl⟩,hPop ⟨f,hf⟩⟩
  have hPred :
      (∫ s : Fin (m+1) → X × Y, error (A (Fin.tail s) (s 0).1) (s 0).2 ∂Measure.pi (fun _ => μ)) ≤
      (∫ s : Fin (m+1) → Input H × Label H, error (B (Fin.tail s) (s 0).1) (s 0).2
        ∂Measure.pi (fun _ => ν)) := by
    let P := Measure.pi (fun _ : Fin (m+1) => μ)
    let lifted (s : Fin (m+1) → X × Y) := fun i => compress (s i)
    let cost (s : Fin (m+1) → Input H × Label H) := error (B (Fin.tail s) (s 0).1) (s 0).2
    have hMap : P.map lifted = Measure.pi (fun _ : Fin (m+1) => ν) :=
      Measure.pi_map_pi (fun _ => hCompress.aemeasurable)
    have hLifted : Measurable lifted :=
      measurable_pi_iff.mpr (fun i => hCompress.comp (measurable_pi_apply i))
    change _ ≤ ∫ s, cost s ∂Measure.pi (fun _ : Fin (m+1) => ν)
    rw [← hMap,integral_map hLifted.aemeasurable (measurable_of_countable cost).aestronglyMeasurable]
    apply integral_mono_of_nonneg (ae_of_all P (fun _ => error_nonneg _ _))
    · refine (integrable_const (1 : ℝ)).mono'
        ((measurable_of_countable cost).comp hLifted).aestronglyMeasurable (ae_of_all P (fun s => ?_))
      change ‖cost (lifted s)‖ ≤ 1
      simp only [cost,Real.norm_eq_abs,abs_of_nonneg (error_nonneg _ _)]
      exact error_le_one _ _
    · exact ae_of_all P (fun s => decode_error_le_of_nonemptyCode default (s 0)
        (B (Fin.tail (lifted s)) (input H (s 0).1)) (hSafe _ _))
  have hFin : measuredAgnosticExcess Z ν B ≤
      finiteAgnosticUpperConstant*agnosticEnvelope (n : ℝ) (d : ℝ) (v : ℝ) +
        ((K : ℝ)+1)⁻¹ + 2/((reserve : ℝ)+1) :=
    (finiteProbabilityLaw_excess ν Z B).trans_le (hB (finiteProbabilityLaw ν))
  unfold measuredAgnosticExcess at hFin ⊢
  rw [hComp] at hFin
  exact (sub_le_sub_right hPred _).trans hFin

def diffuseFiniteClassUpperConstant : ℝ := 6*finiteAgnosticUpperConstant+9

set_option maxHeartbeats 800000 in
/-- The log-free DS/Natarajan envelope for every positive sample size, with
independent training and reserve blocks of comparable lengths. -/
theorem exists_measurable_finiteClass_agnosticUpper {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y]
    {H : Set (X → Y)} [Finite ↥H] (hH : H.Nonempty) (hMeas : ∀ f ∈ H, Measurable f)
    {d v N : ℕ} (hd : 0 < d) (hD : DS.AtMost H 1 d) (hN : natarajanAtMost H v)
    (hv : 0 < v) (hN₀ : 0 < N) :
    ∃ A : Learner X Y N, Measurable (fun sx : LabeledSample X Y N × X => A sx.1 sx.2) ∧
      ∀ μ : Measure (X × Y), IsProbabilityMeasure μ → measuredAgnosticExcess H μ A ≤
        diffuseFiniteClassUpperConstant*agnosticEnvelope (N : ℝ) (d : ℝ) (v : ℝ) := by
  by_cases hone : N = 1
  · subst N
    obtain ⟨f,hf⟩ := hH
    refine ⟨fun _ => f,(hMeas f hf).comp measurable_snd,fun μ hμ => ?_⟩
    letI : IsProbabilityMeasure μ := hμ
    have hLoss : (∫ s : Fin (1+1) → X×Y, error (f (s 0).1) (s 0).2 ∂Measure.pi (fun _ => μ)) ≤ 1 := by
      simpa only [integral_const,probReal_univ,one_smul] using
        (integral_mono_of_nonneg (μ := Measure.pi (fun _ : Fin (1+1) => μ))
          (ae_of_all _ (fun _ => error_nonneg _ _)) (integrable_const (1 : ℝ))
          (ae_of_all _ (fun _ => error_le_one _ _)))
    have hComp : 0 ≤ sInf ((fun h : X → Y => ∫ z, error (h z.1) z.2 ∂μ) '' H) := by
      apply Real.sInf_nonneg
      rintro _ ⟨g,_,rfl⟩
      exact integral_nonneg (fun _ => error_nonneg _ _)
    have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hE : agnosticEnvelope (1 : ℝ) (d : ℝ) (v : ℝ) = 1 := by
      unfold agnosticEnvelope
      simp only [div_one]
      exact min_eq_left (by linarith [Real.sqrt_nonneg (v : ℝ)])
    unfold measuredAgnosticExcess
    rw [Nat.cast_one,hE,mul_one,diffuseFiniteClassUpperConstant]
    apply (sub_le_self _ hComp).trans (hLoss.trans ?_)
    unfold finiteAgnosticUpperConstant
    linarith [abs_nonneg (poolGameRegretConstant+finiteMenuMomentConstant)]
  · let n := N/2
    let reserve := N-n-1
    let K := n-1
    have hn : 0 < n := by unfold n; omega
    have hNn : N ≤ 3*n := by unfold n; omega
    have hrn : n ≤ reserve+1 := by unfold reserve n; omega
    have hK : K+1 = n := by unfold K; omega
    have hLength : (reserve+1)+n = N := by unfold reserve n; omega
    have hLearner :=
      exists_measurable_finiteClass_agnosticUpper_scheduled hH hMeas hd hD hN hv hn reserve K
    rw [hLength] at hLearner
    obtain ⟨A,hA,hBound⟩ := hLearner
    refine ⟨A,hA,fun μ hμ => (hBound μ hμ).trans ?_⟩
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hN' : 0 < (N : ℝ) := by exact_mod_cast hN₀
    have hNn' : (N : ℝ) ≤ 3*(n : ℝ) := by exact_mod_cast hNn
    have hrn' : (n : ℝ) ≤ (reserve : ℝ)+1 := by exact_mod_cast hrn
    have hK' : (K : ℝ)+1 = (n : ℝ) := by exact_mod_cast hK
    have hRate : agnosticEnvelope (n : ℝ) (d : ℝ) (v : ℝ) ≤
        6*agnosticEnvelope (N : ℝ) (d : ℝ) (v : ℝ) := by
      have hProduct : agnosticEnvelope (N : ℝ) (3*(d : ℝ)) (3*(v : ℝ)) ≤
          6*agnosticEnvelope (N : ℝ) (d : ℝ) (v : ℝ) := by
        simpa only [show (2 : ℝ)*3 = 6 by norm_num] using
          (agnosticEnvelope_product_le hN' (by norm_num : (1:ℝ) ≤ 3)
            (r := 3) (dProduct := 3*(d : ℝ)) (vProduct := 3*(v : ℝ))
            (by nlinarith : 3*(d : ℝ) ≤ 2*3*(d : ℝ)) le_rfl)
      refine le_trans ?_ hProduct
      have hDiv (x : ℝ) (hx : 0 ≤ x) : x/(n : ℝ) ≤ (3*x)/(N : ℝ) :=
        (div_le_div_iff₀ hn' hN').mpr (by nlinarith [mul_le_mul_of_nonneg_left hNn' hx])
      unfold agnosticEnvelope
      exact min_le_min le_rfl (add_le_add (hDiv _ (by positivity))
        (Real.sqrt_le_sqrt (hDiv _ (by positivity))))
    have hE : (N : ℝ)⁻¹ ≤ agnosticEnvelope (N : ℝ) (d : ℝ) (v : ℝ) := by
      have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN₀
      have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
      unfold agnosticEnvelope
      rw [← one_div]
      exact le_min (by exact (div_le_one₀ hN').mpr hN1)
        ((div_le_div_of_nonneg_right hd1 hN'.le).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
    have hAdd : ((K : ℝ)+1)⁻¹ + 2/((reserve : ℝ)+1) ≤ 9*agnosticEnvelope (N : ℝ) (d : ℝ) (v : ℝ) := by
      rw [hK', ← one_div]
      have hr : 2/((reserve : ℝ)+1) ≤ 2/(n : ℝ) := div_le_div_of_nonneg_left (by norm_num) hn' hrn'
      have hb : (3:ℝ)/n ≤ 9/(N : ℝ) := (div_le_div_iff₀ hn' hN').mpr (by linarith)
      have hs : (9:ℝ)/N ≤ 9*agnosticEnvelope (N : ℝ) (d : ℝ) (v : ℝ) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hE (by norm_num)
      calc
        _ ≤ 1/(n : ℝ)+2/(n : ℝ) := add_le_add le_rfl hr
        _ = 3/(n : ℝ) := by rw [← add_div]; norm_num
        _ ≤ _ := hb.trans hs
    have hC : 0 ≤ finiteAgnosticUpperConstant := by unfold finiteAgnosticUpperConstant; positivity
    have hx := mul_le_mul_of_nonneg_left hRate hC
    unfold diffuseFiniteClassUpperConstant
    linarith

end LeanPapers.DirectSums.Risk
