import LeanPapers.DirectSums.Risk.ReserveConstantLoss
import LeanPapers.DirectSums.Risk.MeasurableMenuGrid

/-! Measurable, deterministic simulation of a finite predictive menu in the
standard Borel iid model, with no restriction on the data law. -/

open MeasureTheory Set
open scoped Classical BigOperators

noncomputable section

namespace LeanPapers.DirectSums.Risk

private theorem error_pair_measurable (Y : Type*) [MeasurableSpace Y] [MeasurableEq Y] :
    Measurable (fun y : Y × Y => error y.1 y.2) :=
  Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) measurable_const measurable_const

private theorem grid_error_sum {Q Y W : Type*} [Fintype W]
    (labels : Q → W → Y) (p : Q → Law W) {m : ℕ} (a : Q → Fin m → Y)
    (ha : ∀ q y, (m:ℝ)*menuLabelMass (labels q) (p q) y-1 ≤
      (Fintype.card {r : Fin m // a q r = y}:ℝ)) (q : Q) (y : Y) :
    (∑ i, error (a q i) y) ≤ (m:ℝ)*(1-menuLabelMass (labels q) (p q) y)+1 := by
  have hc : (∑ i : Fin m, if a q i = y then (1:ℝ) else 0) =
      (Fintype.card {r : Fin m // a q r = y}:ℝ) := by
    rw [Fintype.card_subtype,Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  have hEq (i : Fin m) : error (a q i) y = 1-(if a q i = y then (1:ℝ) else 0) := by
    by_cases hi : a q i = y <;> simp [error,hi]
  simp_rw [hEq]
  rw [Finset.sum_sub_distrib,hc,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  linarith [ha q y]

set_option maxHeartbeats 2000000 in
/-- An independent reserved iid block deterministically simulates any
jointly measurable finite menu. Its additional loss is at most `2/(k+1)`.
The same decoder works before the test law and context map are specified. -/
theorem exists_measurable_reserveMenuDecoder
    {Q X Y W : Type*} [MeasurableSpace Q] [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] [MeasurableEq Y]
    [Fintype W] [Nonempty W] (labels : Q → W → Y) (p : Q → Law W)
    (hl : ∀ i, Measurable (fun q => labels q i)) (hp : ∀ i, Measurable (fun q => (p q).mass i)) (k : ℕ) :
    ∃ B : (Fin (k+1) → X × Y) → Q → Y, Measurable (fun sq : (Fin (k+1) → X×Y) × Q => B sq.1 sq.2) ∧
      ∀ D : Measure (X×Y), IsProbabilityMeasure D → ∀ C : X → Q, Measurable C →
        (∫ s : Fin (k+1) → X×Y, ∫ z, error (B s (C z.1)) z.2 ∂D ∂Measure.pi (fun _ => D)) ≤
          (∫ z, 1-menuLabelMass (labels (C z.1)) (p (C z.1)) z.2 ∂D)+2/((k:ℝ)+1) := by
  let S := Fin (k+1) → X × Y
  let key := embeddingReal S
  have hKey := measurableEmbedding_embeddingReal S
  letI : MeasurableEq X := ⟨by
    let e := measurableEmbedding_embeddingReal X
    change MeasurableSet {z : X × X | z.1 = z.2}
    simpa only [Function.comp_apply,e.injective.eq_iff] using measurableSet_eq_fun
      (e.measurable.comp measurable_fst) (e.measurable.comp measurable_snd)⟩
  letI : MeasurableEq (X×Y) := ⟨by
    change MeasurableSet {z : (X×Y) × (X×Y) | z.1 = z.2}
    simpa only [Prod.ext_iff] using
      (measurableSet_eq_fun (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd)).inter
      (measurableSet_eq_fun (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd))⟩
  choose grid hGridM hGrid using exists_measurable_menu_grid labels p hl hp
  let j₀ : W := Classical.choice inferInstance
  let lookup (mr : ℕ × ℕ) (q : Q) : Y :=
    if hr : mr.2 < mr.1 then grid mr.1 q ⟨mr.2,hr⟩ else labels q j₀
  have hLookup : Measurable (fun z : (ℕ×ℕ) × Q => lookup z.1 z.2) := by
    apply measurable_from_prod_countable_right
    intro mr
    by_cases hr : mr.2 < mr.1
    · simpa only [lookup,dif_pos hr] using (hGridM mr.1).comp (measurable_id.prodMk measurable_const)
    · simpa only [lookup,dif_neg hr] using hl j₀
  let B (s : S) (q : Q) : Y := if ConstantSample s then (s 0).2
    else lookup ((sampleOrbit s).card,reserveRank key s) q
  have hBM : Measurable (fun sq : S×Q => B sq.1 sq.2) := by
    apply Measurable.ite ((measurableSet_constantReserve (k+1)).preimage measurable_fst)
    · exact measurable_snd.comp ((measurable_pi_apply 0).comp measurable_fst)
    · exact hLookup.comp ((measurable_reserveOrbitSize.prodMk (measurable_reserveRank hKey.measurable)).comp
        measurable_fst |>.prodMk measurable_snd)
  refine ⟨B,hBM,fun D hD C hC => ?_⟩
  letI := hD
  let μ := Measure.pi (fun _ : Fin (k+1) => D)
  let loss (z : X×Y) := 1-menuLabelMass (labels (C z.1)) (p (C z.1)) z.2
  let err (s : S) (z : X×Y) := error (B s (C z.1)) z.2
  let extra (s : S) (z : X×Y) := if ConstantSample s then error (s 0).2 z.2 else 1/((k:ℝ)+1)
  have hErrM : Measurable (fun z : S × (X×Y) => err z.1 z.2) :=
    (error_pair_measurable Y).comp
      ((hBM.comp (measurable_fst.prodMk (hC.comp (measurable_fst.comp measurable_snd)))).prodMk
        (measurable_snd.comp measurable_snd))
  have hExtraM : Measurable (fun z : S×(X×Y) => extra z.1 z.2) :=
    Measurable.ite ((measurableSet_constantReserve (k+1)).preimage measurable_fst)
      ((error_pair_measurable Y).comp
        ((measurable_snd.comp ((measurable_pi_apply 0).comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_snd))) measurable_const
  have hExtraB (s : S) (z : X×Y) : 0 ≤ extra s z ∧ extra s z ≤ 1 := by
    unfold extra
    split_ifs
    · exact ⟨error_nonneg _ _,error_le_one _ _⟩
    · exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by norm_num)⟩
  have hLossM : Measurable loss := by
    apply Measurable.const_sub
    unfold menuLabelMass
    exact Finset.measurable_sum _ (fun i _ =>
      Measurable.ite (measurableSet_eq_fun ((hl i).comp (hC.comp measurable_fst)) measurable_snd)
        ((hp i).comp (hC.comp measurable_fst)) measurable_const)
  have hLoss₀ (z : X×Y) : 0 ≤ loss z := sub_nonneg.mpr (menuLabelMass_le_one _ _ _)
  have hLoss₁ (z : X×Y) : loss z ≤ 1 := sub_le_self _ (menuLabelMass_nonneg _ _ _)
  have hOrbit (z : X×Y) (s : S) :
      (∑ t ∈ sampleOrbit s, err t z) ≤ ∑ t ∈ sampleOrbit s, (loss z+extra t z) := by
    by_cases hs : ConstantSample s
    · apply Finset.sum_le_sum
      intro t ht
      have he := constantSample_of_mem_sampleOrbit hs ht
      subst t
      simp only [err,B,extra,if_pos hs]
      exact le_add_of_nonneg_left (hLoss₀ z)
    · let O := sampleOrbit s
      let e := reserveRankEquiv key hKey.injective s
      have hTerms (t : S) (ht : t ∈ O) :  ¬ ConstantSample t := by
        intro hCon
        have htS : s ∈ sampleOrbit t := (sampleOrbit_eq_of_mem ht).symm ▸ mem_sampleOrbit_self s
        exact hs ((constantSample_of_mem_sampleOrbit hCon htS).symm ▸ hCon)
      have hEq (t : O) : B t.val (C z.1) = grid O.card (C z.1) (e t) := by
        have heO : sampleOrbit t.val = O := sampleOrbit_eq_of_mem t.property
        have hLt : reserveRank key t.val < O.card := (reserveRank_lt_size key _).trans_eq (congrArg Finset.card heO)
        have heMR : ((sampleOrbit t.val).card,reserveRank key t.val) = (O.card,reserveRank key t.val) := by rw [heO]
        have hL : B t.val (C z.1) = lookup ((sampleOrbit t.val).card,reserveRank key t.val) (C z.1) :=
          if_neg (hTerms _ t.property)
        rw [hL,heMR]
        change (if hr : reserveRank key t.val < O.card then grid O.card (C z.1) ⟨reserveRank key t.val,hr⟩
          else labels (C z.1) j₀) = _
        rw [dif_pos hLt]
        rfl
      have hSum : (∑ t ∈ O, err t z) = ∑ r : Fin O.card, error (grid O.card (C z.1) r) z.2 := by
        rw [← Finset.sum_coe_sort O]
        calc
          _ = ∑ t : O, error (grid O.card (C z.1) (e t)) z.2 := by
            apply Finset.sum_congr rfl
            intro t _
            exact congrArg (fun y => error y z.2) (hEq t)
          _ = _ := e.sum_comp (fun r => error (grid O.card (C z.1) r) z.2)
      rw [hSum]
      have hM : ((k:ℝ)+1) ≤ O.card := by exact_mod_cast card_sampleOrbit_ge_of_nonconstant s hs
      have hdiv : 1 ≤ (O.card:ℝ)*(1/((k:ℝ)+1)) := by
        rw [mul_one_div, one_le_div₀ (by positivity)]
        exact hM
      have hSum' : (∑ t ∈ O, (loss z+extra t z)) = (O.card:ℝ)*(loss z+1/((k:ℝ)+1)) := by
        calc
          _ = ∑ _t ∈ O, (loss z+1/((k:ℝ)+1)) := Finset.sum_congr rfl
            (fun t ht => by simp only [extra,if_neg (hTerms t ht)])
          _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]
      rw [hSum',mul_add]
      exact (grid_error_sum labels p _ (hGrid O.card) (C z.1) z.2).trans (add_le_add_right hdiv _)
  have hErrInt : Integrable (Function.uncurry err) (μ.prod D) := (integrable_const (1:ℝ)).mono'
    hErrM.aestronglyMeasurable (ae_of_all _ (fun ⟨s,z⟩ => by
      change ‖error (B s (C z.1)) z.2‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg (error_nonneg _ _)]
      exact error_le_one _ _))
  let bound (s : S) (z : X×Y) := loss z+extra s z
  have hBoundM : Measurable (Function.uncurry bound) := (hLossM.comp measurable_snd).add hExtraM
  have hBoundInt : Integrable (Function.uncurry bound) (μ.prod D) := (integrable_const (2:ℝ)).mono'
    hBoundM.aestronglyMeasurable (ae_of_all _ (fun ⟨s,z⟩ => by
      change ‖loss z+extra s z‖ ≤ 2
      rw [Real.norm_eq_abs,abs_of_nonneg (add_nonneg (hLoss₀ _) (hExtraB s z).1)]
      linarith [hLoss₁ z,(hExtraB s z).2]))
  have hPoint (z : X×Y) : (∫ s, err s z ∂μ) ≤ ∫ s, bound s z ∂μ := by
    apply integral_iid_le_of_orbit_sums D _ _ ?_ ?_ (fun s => hOrbit z s)
    · exact (integrable_const (1:ℝ)).mono'
        (hErrM.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (ae_of_all _ (fun s => by
          change ‖error (B s (C z.1)) z.2‖ ≤ 1
          rw [Real.norm_eq_abs,abs_of_nonneg (error_nonneg _ _)]
          exact error_le_one _ _))
    · exact (integrable_const (2:ℝ)).mono'
        (hBoundM.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (ae_of_all _ (fun s => by
          change ‖loss z+extra s z‖ ≤ 2
          rw [Real.norm_eq_abs,abs_of_nonneg (add_nonneg (hLoss₀ _) (hExtraB s z).1)]
          linarith [hLoss₁ z,(hExtraB s z).2]))
  have hMain : (∫ s, ∫ z, err s z ∂D ∂μ) ≤ ∫ s, ∫ z, bound s z ∂D ∂μ := by
    rw [integral_integral_swap hErrInt,integral_integral_swap hBoundInt]
    exact integral_mono hErrInt.integral_prod_right hBoundInt.integral_prod_right hPoint
  have hlInt : Integrable loss D := (integrable_const (1:ℝ)).mono' hLossM.aestronglyMeasurable
    (ae_of_all _ (fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hLoss₀ _)]; exact hLoss₁ z))
  have heInt (s : S) : Integrable (extra s) D :=
    (integrable_const (1:ℝ)).mono'
      (hExtraM.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ (fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hExtraB s z).1]; exact (hExtraB s z).2))
  have hExtraInt : Integrable (Function.uncurry extra) (μ.prod D) :=
    (integrable_const (1:ℝ)).mono' hExtraM.aestronglyMeasurable
      (ae_of_all _ (fun ⟨s,z⟩ => by
        change ‖extra s z‖ ≤ 1
        rw [Real.norm_eq_abs,abs_of_nonneg (hExtraB s z).1]
        exact (hExtraB s z).2))
  have hExtraBound : (∫ s, ∫ z, extra s z ∂D ∂μ) ≤ 2/((k:ℝ)+1) := by
    have hCnst := iid_constantReserve_loss_le D k (fun a : (X×Y) × (X×Y) => error a.1.2 a.2.2)
      ((error_pair_measurable Y).comp ((measurable_snd.comp measurable_fst).prodMk
        (measurable_snd.comp measurable_snd))) (fun _ _ => ⟨error_nonneg _ _,error_le_one _ _⟩)
      (fun z => by simp [error])
    let c (s : S) := if ConstantSample s then ∫ z, error (s 0).2 z.2 ∂D else 0
    have hPair : Measurable (fun a : S×(X×Y) => error (a.1 0).2 a.2.2) :=
      (error_pair_measurable Y).comp
        ((measurable_snd.comp ((measurable_pi_apply 0).comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_snd))
    have hcM : Measurable c := Measurable.ite (measurableSet_constantReserve (k+1))
      (hPair.stronglyMeasurable.integral_prod_right' (ν := D)).measurable measurable_const
    have hC₀ (s : S) : 0 ≤ c s := by
      unfold c
      split_ifs
      · exact integral_nonneg (fun _ => error_nonneg _ _)
      · norm_num
    have hC₁ (s : S) : c s ≤ 1 := by
      unfold c
      split_ifs
      · exact (integral_mono_of_nonneg (μ := D) (ae_of_all _ (fun _ => error_nonneg _ _))
          (integrable_const (1:ℝ)) (ae_of_all _ (fun _ => error_le_one _ _))).trans_eq (by simp)
      · norm_num
    have hcInt : Integrable c μ := (integrable_const (1:ℝ)).mono' hcM.aestronglyMeasurable
      (ae_of_all _ (fun s => by rw [Real.norm_eq_abs,abs_of_nonneg (hC₀ s)]; exact hC₁ s))
    have hPoint' (s : S) : (∫ z, extra s z ∂D) ≤ c s+1/((k:ℝ)+1) := by
      by_cases hs : ConstantSample s
      · simp only [extra,c,hs,if_true]
        exact le_add_of_nonneg_right (by positivity)
      · simp [extra,c,hs]
    have hI := integral_mono hExtraInt.integral_prod_left (hcInt.add (integrable_const _)) hPoint'
    have hS := integral_add hcInt (integrable_const (μ := μ) (1/((k:ℝ)+1)))
    have hReal := hI.trans_eq hS
    simp only [integral_const,probReal_univ,one_smul] at hReal
    change (∫ s, c s ∂μ) ≤ _ at hCnst
    calc
      _ ≤ (∫ s, c s ∂μ)+1/((k:ℝ)+1) := hReal
      _ ≤ 1/((k:ℝ)+1)+1/((k:ℝ)+1) := add_le_add_left hCnst _
      _ = _ := by ring
  change (∫ s, ∫ z, err s z ∂D ∂μ) ≤ _
  simp_rw [bound,integral_add hlInt (heInt _)] at hMain
  have hS := integral_add (integrable_const (μ := μ) (∫ z, loss z ∂D)) hExtraInt.integral_prod_left
  have hReal := hMain.trans_eq hS
  simp only [integral_const,probReal_univ,one_smul] at hReal
  change _ ≤ (∫ z, loss z ∂D)+2/((k:ℝ)+1)
  exact hReal.trans (add_le_add_right hExtraBound _)

end LeanPapers.DirectSums.Risk
