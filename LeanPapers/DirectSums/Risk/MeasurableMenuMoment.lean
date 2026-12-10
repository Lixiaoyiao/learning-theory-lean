import LeanPapers.DirectSums.Risk.MeasurableMenuShares
import LeanPapers.DirectSums.Risk.WeightedStages
import Mathlib.MeasureTheory.Integral.Prod

/-! The inverse-weight and omitted-hit bounds for measurable menus. -/

namespace LeanPapers.DirectSums.Risk

open MeasureTheory
open scoped BigOperators Classical
noncomputable section

variable {X Y Q : Type*}

/-- The retained inverse-weight hit of a comparator for a measurable label mass. -/
def menuInverseHit (w : Q × (X × Y) → ℝ) (h : X → Y) (p : Q × (X × Y)) : ℝ :=
  if h p.2.1 = p.2.2 ∧ 0 < w p then w p ^ (-(1/8:ℝ)) else 0

/-- The omitted hit of a comparator for a measurable label mass. -/
def menuOmittedHit (w : Q × (X × Y) → ℝ) (h : X → Y) (p : Q × (X × Y)) : ℝ :=
  if h p.2.1 = p.2.2 ∧ w p = 0 then 1 else 0

private theorem menuBounds_point {J : ℕ}
    (L : Q → Fin J → X → Finset Y) (default : Y) (w : Q × (X × Y) → ℝ)
    (lower : Fin J → ℝ) (hlower : ∀ j, 0 < lower j)
    (hdefault : ∀ p : Q × (X × Y), p.2.2 = default → 1/2 ≤ w p)
    (hstage : ∀ (p : Q × (X × Y)) j, p.2.2 ∈ L p.1 j p.2.1 → lower j ≤ w p)
    (hpos : ∀ p : Q × (X × Y), 0 < w p → p.2.2 = default ∨ ∃ j, p.2.2 ∈ L p.1 j p.2.1)
    (h : X → Y) (p : Q × (X × Y)) :
    menuOmittedHit w h p ≤ residualHit h (stagePrefix (L p.1) J) p.2 ∧
    menuInverseHit w h p ≤ (1/2:ℝ)^(-(1/8:ℝ)) +
      ∑ j, lower j ^ (-(1/8:ℝ)) * firstStageHit (L p.1) h j p.2 := by
  let T (j : Fin J) := lower j^(-(1/8:ℝ))*firstStageHit (L p.1) h j p.2
  have hT (j : Fin J) : 0 ≤ T j := by
    apply mul_nonneg (Real.rpow_nonneg (hlower j).le _)
    unfold firstStageHit
    split <;> norm_num
  have hsum : 0 ≤ ∑ j : Fin J, T j := Finset.sum_nonneg (fun j _ => hT j)
  have hbase : 0 ≤ (1/2:ℝ)^(-(1/8:ℝ)) := Real.rpow_nonneg (by norm_num) _
  constructor
  · by_cases hh : h p.2.1 = p.2.2
    · by_cases hz : w p = 0
      · have hn : p.2.2 ∉ stagePrefix (L p.1) J p.2.1 := by
          intro he
          obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp he
          exact (hlower j).not_ge ((hstage p j hj).trans_eq hz)
        simp [menuOmittedHit,residualHit,hh,hz,hn]
      · simpa [menuOmittedHit,hh,hz] using (show 0 ≤ residualHit h (stagePrefix (L p.1) J) p.2 by
          unfold residualHit
          split <;> norm_num)
    · simp [menuOmittedHit,residualHit,hh]
  · change menuInverseHit w h p ≤ _ + ∑ j, T j
    by_cases hh : h p.2.1 = p.2.2
    · by_cases hp : 0 < w p
      · rcases hpos p hp with hd|⟨j,hj⟩
        · have H := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 1/2) (hdefault p hd)
            (show -(1/8:ℝ) ≤ 0 by norm_num)
          exact (by simpa [menuInverseHit,hh,hp] using H : menuInverseHit w h p ≤ _).trans
            (le_add_of_nonneg_right hsum)
        · let S := (Finset.univ : Finset (Fin J)).filter (fun k => p.2.2 ∈ L p.1 k p.2.1)
          have hS : S.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
          let k := S.min' hS
          have hk : p.2.2 ∈ L p.1 k p.2.1 := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
          have hearlier (l : Fin J) (hl : l < k) : p.2.2 ∉ L p.1 l p.2.1 :=
            fun hm => (not_le_of_gt hl) (S.min'_le l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩))
          have hTk : T k = lower k^(-(1/8:ℝ)) := by
            simp only [T,firstStageHit,if_pos (show h p.2.1 = p.2.2 ∧ p.2.2 ∈ L p.1 k p.2.1 ∧
              ∀ l < k, p.2.2 ∉ L p.1 l p.2.1 from ⟨hh,hk,hearlier⟩),mul_one]
          have H := Real.rpow_le_rpow_of_nonpos (hlower k) (hstage p k hk)
            (show -(1/8:ℝ) ≤ 0 by norm_num)
          rw [← hTk] at H
          exact (by simpa [menuInverseHit,hh,hp] using H : menuInverseHit w h p ≤ T k).trans
            ((Finset.single_le_sum (fun j _ => hT j) (Finset.mem_univ k)).trans (le_add_of_nonneg_left hbase))
      · simpa [menuInverseHit,hh,hp] using add_nonneg hbase hsum
    · simpa [menuInverseHit,hh] using add_nonneg hbase hsum

variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y] [MeasurableSpace Q]

omit [MeasurableEq Y] in
private theorem measurableSet_stagePrefix {J : ℕ} (L : Q → Fin J → X → Finset Y)
    (hL : ∀ j, MeasurableMenuGraph (fun q => L q j)) (k : ℕ) :
    MeasurableSet {p : Q × (X × Y) | p.2.2 ∈ stagePrefix (L p.1) k p.2.1} := by
  have H : {p : Q × (X × Y) | p.2.2 ∈ stagePrefix (L p.1) k p.2.1} =
      ⋃ j : {j : Fin J // j.val < k}, {p : Q × (X × Y) | p.2.2 ∈ L p.1 j.1 p.2.1} := by
    ext p
    simp only [stagePrefix,Set.mem_setOf_eq,Set.mem_iUnion,Finset.mem_biUnion,Finset.mem_filter,
      Finset.mem_univ,true_and,Subtype.exists]
    exact exists_congr (fun _ => (exists_prop).symm)
  rw [H]
  exact MeasurableSet.iUnion (fun j => hL j.val)

private theorem measurableSet_hit {h : X → Y} (hh : Measurable h) :
    MeasurableSet {p : Q × (X × Y) | h p.2.1 = p.2.2} :=
  measurableSet_eq_fun (hh.comp (measurable_fst.comp measurable_snd)) (measurable_snd.comp measurable_snd)

private theorem menuIndicator_integrable {A : Type*} [MeasurableSpace A]
    {μ : Measure A} [IsFiniteMeasure μ] {r : A → Prop} [DecidablePred r] (hs : MeasurableSet {z | r z}) :
    Integrable (fun z => if r z then (1:ℝ) else 0) μ :=
  Integrable.of_bound (Measurable.ite hs measurable_const measurable_const).aestronglyMeasurable
    1 (Filter.Eventually.of_forall (fun z => by by_cases h : r z <;> simp [h]))

set_option maxHeartbeats 800000 in
/-- Integration of the first-occurrence decomposition. The upper bounds on prefix
residuals may come from any data-dependent construction of the stage menus. -/
theorem measurableMenu_bounds_of_prefix {J : ℕ} (ν : Measure (Q × (X × Y))) [IsProbabilityMeasure ν]
    (L : Q → Fin J → X → Finset Y) (hL : ∀ j, MeasurableMenuGraph (fun q => L q j))
    (default : Y) (w : Q × (X × Y) → ℝ) (hw : Measurable w)
    (lower : Fin J → ℝ) (hlower : ∀ j, 0 < lower j)
    (hdefault : ∀ p : Q × (X × Y), p.2.2 = default → 1/2 ≤ w p)
    (hstage : ∀ (p : Q × (X × Y)) j, p.2.2 ∈ L p.1 j p.2.1 → lower j ≤ w p)
    (hpos : ∀ p : Q × (X × Y), 0 < w p → p.2.2 = default ∨ ∃ j, p.2.2 ∈ L p.1 j p.2.1)
    (h : X → Y) (hh : Measurable h) (rate : ℕ → ℝ)
    (hres : ∀ k ≤ J, (∫ p, residualHit h (stagePrefix (L p.1) k) p.2 ∂ν) ≤ rate k) :
    Integrable (menuInverseHit w h) ν ∧ (∫ p, menuOmittedHit w h p ∂ν) ≤ rate J ∧
    (∫ p, menuInverseHit w h p ∂ν) ≤ (1/2:ℝ)^(-(1/8:ℝ)) +
      ∑ j, lower j^(-(1/8:ℝ))*rate j.val := by
  have hRH (k : ℕ) : Integrable (fun p => residualHit h (stagePrefix (L p.1) k) p.2) ν := by
    unfold residualHit
    apply menuIndicator_integrable
    exact (measurableSet_hit hh).inter (measurableSet_stagePrefix L hL k).compl
  have hFirst (j : Fin J) : Integrable (fun p => firstStageHit (L p.1) h j p.2) ν := by
    have H : {p : Q × (X × Y) | p.2.2 ∉ stagePrefix (L p.1) j.val p.2.1} =
        {p : Q × (X × Y) | ∀ k < j, p.2.2 ∉ L p.1 k p.2.1} := by
      ext p
      constructor
      · intro hp k hk hk'
        exact hp (Finset.mem_biUnion.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩,hk'⟩)
      · intro hp hn
        obtain ⟨k,hk,hk'⟩ := Finset.mem_biUnion.mp hn
        exact hp k (Finset.mem_filter.mp hk).2 hk'
    have hn := (measurableSet_stagePrefix L hL j.val).compl
    change MeasurableSet {p : Q × (X × Y) | p.2.2 ∉ stagePrefix (L p.1) j.val p.2.1} at hn
    rw [H] at hn
    unfold firstStageHit
    apply menuIndicator_integrable
    exact (measurableSet_hit hh).inter ((hL j).inter hn)
  have hO : Integrable (menuOmittedHit w h) ν := by
    unfold menuOmittedHit
    apply menuIndicator_integrable
    exact (measurableSet_hit hh).inter (measurableSet_eq_fun hw measurable_const)
  let C := (1/2:ℝ)^(-(1/8:ℝ))
  let term (j : Fin J) (p : Q × (X × Y)) := lower j^(-(1/8:ℝ))*firstStageHit (L p.1) h j p.2
  have hT (j : Fin J) : Integrable (term j) ν := (hFirst j).const_mul _
  have hiSum : Integrable (fun p => C + ∑ j, term j p) ν :=
    (integrable_const C).add (integrable_finset_sum Finset.univ (fun j _ => hT j))
  have hInvMeas : Measurable (menuInverseHit w h) :=
    Measurable.ite ((measurableSet_hit hh).inter (measurableSet_lt measurable_const hw))
      (hw.pow measurable_const) measurable_const
  have hpoint := menuBounds_point L default w lower hlower hdefault hstage hpos h
  have hInv : Integrable (menuInverseHit w h) ν := hiSum.mono' hInvMeas.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg]
      · exact (hpoint p).2
      · unfold menuInverseHit
        split
        · exact Real.rpow_nonneg (by rename_i H; exact H.2.le) _
        · exact le_rfl))
  refine ⟨hInv,(integral_mono hO (hRH J) (fun p => (hpoint p).1)).trans (hres J le_rfl),?_⟩
  have hm := integral_mono hInv hiSum (fun p => (hpoint p).2)
  rw [integral_add (integrable_const C) (integrable_finset_sum Finset.univ (fun j _ => hT j)),
    integral_const,probReal_univ,one_smul,integral_finset_sum _ (fun j _ => hT j)] at hm
  apply hm.trans (add_le_add le_rfl (Finset.sum_le_sum (fun j _ => ?_)))
  unfold term
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    ((integral_mono (hFirst j) (hRH j.val) (fun p => firstStageHit_le_residual (L p.1) h j p.2)).trans
      (hres j.val j.isLt.le)) (Real.rpow_nonneg (hlower j).le _)

private theorem menuGeometricMoment {J : ℕ} {A D : ℝ} (hA : 0 ≤ A) (hD : 0 < D) :
    (∑ j : Fin J, (D*(1/8:ℝ)^j.val)^(-(1/8:ℝ))*(A*(1/2:ℝ)^j.val)) ≤
      A*D^(-(1/8:ℝ)) / (1 - (1/8:ℝ)^(-(1/8:ℝ))*(1/2)) := by
  let c := -(1/8:ℝ)
  let R := (1/8:ℝ)^c*(1/2)
  have hR : 0 ≤ R := mul_nonneg (Real.rpow_nonneg (by norm_num) _) (by norm_num)
  have hRlt : R < 1 := by
    have ht : (1/8:ℝ)^c < 2 := by
      rw [show (1/8:ℝ) = (2:ℝ)^(-(3:ℝ)) by
        rw [Real.rpow_neg (by norm_num)]
        norm_num [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]]
      rw [← Real.rpow_mul (by norm_num)]
      simpa only [Real.rpow_one] using
        (Real.rpow_lt_rpow_of_exponent_lt (x := 2) (z := 1) (by norm_num) (by norm_num [c]))
    dsimp [R]
    linarith
  have hsum : (∑ j : Fin J, R^j.val) ≤ 1/(1-R) := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => R^j)]
    apply (le_div_iff₀ (sub_pos.mpr hRlt)).mpr
    rw [geom_sum_mul_neg R J]
    exact sub_le_self _ (pow_nonneg hR _)
  change (∑ j : Fin J, (D*(1/8:ℝ)^j.val)^c*(A*(1/2:ℝ)^j.val)) ≤ A*D^c/(1-R)
  calc
    _ = (A*D^c)*∑ j : Fin J, R^j.val := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hp : ((1/8:ℝ)^j.val)^c = ((1/8:ℝ)^c)^j.val := by
        rw [← Real.rpow_natCast_mul (by norm_num) j.val c,mul_comm (j.val:ℝ) c,
          Real.rpow_mul (by norm_num),Real.rpow_natCast]
      unfold R
      rw [Real.mul_rpow hD.le (by positivity),hp,mul_pow]
      ring
    _ ≤ _ := by
      rw [← mul_one_div]
      exact mul_le_mul_of_nonneg_left hsum (mul_nonneg hA (Real.rpow_nonneg hD.le _))

/-- The actual finite-slot menu's label mass before finite-grid rounding. -/
def dyadicMenuLabelMass {J : ℕ} {Experts : Fin J → Type*} [∀ j, Fintype (Experts j)]
    (default : Y) (labels : (j : Fin J) → (Q × X) → Experts j → Y)
    (L : Q → Fin J → X → Finset Y) (p : Q × (X × Y)) : ℝ :=
  menuLabelMass (weightedMenuSlotLabels default labels (p.1,p.2.1))
    (weightedMenuSlotLaw measurableStageShare (fun j => (measurableStageShare_pos j).le)
      (measurableStageShare_sum_le J) labels (fun j qx => L qx.1 j qx.2) (p.1,p.2.1)) p.2.2

set_option maxHeartbeats 600000 in
/-- Both Step 1 moment bounds for the actual measurable finite-slot label law, given a
dyadic prefix-decay bound and the corresponding stage width bound. -/
theorem dyadicWeightedMenu_bounds_of_prefix_decay {J : ℕ} {Experts : Fin J → Type*} [∀ j, Fintype (Experts j)]
    (ν : Measure (Q × (X × Y))) [IsProbabilityMeasure ν] (default : Y)
    (labels : (j : Fin J) → (Q × X) → Experts j → Y)
    (hLabels : ∀ j i, Measurable (fun qx => labels j qx i))
    (L : Q → Fin J → X → Finset Y) (hL : ∀ j, MeasurableMenuGraph (fun q => L q j))
    (hCover : ∀ j (qx : Q × X), L qx.1 j qx.2 ⊆ Finset.univ.image (labels j qx))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    (hWidth : ∀ q j x, ((L q j x).card : ℝ) ≤ B*(4:ℝ)^j.val)
    (h : X → Y) (hh : Measurable h)
    (hres : ∀ k ≤ J, (∫ p, residualHit h (stagePrefix (L p.1) k) p.2 ∂ν) ≤ A*(1/2:ℝ)^k) :
    Integrable (menuInverseHit (dyadicMenuLabelMass default labels L) h) ν ∧
    (∫ p, menuOmittedHit (dyadicMenuLabelMass default labels L) h p ∂ν) ≤ A*(1/2:ℝ)^J ∧
    (∫ p, menuInverseHit (dyadicMenuLabelMass default labels L) h p ∂ν) ≤
      (1/2:ℝ)^(-(1/8:ℝ)) +
      A*(1/4/B:ℝ)^(-(1/8:ℝ))/(1-(1/8:ℝ)^(-(1/8:ℝ))*(1/2)) := by
  let LM (j : Fin J) (qx : Q × X) := L qx.1 j qx.2
  let hs (j : Fin J) := (measurableStageShare_pos j).le
  let ht := measurableStageShare_sum_le J
  let D : ℝ := 1/4/B
  have hD : 0 < D := by dsimp [D]; positivity
  let lower (j : Fin J) := D*(1/8:ℝ)^j.val
  have hLow (j : Fin J) : 0 < lower j := by dsimp [lower]; positivity
  have hLm (j : Fin J) : MeasurableSet {p : (Q × X) × Y | p.2 ∈ LM j p.1} :=
    (hL j).preimage ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hmass : Measurable (dyadicMenuLabelMass default labels L) :=
    (measurable_menuLabelMass_joint (weightedMenuSlotLabels default labels)
      (weightedMenuSlotLaw measurableStageShare hs ht labels LM)
      (measurable_weightedMenuSlotLabels default labels hLabels)
      (measurable_weightedMenuSlotLaw_mass measurableStageShare hs ht labels LM hLabels hLm)).comp
      (((measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))
  have hDef (p : Q × (X × Y)) (hd : p.2.2 = default) :
      1/2 ≤ dyadicMenuLabelMass default labels L p := by
    unfold dyadicMenuLabelMass
    rw [hd]
    exact weightedMenuSlotLaw_default_label_lower measurableStageShare hs ht default labels LM (p.1,p.2.1)
  have hStage (p : Q × (X × Y)) (j : Fin J) (hj : p.2.2 ∈ L p.1 j p.2.1) :
      lower j ≤ dyadicMenuLabelMass default labels L p := by
    have hc : 0 < ((L p.1 j p.2.1).card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨p.2.2,hj⟩
    refine le_trans ((le_div_iff₀ hc).mpr ?_)
      (weightedMenuSlotLaw_label_ge_share measurableStageShare hs ht default labels LM (p.1,p.2.1) j
        (hCover j (p.1,p.2.1)) hj)
    apply (mul_le_mul_of_nonneg_left (hWidth p.1 j p.2.1) (hLow j).le).trans_eq
    calc
      _ = (D*B)*((1/8:ℝ)*4)^j.val := by rw [mul_pow]; unfold lower; ring
      _ = _ := by
        unfold D measurableStageShare
        rw [div_mul_cancel₀ _ hB.ne', pow_add]
        norm_num [mul_comm]
  have hPos (p : Q × (X × Y)) (hp : 0 < dyadicMenuLabelMass default labels L p) :
      p.2.2 = default ∨ ∃ j : Fin J, p.2.2 ∈ L p.1 j p.2.1 :=
    (weightedMenuSlotLaw_label_pos_iff measurableStageShare measurableStageShare_pos ht default labels LM
      (p.1,p.2.1) (fun j => hCover j _) p.2.2).mp hp
  obtain ⟨hin,hn,hi⟩ := measurableMenu_bounds_of_prefix ν L hL default (dyadicMenuLabelMass default labels L) hmass
    lower hLow hDef hStage hPos h hh (fun k => A*(1/2:ℝ)^k) hres
  exact ⟨hin,hn,hi.trans (add_le_add le_rfl (menuGeometricMoment hA hD))⟩

end
end LeanPapers.DirectSums.Risk
