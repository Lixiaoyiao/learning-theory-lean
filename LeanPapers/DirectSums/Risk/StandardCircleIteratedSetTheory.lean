import LeanPapers.DirectSums.Risk.StandardCircleIteratedSeparation
import LeanPapers.DirectSums.Risk.StandardBorelIteratedDirectSum

/-! Opposite implications about the same deterministic separation proposition.
The set-theoretic hypotheses here concern the ambient continuum and Haar null ideal. -/

open Filter MeasureTheory Set
open scoped Cardinal ENNReal Classical
noncomputable section

namespace LeanPapers.DirectSums.Risk.FinitePrior

open CountablySupported

/-- Relabeling a target family by a surjective map preserves both admissibility
and the worst-target guarantee in the deterministic iterated model. -/
theorem deterministicIteratedRisk_target_surj {I J S X A Y : Type*}
    [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : Measure S) (D : Measure X) (obs : S × X → I → A) (label : S × X → I → Y)
    (f : J → I) (hf : Function.Surjective f) :
    deterministicIteratedRisk μ D (fun z j => obs z (f j)) (fun z j => label z (f j)) =
      deterministicIteratedRisk μ D obs label := by
  unfold deterministicIteratedRisk
  congr 2
  ext a
  constructor
  · rintro ⟨d, hD, hAcc⟩
    refine ⟨d, ⟨hD.1, ?_⟩, ?_⟩
    · intro i
      obtain ⟨j,rfl⟩ := hf i
      exact hD.2 j
    · intro i
      obtain ⟨j,rfl⟩ := hf i
      exact hAcc j
  · rintro ⟨d, hD, hAcc⟩
    exact ⟨d,⟨hD.1,fun j => hD.2 (f j)⟩,fun j => hAcc (f j)⟩

end LeanPapers.DirectSums.Risk.FinitePrior

namespace LeanPapers.DirectSums.Risk.StandardCircle

open FinitePrior CountablySupported

/-- The circle target family as a set of individually Borel functions. -/
def circleBorelClass (T : Set G) : Set {f : Input → Label // Measurable f} :=
  Set.range (fun t : Target T => ⟨targetLabel t, targetLabel_measurable t⟩)

/-- The marker observation distinguishes the Borel functions of distinct targets. -/
def circleBorelClassEquiv (T : Set G) : Target T ≃ BorelConcept (circleBorelClass T) :=
  Equiv.ofInjective (fun t : Target T =>
    (⟨targetLabel t, targetLabel_measurable t⟩ : {f : Input → Label // Measurable f})) (by
    intro u v huv
    apply markerLabel_injective
    have he : targetLabel u = targetLabel v := congrArg Subtype.val huv
    have h := congrFun he marker
    simpa [targetLabel, marker] using h)

theorem circleIteratedComparison_of_CH (hCH : (𝔠 : Cardinal.{0}) = ℵ₁)
    (a : Weights) (T : Set G) (r n : ℕ) :
    (1/4:ℝ)*min 1 ((r:ℝ)*circleSingleIteratedRisk a T n) ≤ circleProductIteratedRisk a T r n ∧
      circleProductIteratedRisk a T r n ≤ min 1 ((r:ℝ)*circleSingleIteratedRisk a T n) := by
  letI : Nonempty (BorelConcept (circleBorelClass T)) := ⟨circleBorelClassEquiv T (.inr 0)⟩
  let h (t : BorelConcept (circleBorelClass T)) := t.val.val
  let μ := Measure.pi (fun _ : Fin (n+1) => inputLaw a)
  let D := inputLaw a
  let P := productTestLaw a r
  let μr := Measure.pi (fun _ : Fin (n+1) => P)
  let e := circleBorelClassEquiv T
  let er : (Fin r → Target T) ≃ (Fin r → BorelConcept (circleBorelClass T)) :=
    Equiv.piCongrRight (fun _ => e)
  have hs : circleSingleIteratedRisk a T n =
      deterministicIteratedRisk μ D (splitTraining h) (splitTest h) := by
    exact deterministicIteratedRisk_target_surj μ D (splitTraining h) (splitTest h) e e.surjective
  have hp : circleProductIteratedRisk a T r n =
      deterministicIteratedRisk μr P (splitTraining (productConcept r h)) (splitTest (productConcept r h)) := by
    exact deterministicIteratedRisk_target_surj μr P (splitTraining (productConcept r h))
      (splitTest (productConcept r h)) er er.surjective
  rw [hs,hp]
  exact iid_iterated_deterministic_directSum_of_CH (H := circleBorelClass T) hCH (inputLaw a) (n+1) r

/-- A strict multiplicative separation in the deterministic test-first model.
The comparison is meaningful even if a minimax risk is zero. -/
def CircleAsymptoticSeparation (a : Weights) : Prop :=
  ∃ T : Set G, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
    circleProductIteratedRisk a T (n+1) n <
      ε*min 1 (((n+1 : ℕ):ℝ)*circleSingleIteratedRisk a T n)

theorem not_circleAsymptoticSeparation_of_CH (a : Weights) (hCH : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ¬ CircleAsymptoticSeparation a := by
  rintro ⟨T,h⟩
  obtain ⟨n,hn⟩ := (h (1/4) (by norm_num)).exists
  exact (not_lt_of_ge (circleIteratedComparison_of_CH hCH a T (n+1) n).1) hn

theorem circleAsymptoticSeparation_of_haarGap (a : Weights)
    (hGap : nullIdealUniformity haar < nullIdealCovering haar) : CircleAsymptoticSeparation a := by
  obtain ⟨T,e,c,_,he,hc,hc₁,hLower⟩ := circleSingleIteratedRisk_lower a hGap
  refine ⟨T,fun ε hε => ?_⟩
  have hFin : a.w ≠ ⊤ ∧ a.p ≠ ⊤ ∧ a.v ≠ ⊤ := by
    have ht : a.w+a.p+a.v ≠ ⊤ := by rw [a.total]; simp
    simpa only [ENNReal.add_ne_top,and_assoc] using ht
  obtain ⟨hwFin,hpFin,hvFin⟩ := hFin
  have hReal : a.w.toReal+a.p.toReal+a.v.toReal = 1 := by
    rw [← ENNReal.toReal_add hwFin hpFin,← ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hwFin,hpFin⟩)
      hvFin,a.total,ENNReal.toReal_one]
  have hw := ENNReal.toReal_pos a.w_pos.ne' hwFin
  have hv := ENNReal.toReal_pos a.v_pos.ne' hvFin
  have hp := ENNReal.toReal_pos a.p_pos.ne' hpFin
  have hcFin := ne_top_of_le_ne_top ENNReal.one_ne_top hc₁
  have hc' := ENNReal.toReal_pos hc.ne' hcFin
  have hcLe : c.toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hc₁
  let L (n : ℕ) := c.toReal*(((n+1 : ℕ):ℝ)*a.v.toReal*a.w.toReal^n)
  let P (n : ℕ) := circleProductIteratedRisk a T (n+1) n
  have hSingle (n : ℕ) : L n ≤ circleSingleIteratedRisk a T n := by
    simpa only [L,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast,mul_assoc] using hLower n
  have hProduct (n : ℕ) :
      P n ≤ ((n+1 : ℕ):ℝ)*a.v.toReal*a.w.toReal^n+((n+1 : ℕ):ℝ)*a.w.toReal^(n+1) := by
    have ha := ENNReal.toReal_add (by finiteness : ((n+1 : ℕ):ℝ≥0∞)*(a.v*a.w^n) ≠ ⊤)
      (by finiteness : ((n+1 : ℕ):ℝ≥0∞)*a.w^(n+1) ≠ ⊤)
    simpa only [P,ha,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast,mul_assoc] using
      circleProductIteratedRisk_upper (n := n) (r := n+1) a e he
  have hAux (n : ℕ) : L n ≤ ((n+1 : ℕ):ℝ)*a.v.toReal*a.w.toReal^n+a.w.toReal^(n+1) := by
    exact (mul_le_of_le_one_left (by positivity) hcLe).trans (le_add_of_nonneg_right (by positivity))
  have hLimit := circle_ratio_eventually_lt hc' hv hw (by linarith) L P
    (fun _ => le_rfl) hAux hProduct hε
  filter_upwards [hLimit] with n hn
  have hSmall : 0 < min 1 (((n+1 : ℕ):ℝ)*L n) := lt_min zero_lt_one (by
    unfold L
    positivity)
  have hDen : min 1 (((n+1 : ℕ):ℝ)*L n) ≤
      min 1 (((n+1 : ℕ):ℝ)*circleSingleIteratedRisk a T n) :=
    min_le_min_left 1 (mul_le_mul_of_nonneg_left (hSingle n) (by positivity))
  exact ((div_lt_iff₀ hSmall).mp hn).trans_le (mul_le_mul_of_nonneg_left hDen hε.le)

end LeanPapers.DirectSums.Risk.StandardCircle
