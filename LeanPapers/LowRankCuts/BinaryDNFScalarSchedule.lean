import LeanPapers.LowRankCuts.BinaryScalarFormula
import LeanPapers.LowRankCuts.BinaryPreparedDNFFairDraws

/-! The graph precision and hit-to-norm ratio are compiled from calibrated degrees,
the mark radius, and the original accuracy register. -/

namespace LeanPapers.LowRankCuts

structure BinaryDNFScalarInputs (b : ℕ) where
  dimension : BinaryWord b
  accuracy : BinaryFraction b
  markRadius : BinaryFraction b
  graphDegree : ℕ
  longDegree : ℕ

structure BinaryDNFScalarInputs.Represents {b : ℕ} (p : BinaryDNFScalarInputs b)
    (n s r k : ℕ) (ε : ℚ) : Prop where
  dimension : binaryValue b p.dimension = n+1
  accuracy : p.accuracy.interpret = ε
  accuracyValid : p.accuracy.Valid
  markRadius : p.markRadius.interpret = rationalDNFMarkRadius s r k (ε/8)
  markRadiusValid : p.markRadius.Valid
  graphDegree : p.graphDegree = rationalDNFDegree s r k (ε/8)
  longDegree : p.longDegree = rationalDNFLongDegree r (ε/8)

private def accuracyFormula {b : ℕ} (p : BinaryDNFScalarInputs b) : BinaryScalarFormula :=
  .apply .div (.wire b p.accuracy) (.constant 8)

private def momentFormula {b : ℕ} (p : BinaryDNFScalarInputs b) (r : ℕ) : BinaryScalarFormula :=
  .power (.apply .div (.constant 2) (.power (accuracyFormula p) 5)) (dnfGraphMomentExponent r)

/-- The rational precision used by the graph energy estimators. -/
def binaryDNFGraphPrecisionFormula {b : ℕ} (p : BinaryDNFScalarInputs b) (r : ℕ) :
    BinaryScalarFormula :=
  let γ := accuracyFormula p
  let α := BinaryScalarFormula.apply .sub (.constant 1) (.apply .div (.constant 1)
    (.apply .mul (.constant 8) (.apply .add (.constant p.graphDegree) (.constant 1))))
  let signal := BinaryScalarFormula.power (.apply .div γ
    (.apply .mul (.constant 64) (momentFormula p r))) 2
  let attenuation := BinaryScalarFormula.power (.power α 2) p.graphDegree
  let n := BinaryScalarFormula.naturalWire b p.dimension
  .apply .div (.apply .mul signal attenuation)
    (.apply .mul (.constant 8) (.apply .add (.power n 2) (.constant 1)))

/-- The hit budget divided by the witness norm used by the weak stage. -/
def binaryDNFHitRatioFormula {b : ℕ} (p : BinaryDNFScalarInputs b) (r k : ℕ) : BinaryScalarFormula :=
  let γ := accuracyFormula p
  let hit := BinaryScalarFormula.apply .div γ (.apply .mul (.constant 8) (.power (.constant 2) k))
  let size := BinaryScalarFormula.power (.apply .add (.constant p.longDegree) (.constant 1)) 2
  let radius := BinaryScalarFormula.power (.wire b p.markRadius) p.longDegree
  let norm := BinaryScalarFormula.apply .add (.constant 1) (.apply .mul
    (.apply .mul (.constant 4) (.apply .mul size radius)) (momentFormula p r))
  .apply .div hit norm

attribute [local irreducible] BinaryScalarFormula.execute

theorem binaryDNFGraphPrecisionFormula_spec {b n s r k : ℕ} {ε : ℚ} (p : BinaryDNFScalarInputs b)
    (h : p.Represents n s r k ε) :
    let f := binaryDNFGraphPrecisionFormula p r
    f.execute.value.interpret = rationalCommonDNFPrecision (n+1) s r k (ε/8) ∧
      f.execute.value.Valid ∧ f.execute.gates ≤ f.gateBound := by
  let f := binaryDNFGraphPrecisionFormula p r
  have hf : f.Valid := by
    simp [f,binaryDNFGraphPrecisionFormula,accuracyFormula,momentFormula,BinaryScalarFormula.Valid,
      h.accuracyValid]
  obtain ⟨hv,hd,hg⟩ := f.execute_spec hf
  refine ⟨hv.trans ?_,hd,hg⟩
  simp [f,binaryDNFGraphPrecisionFormula,accuracyFormula,momentFormula,BinaryScalarFormula.rationalValue,
    RationalOp.eval,h.dimension,h.accuracy,h.graphDegree,rationalCommonDNFPrecision,
    rationalDNFGraphPrecision,rationalDNFGraphTarget,rationalCommonDNFNoise,rationalDNFGraphNoise,
    rationalDNFGraphMomentBound]

theorem binaryDNFHitRatioFormula_spec {b n s r k : ℕ} {ε : ℚ} (p : BinaryDNFScalarInputs b)
    (h : p.Represents n s r k ε) :
    let f := binaryDNFHitRatioFormula p r k
    f.execute.value.interpret = commonDNFHit k (ε/8)/rationalCommonDNFNorm s r k (ε/8) ∧
      f.execute.value.Valid ∧ f.execute.gates ≤ f.gateBound := by
  let f := binaryDNFHitRatioFormula p r k
  have hf : f.Valid := by
    simp [f,binaryDNFHitRatioFormula,accuracyFormula,momentFormula,BinaryScalarFormula.Valid,
      h.accuracyValid,h.markRadiusValid]
  obtain ⟨hv,hd,hg⟩ := f.execute_spec hf
  refine ⟨hv.trans ?_,hd,hg⟩
  simp [f,binaryDNFHitRatioFormula,accuracyFormula,momentFormula,BinaryScalarFormula.rationalValue,
    RationalOp.eval,h.accuracy,h.markRadius,h.longDegree,commonDNFHit,rationalCommonDNFNorm,
    rationalDNFWitnessNorm,rationalDNFGraphMomentBound]

private def paddedWord {b w : ℕ} (h : b ≤ w) (x : BinaryWord b) : BinaryWord w :=
  cast (congrArg BinaryWord (Nat.add_sub_of_le h)) (binaryWiden b x (w-b))

private theorem paddedWord_value {b w : ℕ} (h : b ≤ w) (x : BinaryWord b) :
    binaryValue w (paddedWord h x) = binaryValue b x := by
  have hcast {u v : ℕ} (e : u = v) (a : BinaryWord u) :
      binaryValue v (cast (congrArg BinaryWord e) a) = binaryValue u a := by subst v; rfl
  unfold paddedWord
  rw [hcast (Nat.add_sub_of_le h),binaryWiden_value]

private theorem positive_fraction_registers {b : ℕ} (f : BinaryFraction b) (hp : 0 < f.interpret) :
    (binaryValue b f.numerator : ℚ)/(binaryValue b f.denominator : ℚ) = f.interpret ∧
      0 < binaryValue b f.numerator := by
  have hs : f.negative = false := by
    cases he : f.negative
    · rfl
    · have hn : (0:ℚ) ≤ (binaryValue b f.numerator : ℚ)/(binaryValue b f.denominator : ℚ) := by
        positivity
      simp [BinaryFraction.interpret,he,neg_div] at hp
      linarith
  have hv : (binaryValue b f.numerator : ℚ)/(binaryValue b f.denominator : ℚ) = f.interpret := by
    simp [BinaryFraction.interpret,hs]
  refine ⟨hv, Nat.pos_of_ne_zero (fun hz => ?_)⟩
  rw [← hv,hz] at hp
  simp at hp

private theorem actualPrecision_pos {n s r k : ℕ} {γ : ℚ} (hγ : 0 < γ) :
    0 < rationalCommonDNFPrecision n s r k γ := by
  let d := rationalDNFDegree s r k γ
  have hα : 0 < rationalDNFGraphNoise d := by
    unfold rationalDNFGraphNoise
    apply sub_pos.mpr
    apply (div_lt_one₀ (by positivity : 0 < (8:ℚ)*((d:ℚ)+1))).mpr
    linarith [Nat.cast_nonneg (α := ℚ) d]
  have hM : 0 < rationalDNFGraphMomentBound r γ := by unfold rationalDNFGraphMomentBound; positivity
  unfold rationalCommonDNFPrecision rationalDNFGraphPrecision rationalDNFGraphTarget rationalCommonDNFNoise
  change 0 < (γ/(64*rationalDNFGraphMomentBound r γ))^2 * ((rationalDNFGraphNoise d)^2)^d /
    (8*((n:ℚ)^2+1))
  positivity

private theorem actualHitRatio_pos {s r k : ℕ} {γ : ℚ} (hγ : 0 < γ) :
    0 < commonDNFHit k γ/rationalCommonDNFNorm s r k γ := by
  have hR : 0 < rationalDNFMarkRadius s r k γ := by
    unfold rationalDNFMarkRadius rationalDNFCenterRate
    positivity
  unfold commonDNFHit rationalCommonDNFNorm rationalDNFWitnessNorm rationalDNFGraphMomentBound
  positivity

def binaryDNFScalarScheduleWidth {b : ℕ} (p : BinaryDNFScalarInputs b) (r k : ℕ) : ℕ :=
  max b (max (binaryDNFGraphPrecisionFormula p r).width (binaryDNFHitRatioFormula p r k).width)

/-- Compute the two ratios and zero-pad the dimension into the shared schedule width. -/
def binaryDNFScalarSchedule {b : ℕ} (p : BinaryDNFScalarInputs b) (r k : ℕ) :
    BinaryWork (BinaryDNFDrawRatios (binaryDNFScalarScheduleWidth p r k)) :=
  let f := (binaryDNFGraphPrecisionFormula p r).execute
  let g := (binaryDNFHitRatioFormula p r k).execute
  let F := binaryPadFraction ((le_max_left _ _).trans (le_max_right _ _)) f.value
  let G := binaryPadFraction ((le_max_right _ _).trans (le_max_right _ _)) g.value
  ⟨⟨paddedWord (le_max_left _ _) p.dimension,F.numerator,F.denominator,G.numerator,G.denominator⟩,
    f.gates+g.gates⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
theorem binaryDNFScalarSchedule_spec {b n s r k : ℕ} {ε : ℚ} (p : BinaryDNFScalarInputs b)
    (h : p.Represents n s r k ε) (hε : 0 < ε) :
    let out := binaryDNFScalarSchedule p r k
    out.value.Represents n s r k ε ∧
      out.gates ≤ (binaryDNFGraphPrecisionFormula p r).gateBound+(binaryDNFHitRatioFormula p r k).gateBound := by
  let W := binaryDNFScalarScheduleWidth p r k
  let f := (binaryDNFGraphPrecisionFormula p r).execute
  let g := (binaryDNFHitRatioFormula p r k).execute
  have hW : b ≤ W := le_max_left _ _
  have hF : (binaryDNFGraphPrecisionFormula p r).width ≤ W := (le_max_left _ _).trans (le_max_right _ _)
  have hG : (binaryDNFHitRatioFormula p r k).width ≤ W := (le_max_right _ _).trans (le_max_right _ _)
  let F := binaryPadFraction hF f.value
  let G := binaryPadFraction hG g.value
  obtain ⟨hf,hfd,hfg⟩ := binaryDNFGraphPrecisionFormula_spec p h
  obtain ⟨hg,hgd,hgg⟩ := binaryDNFHitRatioFormula_spec p h
  obtain ⟨hfv,hfp⟩ := binaryPadFraction_spec hF f.value
  obtain ⟨hgv,hgp⟩ := binaryPadFraction_spec hG g.value
  have hFV : F.interpret = rationalCommonDNFPrecision (n+1) s r k (ε/8) := hfv.trans hf
  have hGV : G.interpret = commonDNFHit k (ε/8)/rationalCommonDNFNorm s r k (ε/8) := hgv.trans hg
  have hFD : F.Valid := hfp.mpr hfd
  have hGD : G.Valid := hgp.mpr hgd
  obtain ⟨hFr,hFn⟩ := positive_fraction_registers F (hFV ▸ actualPrecision_pos (by positivity))
  obtain ⟨hGr,hGn⟩ := positive_fraction_registers G (hGV ▸ actualHitRatio_pos (by positivity))
  exact ⟨⟨(paddedWord_value hW p.dimension).trans h.dimension,hFr.trans hFV,hGr.trans hGV,hFn,hFD,hGn,hGD⟩,
    Nat.add_le_add hfg hgg⟩

/-- Prepare the fair-DNF sampling parameters from graph and long-term degrees,
the mark radius and the accuracy, using only the binary scalar and integer circuits. -/
def binaryPrepareDNFFairDrawsFromScalars {b : ℕ} (p : BinaryDNFScalarInputs b) (r k : ℕ)
    (slack : BinaryWord b) : BinaryWork (BinaryPreparedDNFFairDraws (binaryDNFScalarScheduleWidth p r k)) :=
  let src := binaryDNFScalarSchedule p r k
  let out := binaryPrepareDNFFairDraws src.value (paddedWord (le_max_left _ _) slack)
  ⟨out.value,src.gates+out.gates⟩

attribute [local irreducible] binaryDNFScalarSchedule binaryPrepareDNFFairDraws

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
theorem binaryPrepareDNFFairDrawsFromScalars_spec {b n s r k : ℕ} {ε : ℚ} (p : BinaryDNFScalarInputs b)
    (h : p.Represents n s r k ε) (hε : 0 < ε) (slack : BinaryWord b) :
    let U := binaryDNFScalarScheduleWidth p r k
    let W := binaryDNFDrawScheduleWidth U
    let V := binaryDNFDrawWidth W
    let out := binaryPrepareDNFFairDrawsFromScalars p r k slack
    out.value.schedule.Represents n s r k ε ∧
      binaryValue V out.value.draws = dnfFairTrainingBiasedDraws n s r k ε ∧
      binaryValue (V+1) out.value.cap = dnfFairTrainingCap n s r k ε (binaryValue b slack) ∧
      out.gates ≤ (binaryDNFGraphPrecisionFormula p r).gateBound+(binaryDNFHitRatioFormula p r k).gateBound+
        (binaryDNFDrawScheduleGateCount W+V*(10+18*W)+(V+1)*(5*(V+1)+1)) ∧
      (dnfFairTrainingBiasedDraws n s r k ε : ℝ)*(1/2:ℝ)^(binaryValue (V+1) out.value.cap) ≤
        (1/2:ℝ)^(binaryValue b slack) := by
  let U := binaryDNFScalarScheduleWidth p r k
  let src := binaryDNFScalarSchedule p r k
  have hU : b ≤ U := le_max_left _ _
  let S := paddedWord hU slack
  obtain ⟨hSrc,hSrcG⟩ := binaryDNFScalarSchedule_spec p h hε
  obtain ⟨hp,hd,hc,hg,hr⟩ := binaryPrepareDNFFairDraws_spec (b := U) src.value hSrc S
  have hS : binaryValue U S = binaryValue b slack := paddedWord_value hU slack
  rw [hS] at hc hr
  exact ⟨hp,hd,hc,Nat.add_le_add hSrcG hg.le,hr⟩

end LeanPapers.LowRankCuts
