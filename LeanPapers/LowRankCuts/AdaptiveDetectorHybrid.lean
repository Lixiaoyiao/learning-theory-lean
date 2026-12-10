import LeanPapers.LowRankCuts.Detection
import LeanPapers.LowRankCuts.WeakPrediction
import LeanPapers.DirectSums.Risk.Insertion

/-! The adaptive finite-transcript hybrid in Appendix G. -/

namespace LeanPapers.LowRankCuts

open LeanPapers.DirectSums.Risk (Law)
open scoped BigOperators Classical

noncomputable section

/-- A finite-state adaptive test. The state contains the information needed
to resume the test. A fresh seed is drawn for the query and another one
for the update. The update can be replayed after forcing a point and label. -/
structure AdaptiveDetector (Ω H Seed : Type*) [Fintype H] [Fintype Seed] where
  initial : Law H
  coins : Law Seed
  query : ℕ → H → Seed → Ω
  advance : ℕ → H → Ω → Bool → Seed → H
  accept : H → Bool

/-- Histories consisting of an auxiliary state and a finite labeled
transcript. Unused query slots contain `none`. -/
abbrev DetectorTranscript (Ω H : Type*) (q : ℕ) := H × (Fin q → Option (Ω × Bool))

/-- A label oracle with independent fresh signed labels of the given mean. -/
structure SignedMeanOracle (Ω : Type*) where
  mean : Ω → ℝ
  bounded : IsBounded mean

namespace SignedMeanOracle

def fair (Ω : Type*) : SignedMeanOracle Ω where
  mean := fun _ => 0
  bounded _ := by simp

end SignedMeanOracle

/-- The law assigning probability `(1+μ)/2` to the positive sign. -/
def signedLabelLaw (μ : ℝ) (hμ : |μ| ≤ 1) : Law Bool where
  mass b := if b then (1+μ)/2 else (1-μ)/2
  mass_nonneg b := by cases b <;> simp <;> linarith [(abs_le.mp hμ).1,(abs_le.mp hμ).2]
  sum_mass := by simp only [Fintype.sum_bool, Bool.false_eq_true, if_false, if_true]; ring

theorem signedLabelLaw_expect (μ : ℝ) (hμ : |μ| ≤ 1) (f : Bool → ℝ) :
    (signedLabelLaw μ hμ).expect f = forcedAcceptance μ (f true) (f false) := by
  simp only [Law.expect, signedLabelLaw, Fintype.sum_bool, Bool.false_eq_true, if_false, if_true,
    forcedAcceptance]
  ring

namespace AdaptiveDetector

variable {Ω H Seed : Type*} [Fintype Ω] [Fintype H] [Fintype Seed]

/-- Record every actual query/label pair, leaving the original state available. -/
def recordTranscript (D : AdaptiveDetector Ω H Seed) (q : ℕ) :
    AdaptiveDetector Ω (DetectorTranscript Ω H q) Seed where
  initial := D.initial.map (fun h => (h,fun _ => none))
  coins := D.coins
  query i h := D.query i h.1
  advance i h x b seed :=
    (D.advance i h.1 x b seed, fun j => if j.val = i then some (x,b) else h.2 j)
  accept h := D.accept h.1

def acceptScore (D : AdaptiveDetector Ω H Seed) (h : H) : ℝ :=
  if D.accept h then 1 else 0

def queryLaw (D : AdaptiveDetector Ω H Seed) (i : ℕ) (h : H) : Law Ω :=
  D.coins.map (D.query i h)

def roundLaw (D : AdaptiveDetector Ω H Seed) (g : SignedMeanOracle Ω)
    (i : ℕ) (h : H) : Law H :=
  (D.queryLaw i h).mix (fun x =>
    (signedLabelLaw (g.mean x) (g.bounded x)).mix (fun b => D.coins.map (D.advance i h x b)))

theorem roundLaw_expect (D : AdaptiveDetector Ω H Seed) (g : SignedMeanOracle Ω)
    (i : ℕ) (h : H) (f : H → ℝ) :
    (D.roundLaw g i h).expect f = (D.queryLaw i h).expect (fun x =>
      forcedAcceptance (g.mean x)
        (D.coins.expect (fun a => f (D.advance i h x true a)))
        (D.coins.expect (fun a => f (D.advance i h x false a)))) := by
  unfold roundLaw
  simp only [Law.expect_mix,Law.expect_map,Function.comp_def,signedLabelLaw_expect]

/-- Forward state distribution after the first `i` true-mean rounds. -/
def prefixLaw (D : AdaptiveDetector Ω H Seed) (g : SignedMeanOracle Ω) : ℕ → Law H
  | 0 => D.initial
  | i+1 => (D.prefixLaw g i).mix (D.roundLaw g i)

/-- Expected acceptance after the remaining rounds, all using fresh fair signs. -/
def fairSuffix (D : AdaptiveDetector Ω H Seed) : ℕ → ℕ → H → ℝ
  | 0, _, h => D.acceptScore h
  | n+1, i, h =>
    (D.roundLaw (SignedMeanOracle.fair Ω) i h).expect (D.fairSuffix n (i+1))

/-- The test uses true-mean labels at its first `i` queries and fair labels
afterward. At `i=q` this is the true-mean run, and at `i=0` the fair run. -/
def hybridAcceptance (D : AdaptiveDetector Ω H Seed) (g : SignedMeanOracle Ω)
    (q i : ℕ) : ℝ :=
  (D.prefixLaw g i).expect (D.fairSuffix (q-i) i)

def forcedTail (D : AdaptiveDetector Ω H Seed) (q i : ℕ)
    (h : H) (x : Ω) (b : Bool) : ℝ :=
  D.coins.expect (fun a => D.fairSuffix (q-(i+1)) (i+1) (D.advance i h x b a))

/-- The half difference of the two forced-label acceptance probabilities. -/
def forcedTailDifference (D : AdaptiveDetector Ω H Seed) (q i : ℕ)
    (h : H) (x : Ω) : ℝ :=
  (D.forcedTail q i h x true-D.forcedTail q i h x false)/2

/-- Query-law density relative to a uniform input. -/
def queryLikelihood (D : AdaptiveDetector Ω H Seed) (i : ℕ) (h : H) (x : Ω) : ℝ :=
  (Fintype.card Ω:ℝ)*(D.queryLaw i h).mass x

theorem queryLikelihood_nonneg (D : AdaptiveDetector Ω H Seed) (i : ℕ) (h : H) (x : Ω) :
    0 ≤ D.queryLikelihood i h x :=
  mul_nonneg (Nat.cast_nonneg _) ((D.queryLaw i h).mass_nonneg x)

def roundSignal (D : AdaptiveDetector Ω H Seed) (g : SignedMeanOracle Ω)
    (q i : ℕ) (x : Ω) : ℝ :=
  (D.prefixLaw g i).expect (fun h => D.queryLikelihood i h x * D.forcedTailDifference q i h x)

theorem hybrid_step [Nonempty Ω] (D : AdaptiveDetector Ω H Seed) (g : SignedMeanOracle Ω)
    (q i : ℕ) (hi : i < q) :
    D.hybridAcceptance g q (i+1)-D.hybridAcceptance g q i = correlation g.mean (D.roundSignal g q i) := by
  have hq : q-i = (q-(i+1))+1 := by omega
  have h₁ : D.hybridAcceptance g q (i+1) =
      (D.prefixLaw g i).expect (fun h => (D.roundLaw g i h).expect (D.fairSuffix (q-(i+1)) (i+1))) := by
    unfold hybridAcceptance
    rw [prefixLaw, Law.expect_mix]
  have h₂ : D.hybridAcceptance g q i =
      (D.prefixLaw g i).expect (fun h => (D.roundLaw (SignedMeanOracle.fair Ω) i h).expect
        (D.fairSuffix (q-(i+1)) (i+1))) := by
    unfold hybridAcceptance
    rw [hq]
    rfl
  rw [h₁,h₂,← Law.expect_sub]
  simp_rw [roundLaw_expect,← Law.expect_sub]
  change
    (D.prefixLaw g i).expect (fun h => (D.queryLaw i h).expect (fun x =>
      forcedAcceptance (g.mean x) (D.forcedTail q i h x true) (D.forcedTail q i h x false) -
        forcedAcceptance 0 (D.forcedTail q i h x true) (D.forcedTail q i h x false))) = _
  unfold Law.expect
  rw [one_round_signal g.mean (D.prefixLaw g i).mass (fun h => (D.queryLaw i h).mass)
    (fun h x => D.forcedTail q i h x true) (fun h x => D.forcedTail q i h x false)]
  unfold roundSignal queryLikelihood forcedTailDifference Law.expect
  congr 1
  funext x
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun h _ => by ring)

/-- An independent uniform choice of query index followed by the true
distribution of the state just before that query. -/
def roundHistoryLaw (D : AdaptiveDetector Ω H Seed) (g : SignedMeanOracle Ω)
    {q : ℕ} (hq : 0 < q) : Law (Fin q × H) where
  mass z := (q:ℝ)⁻¹*(D.prefixLaw g z.1.val).mass z.2
  mass_nonneg z := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ((D.prefixLaw g z.1.val).mass_nonneg _)
  sum_mass := by
    have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ i : Fin q, (q:ℝ)⁻¹*(∑ h, (D.prefixLaw g i.val).mass h) := by
        simp only [Finset.mul_sum]
      _ = 1 := by
        simp only [Law.sum_mass,mul_one,Finset.sum_const,Finset.card_univ,
          Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ hq']

theorem roundHistoryLaw_expect (D : AdaptiveDetector Ω H Seed) (g : SignedMeanOracle Ω)
    {q : ℕ} (hq : 0 < q) (f : Fin q × H → ℝ) :
    (D.roundHistoryLaw g hq).expect f =
      (q:ℝ)⁻¹*∑ i : Fin q, (D.prefixLaw g i.val).expect (fun h => f (i,h)) := by
  simp only [roundHistoryLaw,Law.expect,Fintype.sum_prod_type,mul_assoc,←Finset.mul_sum]

def meanSignal (D : AdaptiveDetector Ω H Seed) (g : SignedMeanOracle Ω)
    {q : ℕ} (hq : 0 < q) (x : Ω) : ℝ :=
  (D.roundHistoryLaw g hq).expect (fun z =>
    D.queryLikelihood z.1.val z.2 x*D.forcedTailDifference q z.1.val z.2 x)

/-- Acceptance increase divided by the number of queries is exactly the
correlation of the target mean with the likelihood-weighted paired signal. -/
theorem hybrid_signal_identity [Nonempty Ω] (D : AdaptiveDetector Ω H Seed) (g : SignedMeanOracle Ω)
    {q : ℕ} (hq : 0 < q) :
    D.hybridAcceptance g q q-D.hybridAcceptance g q 0 =
      (q:ℝ)*correlation g.mean (D.meanSignal g hq) := by
  have he (x : Ω) : D.meanSignal g hq x = (q:ℝ)⁻¹*∑ i ∈ Finset.range q, D.roundSignal g q i x := by
    unfold meanSignal
    rw [roundHistoryLaw_expect]
    change (q:ℝ)⁻¹*(∑ i : Fin q, D.roundSignal g q i.val x) = _
    exact congrArg (fun t : ℝ => (q:ℝ)⁻¹*t) (Fin.sum_univ_eq_sum_range (fun i => D.roundSignal g q i x) q)
  rw [funext he]
  exact detector_hybrid_identity g.mean (D.hybridAcceptance g q) (D.roundSignal g q) hq (D.hybrid_step g q)

end AdaptiveDetector
end
end LeanPapers.LowRankCuts
