import LeanPapers.LowRankCuts.BinaryGraphEnergy
import LeanPapers.LowRankCuts.DNFGraphResource

/-! Binary comparisons and a cached construction of the DNF learner's observed graph. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators

def binaryMaxFraction {w : ℕ} (a b : BinaryFraction w) : BinaryWork (BinaryFraction w) :=
  let test := binaryFractionLt a b
  ⟨if test.value then b else a, test.gates⟩

theorem binaryMaxFraction_spec {w p : ℕ} (a b : BinaryFraction w) (ha : a.Valid) (hb : b.Valid)
    (hA : RationalWordFits p a.interpret) (hB : RationalWordFits p b.interpret) :
    (binaryMaxFraction a b).value.Valid ∧
      (binaryMaxFraction a b).value.interpret = max a.interpret b.interpret ∧
      RationalWordFits p (binaryMaxFraction a b).value.interpret ∧
      (binaryMaxFraction a b).gates ≤ binaryComparisonGateBound w := by
  have h := binaryFractionLt_spec a b ha hb
  have hc : (binaryFractionLt a b).gates ≤ binaryComparisonGateBound w := h.2.le
  by_cases hl : a.interpret < b.interpret
  · simp only [binaryMaxFraction, h.1.mpr hl, if_true, max_eq_right hl.le]
    exact ⟨hb, trivial, hB, hc⟩
  · have hf := Bool.eq_false_of_not_eq_true (fun x => hl (h.1.mp x))
    simp only [binaryMaxFraction, hf, Bool.false_eq_true, if_false, max_eq_left (le_of_not_gt hl)]
    exact ⟨ha, trivial, hA, hc⟩

def binaryObserveEdge {w : ℕ} (a b P η τ : BinaryFraction w) : BinaryWork Bool :=
  let left := binaryCheckedOperation .add a η
  let right := binaryCheckedOperation .add b η
  let lower := binaryCheckedOperation .sub P η
  let upper := binaryMaxFraction left.value right.value
  let target := binaryCheckedOperation .mul τ upper.value
  let pos := binaryFractionLt (binaryFractionZero w) lower.value
  let enough := binaryFractionLt lower.value target.value
  ⟨pos.value && !enough.value,
    left.gates + right.gates + lower.gates + upper.gates + target.gates + pos.gates + enough.gates + 2⟩

def binaryObserveEdgeGateBound (w : ℕ) : ℕ :=
  4 * registerOperationGateBound w + 3 * binaryComparisonGateBound w + 2

theorem binaryObserveEdge_spec {w p : ℕ} (a b P η τ : BinaryFraction w)
    (ha : a.Valid) (hb : b.Valid) (hP : P.Valid) (hη : η.Valid) (hτ : τ.Valid)
    (hfa : RationalWordFits p a.interpret) (hfb : RationalWordFits p b.interpret)
    (hfP : RationalWordFits p P.interpret) (hfη : RationalWordFits p η.interpret)
    (hfτ : RationalWordFits p τ.interpret) (hw : fractionWidth (fractionWidth p) ≤ w) :
    let upper := max (a.interpret + η.interpret) (b.interpret + η.interpret)
    let lower := max 0 (P.interpret - η.interpret)
    (binaryObserveEdge a b P η τ).value = decide (0 < lower ∧ τ.interpret * upper ≤ lower) ∧
      (binaryObserveEdge a b P η τ).gates ≤ binaryObserveEdgeGateBound w := by
  have hp : p ≤ fractionWidth p := by unfold fractionWidth; omega
  have hW : fractionWidth p ≤ w := by change fractionWidth p + (fractionWidth p + 1) ≤ w at hw; omega
  have hw₀ : 0 < w := by unfold fractionWidth at hw; omega
  let a' := binaryCheckedOperation .add a η
  let b' := binaryCheckedOperation .add b η
  let l := binaryCheckedOperation .sub P η
  let u := binaryMaxFraction a'.value b'.value
  let target := binaryCheckedOperation .mul τ u.value
  have hf₁ := RationalOp.add.eval_wordFits hfa hfη
  have hf₂ := RationalOp.add.eval_wordFits hfb hfη
  have hf₃ := RationalOp.sub.eval_wordFits hfP hfη
  obtain ⟨ha', hae, hga⟩ := binaryCheckedOperation_spec .add a η ha hη (hf₁.mono hW)
  obtain ⟨hb', hbe, hgb⟩ := binaryCheckedOperation_spec .add b η hb hη (hf₂.mono hW)
  obtain ⟨hl, hle, hgl⟩ := binaryCheckedOperation_spec .sub P η hP hη (hf₃.mono hW)
  obtain ⟨hu, hue, huf, hgu⟩ := binaryMaxFraction_spec a'.value b'.value ha' hb'
    (hae.symm ▸ hf₁) (hbe.symm ▸ hf₂)
  have htf := RationalOp.mul.eval_wordFits (hfτ.mono hp) huf
  obtain ⟨ht, hte, hgt⟩ := binaryCheckedOperation_spec .mul τ u.value hτ hu (htf.mono hw)
  obtain ⟨hz, hzv⟩ := binaryFractionZero_spec hw₀
  obtain ⟨hpos, hgpos⟩ := binaryFractionLt_spec (binaryFractionZero w) l.value hzv hl
  obtain ⟨hlen, hgen⟩ := binaryFractionLt_spec l.value target.value hl ht
  have hlow : l.value.interpret = P.interpret - η.interpret := hle
  have htarget : target.value.interpret = τ.interpret * max (a.interpret + η.interpret) (b.interpret + η.interpret) := by
    change (binaryCheckedOperation .mul τ u.value).value.interpret = _
    rw [hte, RationalOp.eval, show u.value.interpret = _ from hue, hae, hbe]
    rfl
  rw [hz, hlow] at hpos
  rw [hlow, htarget] at hlen
  dsimp only
  constructor
  · apply Bool.eq_iff_iff.mpr
    change ((binaryFractionLt (binaryFractionZero w) l.value).value &&
      !(binaryFractionLt l.value target.value).value) = true ↔ _
    rw [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, hpos, hlen, not_lt, decide_eq_true_iff]
    by_cases h : 0 < P.interpret - η.interpret
    · rw [max_eq_right h.le]
    · rw [max_eq_left (le_of_not_gt h)]
      simp [h]
  · change a'.gates + b'.gates + l.gates + u.gates + target.gates +
        (binaryFractionLt (binaryFractionZero w) l.value).gates +
        (binaryFractionLt l.value target.value).gates + 2 ≤ _
    have hpos' : (binaryFractionLt (binaryFractionZero w) l.value).gates = binaryComparisonGateBound w := hgpos
    have hen' : (binaryFractionLt l.value target.value).gates = binaryComparisonGateBound w := hgen
    have hga' : a'.gates ≤ registerOperationGateBound w := hga
    have hgb' : b'.gates ≤ registerOperationGateBound w := hgb
    have hgl' : l.gates ≤ registerOperationGateBound w := hgl
    have hgu' : u.gates ≤ binaryComparisonGateBound w := hgu
    have hgt' : target.gates ≤ registerOperationGateBound w := hgt
    rw [hpos', hen', binaryObserveEdgeGateBound]
    omega

section Graph

def binaryGraphEstimateBits (p m : ℕ) : ℕ := 2 * (p + 2) + unsignedBits m + 1

private theorem binaryGraphEnergyMean_wordFits {n m p : ℕ} (f : Cube (Fin n) → ℚ)
    {D : ℤ} (hD : 0 < D) (hcap : D ≤ (2 : ℤ) ^ p)
    (hc : ∀ x, ClearsDenominator D (f x)) (hm : ∀ x, |f x| ≤ 1)
    (z : EnergyTape (Fin n) m) (hpos : 0 < m) :
    RationalWordFits (2 * p + unsignedBits m + 1) (rationalSampleMean (rationalEnergyObservation f) m z) := by
  have hc' (q : Fin n → Bool × Bool) : ClearsDenominator (D * D) (rationalEnergyObservation f q) :=
    (hc _).mul (hc _)
  have hm' (q : Fin n → Bool × Bool) : |rationalEnergyObservation f q| ≤ (2 : ℚ) ^ (0 : ℕ) := by
    unfold rationalEnergyObservation
    rw [pow_zero, abs_mul, ← one_mul (1 : ℚ)]
    exact mul_le_mul (hm _) (hm _) (abs_nonneg _) (by decide)
  have hcap' : D * D ≤ (2 : ℤ) ^ (2 * p) := by
    rw [show 2 * p = p + p by omega, pow_add]
    exact mul_le_mul hcap hcap hD.le (by positivity)
  have h := rationalSampleMean_encoding _ hpos z (mul_pos hD hD) hcap' hc' hm'
  exact h.wordFits_of_le le_rfl (by simpa only [Nat.add_zero] using (le_rfl : 2 * p + unsignedBits m + 1 ≤ _))

theorem rationalGraphEstimates_wordFits {n m p : ℕ} (f : Cube (Fin n) → ℚ)
    {D : ℤ} (hD : 0 < D) (hcap : D ≤ (2 : ℤ) ^ p)
    (hc : ∀ x, ClearsDenominator D (f x)) (hmag : ∀ x, |f x| ≤ 1)
    (z z' : EnergyTape (Fin n) m) (hm : 0 < m) :
    (∀ i, RationalWordFits (binaryGraphEstimateBits p m) (rationalVertexEstimate f z i)) ∧
    (∀ i j, RationalWordFits (binaryGraphEstimateBits p m) (rationalPairEstimate f z' i j)) := by
  have hc₁ (i : Fin n) (x : Cube (Fin n)) := rationalQueryDerivative_den_abs i f hc hmag x
  have hc₂ (i j : Fin n) (x : Cube (Fin n)) := rationalQueryDerivative_den_abs i (rationalQueryDerivative j f)
    (fun y => (hc₁ j y).1) (fun y => (hc₁ j y).2) x
  have hcap₁ : D * 2 ≤ (2 : ℤ) ^ (p + 1) := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right hcap (by decide)
  have hcap₂ : D * 2 * 2 ≤ (2 : ℤ) ^ (p + 2) := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right hcap₁ (by decide)
  constructor
  · intro i
    exact (binaryGraphEnergyMean_wordFits (rationalQueryDerivative i f) (mul_pos hD (by decide))
      hcap₁ (fun x => (hc₁ i x).1) (fun x => (hc₁ i x).2) z hm).mono
      (by unfold binaryGraphEstimateBits; omega)
  · intro i j
    exact binaryGraphEnergyMean_wordFits (rationalQueryDerivative i (rationalQueryDerivative j f))
      (by positivity) hcap₂ (fun x => (hc₂ i j x).1) (fun x => (hc₂ i j x).2) z' hm

def binaryClosedBags {n w m : ℕ}
    (f : Cube (Fin n) → BinaryWork (BinaryFraction w)) (z z' : EnergyTape (Fin n) m)
    (η τ : BinaryFraction w) : BinaryWork (Fin n → Finset (Fin n)) :=
  let vertices := Vector.ofFn (binaryVertexEstimate f z)
  let pairs := Vector.ofFn fun i => Vector.ofFn (binaryPairEstimate f z' i)
  let edges := Vector.ofFn fun i => Vector.ofFn fun j =>
    binaryObserveEdge (vertices.get i).value (vertices.get j).value ((pairs.get i).get j).value η τ
  ⟨fun i => insert i <| (Finset.univ.erase i).filter (fun j => ((edges.get i).get j).value = true),
    (∑ i, (vertices.get i).gates) +
      (∑ i : Fin n, ∑ j : Fin n, (((pairs.get i).get j).gates + ((edges.get i).get j).gates))⟩

def binaryClosedBagsWidth (m p q : ℕ) : ℕ :=
  binaryGraphEnergyWidth m p + fractionWidth (fractionWidth (binaryGraphEstimateBits p m + q))

def binaryClosedBagsGateBound (n w m G : ℕ) : ℕ :=
  n * binaryEnergyMeanGateBound w m (binaryDerivativeGateBound w G) +
    n ^ 2 * (binaryEnergyMeanGateBound w m (binaryDerivativeGateBound w (binaryDerivativeGateBound w G)) +
      binaryObserveEdgeGateBound w)

theorem binaryClosedBags_spec {n w m p q G : ℕ}
    (f : Cube (Fin n) → BinaryWork (BinaryFraction w)) (f₀ : Cube (Fin n) → ℚ)
    (hf : ∀ x, (f x).value.Valid ∧ (f x).value.interpret = f₀ x ∧ (f x).gates ≤ G)
    {D : ℤ} (hD : 0 < D) (hcap : D ≤ (2 : ℤ) ^ p)
    (hclear : ∀ x, ClearsDenominator D (f₀ x)) (hmag : ∀ x, |f₀ x| ≤ 1)
    (z z' : EnergyTape (Fin n) m) (hm : 0 < m)
    (η τ : BinaryFraction w) (hη : η.Valid) (hτ : τ.Valid)
    (hfη : RationalWordFits q η.interpret) (hfτ : RationalWordFits q τ.interpret)
    (hw : binaryClosedBagsWidth m p q ≤ w) :
    (binaryClosedBags f z z' η τ).value = rationalClosedBag f₀ z z' η.interpret τ.interpret ∧
      (binaryClosedBags f z z' η τ).gates ≤ binaryClosedBagsGateBound n w m G := by
  let q' := binaryGraphEstimateBits p m + q
  have hw₁ : binaryGraphEnergyWidth m p ≤ w := by unfold binaryClosedBagsWidth at hw; omega
  have hw₂ : fractionWidth (fractionWidth q') ≤ w := by unfold q' binaryClosedBagsWidth at *; omega
  obtain ⟨hV, hP⟩ := binaryGraphEnergyEstimates_spec f f₀ hf hD hcap hclear hmag z z' hm hw₁
  obtain ⟨hVf, hPf⟩ := rationalGraphEstimates_wordFits f₀ hD hcap hclear hmag z z' hm
  let edge (i j : Fin n) := binaryObserveEdge (binaryVertexEstimate f z i).value
    (binaryVertexEstimate f z j).value (binaryPairEstimate f z' i j).value η τ
  have hEdge (i j : Fin n) : (edge i j).value = rationalObservedEdge f₀ z z' η.interpret τ.interpret i j ∧
      (edge i j).gates ≤ binaryObserveEdgeGateBound w := by
    obtain ⟨hv, hg⟩ := binaryObserveEdge_spec (binaryVertexEstimate f z i).value
      (binaryVertexEstimate f z j).value (binaryPairEstimate f z' i j).value η τ
      (hV i).1 (hV j).1 (hP i j).1 hη hτ
      ((hV i).2.1.symm ▸ (hVf i).mono (Nat.le_add_right _ _))
      ((hV j).2.1.symm ▸ (hVf j).mono (Nat.le_add_right _ _))
      ((hP i j).2.1.symm ▸ (hPf i j).mono (Nat.le_add_right _ _))
      (hfη.mono (Nat.le_add_left _ _)) (hfτ.mono (Nat.le_add_left _ _)) hw₂
    refine ⟨?_, hg⟩
    exact hv.trans (by rw [(hV i).2.1, (hV j).2.1, (hP i j).2.1]; rfl)
  have hget {d : ℕ} {X : Type} (f : Fin d → X) (i : Fin d) : (Vector.ofFn f).get i = f i :=
    Vector.getElem_ofFn i.isLt
  constructor
  · funext i
    simp only [binaryClosedBags, rationalClosedBag, hget]
    congr 1
    ext j
    simp only [Finset.mem_filter]
    change (j ∈ Finset.univ.erase i ∧ (edge i j).value = true) ↔ _
    rw [(hEdge i j).1]
  · let V := binaryEnergyMeanGateBound w m (binaryDerivativeGateBound w G)
    let E := binaryEnergyMeanGateBound w m (binaryDerivativeGateBound w (binaryDerivativeGateBound w G))
    let C := binaryObserveEdgeGateBound w
    simp only [binaryClosedBags, hget, binaryClosedBagsGateBound]
    calc
      _ ≤ (∑ _i : Fin n, V) + ∑ _i : Fin n, ∑ _j : Fin n, (E + C) := by
        apply Nat.add_le_add
        · exact Finset.sum_le_sum (fun i _ => (hV i).2.2)
        · apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro j _
          exact Nat.add_le_add (hP i j).2.2 (hEdge i j).2
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, V, E, C]; ring

def binaryCommonDNFBags {m : ℕ} (n s r k : ℕ) (γ : ℚ) (p q : ℕ)
    (f : Cube (Fin n) → BinaryWork (BinaryFraction (binaryClosedBagsWidth m p q)))
    (z : EnergyTape (Fin n) m × EnergyTape (Fin n) m) : BinaryWork (Fin n → Finset (Fin n)) :=
  binaryClosedBags f z.1 z.2 (BinaryFraction.encodeRat _ (rationalCommonDNFPrecision n s r k γ))
    (BinaryFraction.encodeRat _ (rationalCommonDNFThreshold s r k γ))

theorem binaryCommonDNFBags_spec {m G : ℕ} (n s r k : ℕ) (γ : ℚ) {p q : ℕ}
    (f : Cube (Fin n) → BinaryWork (BinaryFraction (binaryClosedBagsWidth m p q)))
    (f₀ : Cube (Fin n) → ℚ) (hf : ∀ x, (f x).value.Valid ∧ (f x).value.interpret = f₀ x ∧ (f x).gates ≤ G)
    {D : ℤ} (hD : 0 < D) (hcap : D ≤ (2 : ℤ) ^ p)
    (hclear : ∀ x, ClearsDenominator D (f₀ x)) (hmag : ∀ x, |f₀ x| ≤ 1)
    (z : EnergyTape (Fin n) m × EnergyTape (Fin n) m) (hm : 0 < m)
    (hη : RationalWordFits q (rationalCommonDNFPrecision n s r k γ))
    (hτ : RationalWordFits q (rationalCommonDNFThreshold s r k γ)) :
    (binaryCommonDNFBags n s r k γ p q f z).value = rationalCommonDNFBags n s r k γ f₀ z ∧
      (binaryCommonDNFBags n s r k γ p q f z).gates ≤ binaryClosedBagsGateBound n (binaryClosedBagsWidth m p q) m G := by
  let w := binaryClosedBagsWidth m p q
  have hqw : q ≤ w := by unfold w binaryClosedBagsWidth fractionWidth binaryGraphEstimateBits; omega
  obtain ⟨hηv, hηe⟩ := BinaryFraction.encodeRat_spec (hη.mono hqw)
  obtain ⟨hτv, hτe⟩ := BinaryFraction.encodeRat_spec (hτ.mono hqw)
  obtain ⟨he, hg⟩ := binaryClosedBags_spec f f₀ hf hD hcap hclear hmag z.1 z.2 hm
    (BinaryFraction.encodeRat w _) (BinaryFraction.encodeRat w _) hηv hτv (hηe.symm ▸ hη) (hτe.symm ▸ hτ) le_rfl
  exact ⟨he.trans (by rw [hηe, hτe]; rfl), hg⟩

end Graph

end LeanPapers.LowRankCuts
