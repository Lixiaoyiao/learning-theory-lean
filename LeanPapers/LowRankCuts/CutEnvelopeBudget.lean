import LeanPapers.LowRankCuts.CutEnvelopes

/-! Explicit local fourth-moment budgets for the factors of B.13–B.14. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical

noncomputable section

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]

abbrev TiltEnvelopeIndex (K : Type*) := K ⊕ K ⊕ (K × K) ⊕ K

def tiltEnvelopeSupport (L : Finset I) (B : K → Finset I) : TiltEnvelopeIndex K → Finset I
  | .inl i => B i ∩ L
  | .inr (.inl i) => B i ∩ Lᶜ
  | .inr (.inr (.inl (i,j))) => (B i ∩ L) ∪ (B j ∩ Lᶜ)
  | .inr (.inr (.inr i)) => B i

def tiltEnvelopeWeight (L : Finset I) (a : Cube I → ℂ) (B : K → Finset I) (c : K → ℝ)
    (θ : ℝ) : TiltEnvelopeIndex K → ℝ
  | .inl i => c i * dyadicMass (B i \ L).card
  | .inr (.inl i) => c i * dyadicMass (B i \ Lᶜ).card
  | .inr (.inr (.inl (i,j))) =>
    (1+θ) * (c i*c j * dyadicMass ((B i\L).card + (B j\Lᶜ).card))
  | .inr (.inr (.inr i)) => θ * cutCrossWeight L a c i

def crossingCharge (L : Finset I) (a : Cube I → ℂ) : ℝ :=
  if hasCrossingMode L a then 1 else 0

theorem crossingCharge_nonneg (L : Finset I) (a : Cube I → ℂ) : 0 ≤ crossingCharge L a := by
  unfold crossingCharge
  split <;> norm_num

private theorem mixed_envelope_eval (L : Finset I) (B : K → Finset I) (c : K → ℝ) (x : Cube I) :
    cutSideEnvelope L B c x * cutSideEnvelope Lᶜ B c x =
      ∑ p : K × K, (c p.1*c p.2*dyadicMass ((B p.1\L).card + (B p.2\Lᶜ).card)) *
        allTrue ((B p.1 ∩ L) ∪ (B p.2 ∩ Lᶜ)) x := by
  unfold cutSideEnvelope positiveEnvelope
  rw [Finset.sum_mul, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [dyadicMass_add, ← allTrue_mul]
  ring

theorem tiltEnvelope_identity (L : Finset I) (a : Cube I → ℂ) (B : K → Finset I)
    (c : K → ℝ) (θ : ℝ) (x : Cube I) :
    separatedEnvelope L B c x + θ * correctionEnvelope L a B c x =
      1 + positiveEnvelope (tiltEnvelopeSupport L B) (tiltEnvelopeWeight L a B c θ) x := by
  unfold separatedEnvelope correctionEnvelope
  have h₁ : ∑ i : K, (θ * cutCrossWeight L a c i) * allTrue (B i) x = θ * cutCrossEnvelope L a B c x := by
    unfold cutCrossEnvelope positiveEnvelope
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _)
  have h₂ :
      (∑ p : K × K, ((1+θ) * (c p.1*c p.2*dyadicMass ((B p.1\L).card + (B p.2\Lᶜ).card))) *
        allTrue ((B p.1 ∩ L) ∪ (B p.2 ∩ Lᶜ)) x) =
      (1+θ) * (cutSideEnvelope L B c x * cutSideEnvelope Lᶜ B c x) := by
    rw [mixed_envelope_eval, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _)
  change _ = 1 + ∑ i : TiltEnvelopeIndex K, tiltEnvelopeWeight L a B c θ i * allTrue (tiltEnvelopeSupport L B i) x
  simp only [TiltEnvelopeIndex, Fintype.sum_sum_type, tiltEnvelopeWeight, tiltEnvelopeSupport, h₁, h₂]
  change _ = 1 + (cutSideEnvelope L B c x + (cutSideEnvelope Lᶜ B c x + _))
  ring

omit [Fintype I] in
private theorem side_envelope_charge (B S : Finset I) {c C : ℝ}
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hcC : c ≤ C) {m w : ℕ} (hm : 1 ≤ m) (hw : w ≤ B.card) :
    let z := c * dyadicMass (B\S).card
    (z + z^m) * dyadicMass (B∩S).card ≤ (C+C^m) * dyadicMass w := by
  dsimp only
  have h := tilted_envelope_charge_le (mul_nonneg hc (dyadicMass_pos _).le) hC (le_refl (1:ℝ)) hm
    0 (B\S).card (B∩S).card (by norm_num)
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_right hcC (dyadicMass_pos _).le)
  simp only [pow_zero, mul_one, Finset.card_sdiff_add_card_inter] at h
  exact h.trans (mul_le_mul_of_nonneg_left (dyadicMass_antitone hw) (by positivity))

private theorem two_side_total_width (U V L : Finset I) :
    (U\L).card + (V\Lᶜ).card + ((U∩L) ∪ (V∩Lᶜ)).card = U.card+V.card := by
  have h : Disjoint (U∩L) (V∩Lᶜ) := Finset.disjoint_left.mpr (fun z hU hV => by
    exact (Finset.mem_compl.mp (Finset.mem_inter.mp hV).2) (Finset.mem_inter.mp hU).2)
  rw [Finset.card_union_of_disjoint h]
  have hU := Finset.card_sdiff_add_card_inter U L
  have hV := Finset.card_sdiff_add_card_inter V Lᶜ
  omega

private theorem mixed_envelope_charge (U V L : Finset I) {c₁ c₂ C Θ : ℝ}
    (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (hC : 0 ≤ C) (h₁C : c₁ ≤ C) (h₂C : c₂ ≤ C)
    (hΘ : 1 ≤ Θ) {m w : ℕ} (hm : 1 ≤ m) (hpow : Θ^m ≤ (2:ℝ)^w)
    (hw₁ : w ≤ U.card) (hw₂ : w ≤ V.card) :
    let z := (1+Θ) * (c₁*c₂ * dyadicMass ((U\L).card + (V\Lᶜ).card))
    (z + z^m) * dyadicMass ((U∩L)∪(V∩Lᶜ)).card ≤
      let C' := C + 2*C^2
      (C'+C'^m) * dyadicMass w := by
  let C' := C+2*C^2
  let σ := dyadicMass ((U\L).card + (V\Lᶜ).card)
  have hσ : 0 ≤ σ := (dyadicMass_pos _).le
  have hc : c₁*c₂ ≤ C^2 := by simpa only [pow_two] using mul_le_mul h₁C h₂C h₂ hC
  have hΘ₀ : 0 ≤ Θ := zero_le_one.trans hΘ
  have hZ : (1+Θ)*(c₁*c₂*σ) ≤ C'*Θ*σ := by
    calc
      _ ≤ (2*Θ)*(C^2*σ) := mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hc hσ)
        (by positivity) (by positivity)
      _ = (2*C^2)*Θ*σ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [C']; linarith) hΘ₀) hσ
  have h := tilted_envelope_charge_le (by positivity : 0 ≤ (1+Θ)*(c₁*c₂*σ))
    (by dsimp [C']; positivity : 0 ≤ C') hΘ hm w ((U\L).card+(V\Lᶜ).card)
    ((U∩L)∪(V∩Lᶜ)).card hpow hZ
  rw [two_side_total_width] at h
  refine h.trans ?_
  have hmass : dyadicMass (U.card+V.card) ≤ dyadicMass (w+w) := dyadicMass_antitone (by omega)
  calc
    _ ≤ (C'+C'^m)*(2:ℝ)^w*dyadicMass (w+w) :=
      mul_le_mul_of_nonneg_left hmass (by dsimp [C']; positivity)
    _ = _ := by
      rw [dyadicMass_add]
      calc
        _ = (C'+C'^m)*(dyadicMass w * (2:ℝ)^w)*dyadicMass w := by ring
        _ = _ := by rw [dyadicMass_mul_pow, mul_one]

def localCutMomentConstant (m count : ℕ) (C : ℝ) : ℝ :=
  let C' := C+2*C^2
  momentBudgetConstant m count * (count:ℝ) * (C'+C'^m)

theorem localCutMomentConstant_nonneg (m count : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ localCutMomentConstant m count C := by
  unfold localCutMomentConstant momentBudgetConstant
  positivity

theorem localCutMomentConstant_mono (m : ℕ) {i j : ℕ} (hij : i ≤ j) {C : ℝ} (hC : 0 ≤ C) :
    localCutMomentConstant m i C ≤ localCutMomentConstant m j C := by
  have h : (i:ℝ) ≤ (j:ℝ) := by exact_mod_cast hij
  unfold localCutMomentConstant momentBudgetConstant
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul _ h (Nat.cast_nonneg _) (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ (i:ℝ)+1)
    (by linarith : (i:ℝ)+1 ≤ (j:ℝ)+1) _) (by positivity)

/-- B.14's local moment input. Only clusters with a genuine crossing
mode pay the extra, width-independent term. -/
theorem regularCut_localMoment_le (L : Finset I) (a : Cube I → ℂ) (B : K → Finset I)
    (c : K → ℝ) {C θ : ℝ} (hC : 0 ≤ C) (hc : ∀ k, 0 ≤ c k) (hcap : ∀ k, c k ≤ C)
    {m w : ℕ} (hm : 1 ≤ m) (hw : ∀ k, w ≤ (B k).card)
    (hθ : 1 ≤ θ) (hpow : θ^m ≤ (2:ℝ)^w) :
    average (fun x => (separatedEnvelope L B c x + θ * correctionEnvelope L a B c x)^m) ≤
      1 + localCutMomentConstant m (Fintype.card (TiltEnvelopeIndex K)) C *
        (dyadicMass w + crossingCharge L a) := by
  let N := Fintype.card (TiltEnvelopeIndex K)
  let C' := C+2*C^2
  let A := tiltEnvelopeWeight L a B c θ
  let D := tiltEnvelopeSupport L B
  let κ := dyadicMass w + crossingCharge L a
  have hC' : 0 ≤ C' := by dsimp [C']; positivity
  have hCle (k) : c k ≤ C' := (hcap k).trans (by dsimp [C']; linarith [sq_nonneg C])
  have hA (i) : 0 ≤ A i := by
    rcases i with i | i | i | i
    · exact mul_nonneg (hc i) (dyadicMass_pos _).le
    · exact mul_nonneg (hc i) (dyadicMass_pos _).le
    · exact mul_nonneg (by linarith) (mul_nonneg (mul_nonneg (hc _) (hc _)) (dyadicMass_pos _).le)
    · change 0 ≤ θ * cutCrossWeight L a c i
      apply mul_nonneg (zero_le_one.trans hθ)
      unfold cutCrossWeight
      split
      · exact hc i
      · exact le_rfl
  have hwκ : dyadicMass w ≤ κ := le_add_of_nonneg_right (crossingCharge_nonneg _ _)
  have hcharge (i) : (A i + A i^m)*dyadicMass (D i).card ≤ (C'+C'^m)*κ := by
    rcases i with i | i | i | i
    · exact (side_envelope_charge (B i) L (hc i) hC' (hCle i) hm (hw i)).trans
        (mul_le_mul_of_nonneg_left hwκ (by positivity))
    · exact (side_envelope_charge (B i) Lᶜ (hc i) hC' (hCle i) hm (hw i)).trans
        (mul_le_mul_of_nonneg_left hwκ (by positivity))
    · exact (mixed_envelope_charge (B i.1) (B i.2) L (hc _) (hc _) hC (hcap _) (hcap _)
        hθ hm hpow (hw _) (hw _)).trans (mul_le_mul_of_nonneg_left hwκ (by positivity))
    · change (θ * cutCrossWeight L a c i + (θ * cutCrossWeight L a c i)^m) * dyadicMass (B i).card ≤ _
      by_cases h : hasCrossingMode L a
      · rw [cutCrossWeight, if_pos h]
        have ht := tilted_envelope_charge_le (mul_nonneg (zero_le_one.trans hθ) (hc i)) hC' hθ hm
          w 0 (B i).card hpow (by simpa [dyadicMass, mul_comm] using
            mul_le_mul_of_nonneg_left (hCle i) (zero_le_one.trans hθ))
        simp only [zero_add] at ht
        refine ht.trans ?_
        have hv := mul_le_mul_of_nonneg_left (dyadicMass_antitone (hw i))
          (by positivity : 0 ≤ (C'+C'^m)*(2:ℝ)^w)
        have hv' : (C'+C'^m)*(2:ℝ)^w*dyadicMass w = C'+C'^m := by
          rw [mul_assoc, mul_comm ((2:ℝ)^w) (dyadicMass w), dyadicMass_mul_pow, mul_one]
        rw [hv'] at hv
        have hk : (1:ℝ) ≤ κ := by simp [κ, crossingCharge, h, (dyadicMass_pos w).le]
        exact hv.trans (le_mul_of_one_le_right (by positivity) hk)
      · rw [cutCrossWeight, if_neg h, mul_zero, zero_pow (Nat.ne_of_gt hm), zero_add, zero_mul]
        exact mul_nonneg (by positivity) ((dyadicMass_pos _).le.trans hwκ)
  simp_rw [tiltEnvelope_identity]
  refine (conjunctionEnvelope_moment hm D A hA).trans ?_
  apply add_le_add_right
  have hz : (∑ i, (A i+A i^m)*dyadicMass (D i).card) ≤ (N:ℝ) * ((C'+C'^m)*κ) := by
    calc
      _ ≤ ∑ _i : TiltEnvelopeIndex K, (C'+C'^m)*κ := Finset.sum_le_sum (fun i _ => hcharge i)
      _ = _ := by simp [N, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left hz (momentBudgetConstant_nonneg _ _)).trans_eq (by
    unfold localCutMomentConstant N C' κ
    ring)

end
end LeanPapers.LowRankCuts
