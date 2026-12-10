import LeanPapers.LowRankCuts.BinaryWeakSweep

/-! Fixed-width evaluation of a stored boosting program and its residual. -/

namespace LeanPapers.LowRankCuts

variable {Ω : Type*}

def binarySigned {w : ℕ} (x : BinaryFraction w) : BinaryWork (BinaryFraction w) :=
  let test := binaryFractionLt x (binaryFractionZero w)
  let pos := BinaryFraction.encodeRat w 1
  ⟨if test.value then pos.negate else pos, test.gates + 1⟩

theorem binarySigned_spec {w : ℕ} (x : BinaryFraction w) (hx : x.Valid) (hw : 2 ≤ w) :
    (binarySigned x).value.Valid ∧ (binarySigned x).value.interpret = rationalSigned x.interpret ∧
      (binarySigned x).gates ≤ binaryComparisonGateBound w + 1 := by
  let pos := BinaryFraction.encodeRat w 1
  obtain ⟨hz, hze⟩ := binaryFractionZero_spec (n := w) (by omega)
  have ht : RationalWordFits 2 (1 : ℚ) := by unfold RationalWordFits; decide
  obtain ⟨hp, hpe⟩ := BinaryFraction.encodeRat_spec (ht.mono hw)
  obtain ⟨hc, hg⟩ := binaryFractionLt_spec x (binaryFractionZero w) hx hze
  rw [hz] at hc
  have hcost : (binarySigned x).gates = binaryComparisonGateBound w + 1 := by
    exact congrArg (· + 1) hg
  refine ⟨?_, ?_, hcost.le⟩
  · change (if (binaryFractionLt x (binaryFractionZero w)).value then pos.negate else pos).Valid
    split <;> exact hp
  · change (if (binaryFractionLt x (binaryFractionZero w)).value then pos.negate else pos).interpret = _
    by_cases h : x.interpret < 0
    · have h' : ¬ 0 ≤ x.interpret := not_le.mpr h
      simp only [hc.mpr h, if_true, BinaryFraction.negate_value, rationalSigned, if_neg h']
      exact congrArg Neg.neg hpe
    · simp only [Bool.eq_false_of_not_eq_true (fun e => h (hc.mp e)), Bool.false_eq_true, if_false,
        rationalSigned, if_pos (le_of_not_gt h)]
      exact hpe

inductive BinaryScoreMove (Ω : Type*) (w : ℕ)
  | weak (f : Ω → BinaryWork (BinaryFraction w))
  | correctSign

def BinaryScoreMove.erase {w : ℕ} : BinaryScoreMove Ω w → RationalScoreMove Ω
  | .weak f => .weak fun x => (f x).value.interpret
  | .correctSign => .correctSign

def BinaryScoreMove.direction {w : ℕ} (a : BinaryFraction w) (x : Ω) :
    BinaryScoreMove Ω w → BinaryWork (BinaryFraction w)
  | .weak f => f x
  | .correctSign =>
    let signed := binarySigned a
    ⟨signed.value.negate, signed.gates + 1⟩

def BinaryScoreMove.Fits {w : ℕ} (p G : ℕ) : BinaryScoreMove Ω w → Prop
  | .weak f => ∀ x, (f x).value.Valid ∧ RationalWordFits p (f x).value.interpret ∧ (f x).gates ≤ G
  | .correctSign => True

theorem BinaryScoreMove.direction_spec {w p G : ℕ} (m : BinaryScoreMove Ω w) (hm : m.Fits p G)
    (a : BinaryFraction w) (ha : a.Valid) (x : Ω) (hp : 2 ≤ p) (hw : 2 ≤ w) :
    let dir := m.direction a x
    dir.value.Valid ∧ dir.value.interpret = m.erase.direction (fun _ => a.interpret) x ∧
      RationalWordFits p dir.value.interpret ∧ dir.gates ≤ G + (binaryComparisonGateBound w + 2) := by
  cases m with
  | weak f =>
    obtain ⟨hf, hb, hg⟩ := hm x
    exact ⟨hf, rfl, hb, hg.trans (Nat.le_add_right _ _)⟩
  | correctSign =>
    let s := binarySigned a
    obtain ⟨hv, he, hg⟩ := binarySigned_spec a ha hw
    have h₁ : RationalWordFits 2 (1 : ℚ) := by unfold RationalWordFits; decide
    have hfit : RationalWordFits p (-s.value.interpret) := by
      rw [show s.value.interpret = _ from he]
      unfold rationalSigned
      split
      · exact h₁.negate_value.mono hp
      · rw [neg_neg]; exact h₁.mono hp
    refine ⟨hv, ?_, ?_, ?_⟩
    · exact s.value.negate_value.trans (congrArg Neg.neg he)
    · simpa only [BinaryScoreMove.direction, BinaryFraction.negate_value] using hfit
    · change s.gates + 1 ≤ _
      have hg' : s.gates ≤ binaryComparisonGateBound w + 1 := hg
      omega

def binaryBoostUpdate {w : ℕ} (η a h : BinaryFraction w) : BinaryWork (BinaryFraction w) :=
  let product := binaryCheckedOperation .mul η h
  let next := binaryCheckedOperation .add a product.value
  let out := binaryClip next.value
  ⟨out.value, product.gates + next.gates + out.gates⟩

def binaryBoostUpdateGateBound (w : ℕ) : ℕ :=
  2 * registerOperationGateBound w + (2 * binaryComparisonGateBound w + 1)

theorem binaryBoostUpdate_spec {w p : ℕ} (η a h : BinaryFraction w)
    (hvη : η.Valid) (hva : a.Valid) (hvh : h.Valid) (hη : RationalWordFits p η.interpret)
    (ha : RationalWordFits p a.interpret) (hh : RationalWordFits p h.interpret)
    (hp : 2 ≤ p) (hw : fractionWidth (fractionWidth p) ≤ w) :
    (binaryBoostUpdate η a h).value.Valid ∧
      (binaryBoostUpdate η a h).value.interpret = rationalClip (a.interpret + η.interpret * h.interpret) ∧
      (binaryBoostUpdate η a h).gates ≤ binaryBoostUpdateGateBound w := by
  have hp' : p ≤ fractionWidth p := by unfold fractionWidth; omega
  have hpw : fractionWidth p ≤ w := by
    change fractionWidth p + (fractionWidth p + 1) ≤ w at hw
    omega
  have hpw₂ := hp.trans (hp'.trans hpw)
  let z := binaryCheckedOperation .mul η h
  have hz := RationalOp.mul.eval_wordFits hη hh
  obtain ⟨hzv, hze, hzg⟩ := binaryCheckedOperation_spec .mul η h hvη hvh (hz.mono hpw)
  have hzfit : RationalWordFits (fractionWidth p) z.value.interpret := hze.symm ▸ hz
  have hn := RationalOp.add.eval_wordFits (ha.mono hp') hzfit
  let next := binaryCheckedOperation .add a z.value
  obtain ⟨hnv, hne, hng⟩ := binaryCheckedOperation_spec .add a z.value hva hzv (hn.mono hw)
  obtain ⟨hcv, hce, hcg⟩ := binaryClip_spec next.value hnv hpw₂
  refine ⟨hcv, ?_, ?_⟩
  · change (binaryClip next.value).value.interpret = _
    rw [hce, show next.value.interpret = _ from hne, RationalOp.eval, show z.value.interpret = _ from hze]
    rfl
  · exact (Nat.add_le_add (Nat.add_le_add hzg hng) hcg).trans_eq (by unfold binaryBoostUpdateGateBound; ring)

def binaryEvaluateScore {w : ℕ} (η : BinaryFraction w) : List (BinaryScoreMove Ω w) →
    Ω → BinaryWork (BinaryFraction w)
  | [], _ => ⟨binaryFractionZero w, 0⟩
  | move :: earlier, x =>
    let prev := binaryEvaluateScore η earlier x
    let dir := move.direction prev.value x
    let out := binaryBoostUpdate η prev.value dir.value
    ⟨out.value, prev.gates + dir.gates + out.gates⟩

def binaryScoreMoveGateBound (w G : ℕ) : ℕ :=
  G + (binaryComparisonGateBound w + 2) + binaryBoostUpdateGateBound w

theorem binaryEvaluateScore_spec {w p G : ℕ} (η : BinaryFraction w) (hη : η.Valid)
    (hηp : RationalWordFits p η.interpret) (hp : 2 ≤ p) (hw : fractionWidth (fractionWidth p) ≤ w)
    (program : List (BinaryScoreMove Ω w)) (hm : ∀ m ∈ program, m.Fits p G)
    (hscore : ∀ suffix, suffix <:+ program → ∀ x,
      RationalWordFits p (evaluateRationalScore η.interpret (suffix.map BinaryScoreMove.erase) x))
    (x : Ω) :
    (binaryEvaluateScore η program x).value.Valid ∧
      (binaryEvaluateScore η program x).value.interpret =
        evaluateRationalScore η.interpret (program.map BinaryScoreMove.erase) x ∧
      (binaryEvaluateScore η program x).gates ≤ program.length * binaryScoreMoveGateBound w G := by
  have hw₂ : 2 ≤ w := by unfold fractionWidth at hw; omega
  induction program with
  | nil =>
    obtain ⟨hz, hv⟩ := binaryFractionZero_spec (n := w) (by omega)
    exact ⟨hv, hz, by simp [binaryEvaluateScore]⟩
  | cons move earlier ih =>
    obtain ⟨hv, he, hg⟩ := ih (fun m hh => hm m (List.mem_cons_of_mem _ hh))
      (fun s hs => hscore s (hs.trans (List.suffix_cons _ _)))
    let prev := binaryEvaluateScore η earlier x
    let dir := move.direction prev.value x
    have hfit : RationalWordFits p prev.value.interpret := he.symm ▸ hscore earlier (List.suffix_cons _ _) x
    obtain ⟨hdv, hde, hdp, hdg⟩ := BinaryScoreMove.direction_spec move (hm move List.mem_cons_self)
      prev.value hv x hp hw₂
    obtain ⟨hov, hoe, hog⟩ := binaryBoostUpdate_spec η prev.value dir.value hη hv hdv hηp hfit hdp hp hw
    refine ⟨hov, ?_, ?_⟩
    · change (binaryBoostUpdate η prev.value dir.value).value.interpret = _
      rw [hoe, show dir.value.interpret = _ from hde, show prev.value.interpret = _ from he]
      rfl
    · exact (Nat.add_le_add (Nat.add_le_add hg hdg) hog).trans_eq (by
        simp only [List.length_cons, Nat.succ_mul, binaryScoreMoveGateBound]
        ring)

def binaryResidualAt {w : ℕ} (label score : BinaryFraction w) : BinaryWork (BinaryFraction w) :=
  let sub := binaryCheckedOperation .sub label score
  let half := binaryCheckedOperation .div sub.value (BinaryFraction.encodeRat w 2)
  ⟨half.value, sub.gates + half.gates⟩

theorem binaryResidualAt_spec {w p : ℕ} (label score : BinaryFraction w)
    (hl : label.Valid) (hs : score.Valid) (hlp : RationalWordFits p label.interpret)
    (hsp : RationalWordFits p score.interpret) (hp : 2 ≤ p) (hw : fractionWidth (fractionWidth p) ≤ w) :
    (binaryResidualAt label score).value.Valid ∧
      (binaryResidualAt label score).value.interpret = (label.interpret - score.interpret) / 2 ∧
      (binaryResidualAt label score).gates ≤ 2 * registerOperationGateBound w := by
  have hp' : p ≤ fractionWidth p := by unfold fractionWidth; omega
  have hpw : fractionWidth p ≤ w := by
    change fractionWidth p + (fractionWidth p + 1) ≤ w at hw
    omega
  have ht : RationalWordFits 2 (2 : ℚ) := by unfold RationalWordFits; decide
  obtain ⟨htv, hte⟩ := BinaryFraction.encodeRat_spec (ht.mono (hp.trans (hp'.trans hpw)))
  let s := binaryCheckedOperation .sub label score
  have hh := RationalOp.sub.eval_wordFits hlp hsp
  obtain ⟨hsv, hse, hsg⟩ := binaryCheckedOperation_spec .sub label score hl hs (hh.mono hpw)
  have hh' : RationalWordFits (fractionWidth p) s.value.interpret := hse.symm ▸ hh
  have hk := RationalOp.div.eval_wordFits hh' (hte.symm ▸ ht.mono (hp.trans hp'))
  obtain ⟨hov, hoe, hog⟩ := binaryCheckedOperation_spec .div s.value (BinaryFraction.encodeRat w 2) hsv htv (hk.mono hw)
  refine ⟨hov, ?_, ?_⟩
  · rw [hte, show s.value.interpret = _ from hse] at hoe
    exact hoe
  · exact (Nat.add_le_add hsg hog).trans_eq (by ring)

end LeanPapers.LowRankCuts
