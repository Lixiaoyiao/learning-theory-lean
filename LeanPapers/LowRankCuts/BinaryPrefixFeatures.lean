import LeanPapers.LowRankCuts.BinaryMedianTrace

/-! Exact binary evaluation of the learner's stored prefix maps. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix

def binaryCandidateFrom {w r j : ℕ} (prev : Vector (BinaryFraction w) r)
    (x : Cube (Fin (j + 1))) (a : Fin (2 * r)) : BinaryFraction w :=
  let q := rationalExtensionIndex r a
  let v := prev.get q.1
  if q.2 && !x (Fin.last j) then v.negate else v

theorem binaryCandidateFrom_spec {w r j : ℕ} (p : PrefixChain j r) (prev : Vector (BinaryFraction w) r)
    (x : Cube (Fin (j + 1)))
    (hv : ∀ i, (prev.get i).Valid) (he : ∀ i, (prev.get i).interpret = p.basis i (fun l => x l.castSucc))
    (a : Fin (2 * r)) :
    (binaryCandidateFrom prev x a).Valid ∧
      (binaryCandidateFrom prev x a).interpret = rationalCandidate p a x := by
  unfold binaryCandidateFrom rationalCandidate
  let q := rationalExtensionIndex r a
  let selected := if q.2 && !x (Fin.last j) then (prev.get q.1).negate else prev.get q.1
  change selected.Valid ∧ selected.interpret =
    p.basis q.1 (fun l => x l.castSucc) * (if q.2 then rationalBit (x (Fin.last j)) else 1)
  have hh := he q.1
  have hg := hv q.1
  have hn : (prev.get q.1).negate.Valid := hg
  cases hq : q.2 <;> cases hx : x (Fin.last j) <;>
    simp_all [selected, rationalBit, BinaryFraction.negate_value]

inductive BinaryPrefixArchive (w : ℕ) : ℕ → ℕ → Type
  | start : BinaryPrefixArchive w 0 1
  | extend {j r k : ℕ} (earlier : BinaryPrefixArchive w j r)
      (keep : BinaryMatrix (2 * r) k w) : BinaryPrefixArchive w (j + 1) k

inductive BinaryPrefixArchive.Encodes {w : ℕ} : {j r : ℕ} →
    BinaryPrefixArchive w j r → PrefixChain j r → Prop
  | start : Encodes .start .start
  | extend {j r k : ℕ} {earlier : BinaryPrefixArchive w j r} {chain : PrefixChain j r}
      {stored : BinaryMatrix (2 * r) k w} {keep : Matrix (Fin r × Bool) (Fin k) ℚ}
      (h : Encodes earlier chain) (hc : stored.Represents (fun i l => keep (rationalExtensionIndex r i) l)) :
      Encodes (.extend earlier stored) (.extend chain keep)

def BinaryPrefixArchive.encode (w : ℕ) : {j r : ℕ} → PrefixChain j r → BinaryPrefixArchive w j r
  | _, _, .start => .start
  | _, _, .extend (r := r) earlier keep =>
    .extend (encode w earlier) (BinaryMatrix.encode w (fun i k => keep (rationalExtensionIndex r i) k))

def BinaryPrefixArchive.evaluate {w : ℕ} : {j r : ℕ} → BinaryPrefixArchive w j r →
    Cube (Fin j) → BinaryWork (Vector (BinaryFraction w) r)
  | _, _, .start, _ => ⟨Vector.ofFn (fun _ => BinaryFraction.encodeRat w 1), 0⟩
  | _, _, .extend (r := r) earlier keep, x =>
    let prev := earlier.evaluate (fun l => x l.castSucc)
    let a : BinaryMatrix 1 (2 * r) w := fun _ i => binaryCandidateFrom prev.value x i
    let product := binaryMatrixMultiply a keep
    ⟨Vector.ofFn (product.value 0), prev.gates + 2 * r + product.gates⟩

def binaryPrefixFeatures (w : ℕ) {j r : ℕ} (chain : PrefixChain j r) (x : Cube (Fin j)) :
    BinaryWork (Vector (BinaryFraction w) r) :=
  (BinaryPrefixArchive.encode w chain).evaluate x

/-- The stored maps have width at most K, a common denominator of at most
2^p per level, and entries in [-1,1]. -/
inductive PrefixMapBounds (K p : ℕ) : {j r : ℕ} → PrefixChain j r → Prop
  | start : PrefixMapBounds K p (.start)
  | extend {j r k : ℕ} {earlier : PrefixChain j r} {keep : Matrix (Fin r × Bool) (Fin k) ℚ}
      {D : ℤ} (h : PrefixMapBounds K p earlier) (hk : k ≤ K)
      (hD : 0 < D) (hcap : D ≤ (2 : ℤ) ^ p)
      (hclear : ∀ i m, ClearsDenominator D (keep i m)) (hmag : ∀ i m, |keep i m| ≤ 1) :
      PrefixMapBounds K p (.extend earlier keep)

theorem PrefixMapBounds.rank_le {K p j r : ℕ} {chain : PrefixChain j r}
    (h : PrefixMapBounds K p chain) (hK : 0 < K) : r ≤ K := by
  cases h with
  | start => omega
  | extend _ hk _ _ _ _ => exact hk

def prefixFeatureRegisterWidth (j K p : ℕ) : ℕ := j * (p + unsignedBits (2 * K)) + 2

def prefixFeatureLevelGateBound (K w : ℕ) : ℕ :=
  2 * K + K * ((8 * K + 1) * registerInstructionGateBound w)

theorem BinaryPrefixArchive.evaluate_spec {K p j r w : ℕ} {chain : PrefixChain j r}
    {archive : BinaryPrefixArchive w j r} (harchive : archive.Encodes chain)
    (h : PrefixMapBounds K p chain) (hK : 0 < K) (x : Cube (Fin j))
    (hw : prefixFeatureRegisterWidth j K p ≤ w) :
    let out := archive.evaluate x
    (∀ i, (out.value.get i).Valid ∧ (out.value.get i).interpret = chain.basis i x) ∧
      out.gates ≤ j * prefixFeatureLevelGateBound K w ∧
      ∃ D : ℤ, 0 < D ∧ D ≤ (2 : ℤ) ^ (j * p) ∧
        (∀ i, ClearsDenominator D (chain.basis i x)) ∧
        (∀ i, |chain.basis i x| ≤ (2 : ℚ) ^ (j * unsignedBits (2 * K))) := by
  induction harchive with
  | start =>
    have h₁ : RationalWordFits 2 (1 : ℚ) := by unfold RationalWordFits; decide
    have hw₂ : 2 ≤ w := by simpa [prefixFeatureRegisterWidth] using hw
    obtain ⟨hu, he⟩ := BinaryFraction.encodeRat_spec (h₁.mono hw₂)
    have hget {X : Type} (f : Fin 1 → X) (i : Fin 1) : (Vector.ofFn f).get i = f i :=
      Vector.getElem_ofFn i.isLt
    refine ⟨?_, by simp [BinaryPrefixArchive.evaluate], 1, by decide, by simp, ?_, ?_⟩
    · intro i
      simpa only [BinaryPrefixArchive.evaluate, PrefixChain.basis, PrefixChain.features, hget] using And.intro hu he
    · intro i
      simpa only [PrefixChain.basis, PrefixChain.features, hget] using ClearsDenominator.one 1
    · intro i
      simp [PrefixChain.basis, PrefixChain.features, hget]
  | @extend j r k earlierArchive earlier B keep henc hB ih =>
    cases h with
    | @extend _ _ _ _ _ E hprevBound hk hE hcap hclear hmag =>
      let J := unsignedBits (2 * K)
      have hr := PrefixMapBounds.rank_le hprevBound hK
      have hjw : prefixFeatureRegisterWidth j K p ≤ w := by
        unfold prefixFeatureRegisterWidth at hw ⊢
        rw [Nat.succ_mul] at hw
        omega
      let prev := earlierArchive.evaluate (fun l => x l.castSucc)
      obtain ⟨hprev, hprevGate, D, hD, hDc, hprClear, hprMag⟩ := ih hprevBound (fun l => x l.castSucc) hjw
      let A₀ : Matrix (Fin 1) (Fin (2 * r)) ℚ := fun _ i => rationalCandidate earlier i x
      let B₀ : Matrix (Fin (2 * r)) (Fin k) ℚ := fun i u => keep (rationalExtensionIndex r i) u
      let A : BinaryMatrix 1 (2 * r) w := fun _ i => binaryCandidateFrom prev.value x i
      have hA₀ (i : Fin (2 * r)) : (A 0 i).Valid ∧ (A 0 i).interpret = A₀ 0 i :=
        binaryCandidateFrom_spec earlier prev.value x (fun i => (hprev i).1) (fun i => (hprev i).2) i
      have hA : A.Represents A₀ := ⟨fun _ i => (hA₀ i).1, fun _ i => (hA₀ i).2⟩
      have hAc (a : Fin 1) (i : Fin (2 * r)) : ClearsDenominator D (A₀ a i) := by
        unfold A₀ rationalCandidate
        let q := rationalExtensionIndex r i
        have hc := hprClear q.1
        have hneg := hc.neg
        change ClearsDenominator D (earlier.basis q.1 _ * if q.2 then rationalBit (x (Fin.last j)) else 1)
        cases hq : q.2 <;> cases hx : x (Fin.last j) <;>
          simp_all [rationalBit]
      have hAm (a : Fin 1) (i : Fin (2 * r)) : |A₀ a i| ≤ (2 : ℚ) ^ (j * J) := by
        unfold A₀ rationalCandidate
        let q := rationalExtensionIndex r i
        have hc := hprMag q.1
        change |earlier.basis q.1 _ * if q.2 then rationalBit (x (Fin.last j)) else 1| ≤ _
        cases hq : q.2 <;> cases hx : x (Fin.last j) <;>
          simpa [hq, hx, rationalBit] using hc
      have hJ : unsignedBits (2 * r) ≤ J := unsignedBits_mono (Nat.mul_le_mul_left _ hr)
      have hwidth : matrixEntryRegisterWidth (2 * r) (j * p) p (j * J) 0 ≤ w := by
        have hwidth' : (j + 1) * (p + J) + 2 ≤ w := hw
        rw [Nat.succ_mul, Nat.mul_add] at hwidth'
        unfold matrixEntryRegisterWidth
        omega
      let product := binaryMatrixMultiply A B
      obtain ⟨hP, hPg⟩ := binaryMatrixMultiply_spec A B A₀ B₀ hA hB hD hE hDc hcap hAc
        (fun i l => hclear (rationalExtensionIndex r i) l) hAm
        (fun i l => by simpa only [pow_zero] using hmag (rationalExtensionIndex r i) l) hwidth
      have hmul (i : Fin k) : (A₀ * B₀) 0 i = (earlier.extend keep).basis i x := by
        have he : (fun z a => B₀ ((rationalExtensionIndex r).symm z) a) = keep := by
          funext z a
          simp [B₀]
        have hl := rationalExtend_basis earlier B₀ x i
        rw [he] at hl
        simpa only [Matrix.mul_apply, A₀] using hl.symm
      have hout (i : Fin k) : ((earlierArchive.extend B).evaluate x).value.get i = product.value 0 i := by
        have hget (f : Fin k → BinaryFraction w) : (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt
        simp only [BinaryPrefixArchive.evaluate, hget, product, A, prev]
      refine ⟨fun i => ⟨hout i ▸ hP.1 0 i, (congrArg BinaryFraction.interpret (hout i)).trans
        ((hP.2 0 i).trans (hmul i))⟩, ?_, D * E, mul_pos hD hE, ?_, ?_, ?_⟩
      · change prev.gates + 2 * r + product.gates ≤ (j + 1) * prefixFeatureLevelGateBound K w
        have hg : product.gates ≤ K * ((8 * K + 1) * registerInstructionGateBound w) := by
          refine hPg.trans ?_
          rw [one_mul]
          have hn : 4 * (2 * r) + 1 ≤ 8 * K + 1 := by omega
          exact Nat.mul_le_mul hk (Nat.mul_le_mul_right _ hn)
        have hprevGate' : prev.gates ≤ j * prefixFeatureLevelGateBound K w := hprevGate
        calc
          _ ≤ j * prefixFeatureLevelGateBound K w + 2 * K +
              K * ((8 * K + 1) * registerInstructionGateBound w) :=
            Nat.add_le_add (Nat.add_le_add hprevGate' (Nat.mul_le_mul_left 2 hr)) hg
          _ = _ := by unfold prefixFeatureLevelGateBound; ring
      · rw [Nat.succ_mul, pow_add]
        exact mul_le_mul hDc hcap hE.le (by positivity)
      · intro i
        rw [← hmul, Matrix.mul_apply]
        exact ClearsDenominator.sum _ _ (fun a => (hAc 0 a).mul (hclear _ _))
      · intro i
        rw [← hmul, Matrix.mul_apply]
        have hd : ((2 * r : ℕ) : ℚ) ≤ (2 : ℚ) ^ J := by
          exact_mod_cast (show 2 * r ≤ 2 ^ J from
            (Nat.mul_le_mul_left 2 hr).trans (unsignedBits_spec (2 * K)).le)
        rw [show (j + 1) * unsignedBits (2 * K) = j * J + J from Nat.succ_mul j J, pow_add]
        calc
          _ ≤ ∑ a : Fin (2 * r), |A₀ 0 a * B₀ a i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _a : Fin (2 * r), (2 : ℚ) ^ (j * J) := by
            apply Finset.sum_le_sum
            intro a _
            rw [abs_mul, ← mul_one ((2 : ℚ) ^ (j * J))]
            exact mul_le_mul (hAm 0 a) (hmag (rationalExtensionIndex r a) i) (abs_nonneg _) (by positivity)
          _ = ((2 * r : ℕ) : ℚ) * (2 : ℚ) ^ (j * J) := by simp
          _ ≤ _ := by rw [mul_comm ((2 * r : ℕ) : ℚ)]; exact mul_le_mul_of_nonneg_left hd (by positivity)

theorem BinaryPrefixArchive.encode_spec {K p j r w : ℕ} {chain : PrefixChain j r}
    (h : PrefixMapBounds K p chain) (hw : prefixFeatureRegisterWidth j K p ≤ w) :
    (BinaryPrefixArchive.encode w chain).Encodes chain := by
  induction h with
  | start => exact .start
  | @extend j r k earlier keep E h hk hE hcap hclear hmag ih =>
    have hwj : prefixFeatureRegisterWidth j K p ≤ w := by
      unfold prefixFeatureRegisterWidth at hw ⊢
      rw [Nat.succ_mul] at hw
      omega
    have hp : p + 1 ≤ w := by unfold prefixFeatureRegisterWidth at hw; rw [Nat.succ_mul] at hw; omega
    refine .extend (ih hwj) (BinaryMatrix.encode_spec _ (fun i l => ?_))
    have hc := rationalEncodingBound_of_common_den hE hcap (hclear (rationalExtensionIndex r i) l) (b := 0)
      (by simpa only [pow_zero] using hmag (rationalExtensionIndex r i) l)
    exact hc.wordFits_of_le hp (by simpa only [Nat.add_zero] using hp)

theorem binaryPrefixFeatures_spec {K p j r w : ℕ} {chain : PrefixChain j r}
    (h : PrefixMapBounds K p chain) (hK : 0 < K) (x : Cube (Fin j))
    (hw : prefixFeatureRegisterWidth j K p ≤ w) :
    let out := binaryPrefixFeatures w chain x
    (∀ i, (out.value.get i).Valid ∧ (out.value.get i).interpret = chain.basis i x) ∧
      out.gates ≤ j * prefixFeatureLevelGateBound K w ∧
      ∃ D : ℤ, 0 < D ∧ D ≤ (2 : ℤ) ^ (j * p) ∧
        (∀ i, ClearsDenominator D (chain.basis i x)) ∧
        (∀ i, |chain.basis i x| ≤ (2 : ℚ) ^ (j * unsignedBits (2 * K))) :=
  BinaryPrefixArchive.evaluate_spec (BinaryPrefixArchive.encode_spec h hw) h hK x hw

theorem rationalRetainedColumns_abs_le_one {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (K : ℕ) :
    ∀ i j, |rationalRetainedColumns A K i j| ≤ 1 := by
  intro i j
  unfold rationalRetainedColumns
  split
  · dsimp only
    split <;> norm_num
  · rw [rationalDiagonalizeEager_eq]
    exact rationalOrthogonal_entry_bound (rationalJacobi_spec A _ _ _).1 _ _

theorem sampleRationalPrefix_mapBounds {n K m b : ℕ} (hK : 0 < K)
    (order : Equiv.Perm (Fin n)) (g : Cube (Fin n) → ℚ) (j : ℕ) (hj : j ≤ n)
    (z : PrefixTape n m b j) :
    PrefixMapBounds K (jacobiDenominatorBits (2 * K) K) (sampleRationalPrefix n K m b order g j hj z) := by
  induction j with
  | zero => exact .start
  | succ j ih =>
    let p := sampleRationalPrefix n K m b order g j (by omega) z.1
    let A := rationalStageCovariance order hj g p z.2
    obtain ⟨D, hD, hc, he⟩ := rationalRetainedColumns_common_den A K
    have hdim : 2 * retainedDimension K j ≤ 2 * K := Nat.mul_le_mul_left _ (retainedDimension_bound hK j)
    have hcap := hc.trans ((retainedColumnDenBound_polynomial _ _).trans
      (pow_le_pow_right₀ (by decide) (jacobiDenominatorBits_mono hdim le_rfl)))
    change PrefixMapBounds K (jacobiDenominatorBits (2 * K) K) (rationalRetainedBasis p A K)
    refine .extend (ih (by omega) z.1) (Nat.min_le_right _ _) hD hcap ?_ ?_
    · intro i l
      rw [materializeMatrix_eq]
      exact he _ _
    · intro i l
      rw [materializeMatrix_eq]
      exact rationalRetainedColumns_abs_le_one A K _ _

theorem binarySampleRationalPrefixFeatures_polynomial {n K m b w : ℕ} (hK : 0 < K)
    (order : Equiv.Perm (Fin n)) (g : Cube (Fin n) → ℚ) (j : ℕ) (hj : j ≤ n)
    (z : PrefixTape n m b j) (x : Cube (Fin j))
    (hw : prefixFeatureRegisterWidth j K (jacobiDenominatorBits (2 * K) K) ≤ w) :
    let chain := sampleRationalPrefix n K m b order g j hj z
    let out := binaryPrefixFeatures w chain x
    (∀ i, (out.value.get i).Valid ∧ (out.value.get i).interpret = chain.basis i x) ∧
      out.gates ≤ j * prefixFeatureLevelGateBound K w :=
  let spec := binaryPrefixFeatures_spec (sampleRationalPrefix_mapBounds hK order g j hj z) hK x hw
  ⟨spec.1, spec.2.1⟩

end LeanPapers.LowRankCuts
