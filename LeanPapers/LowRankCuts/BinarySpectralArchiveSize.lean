import LeanPapers.LowRankCuts.BinarySpectralPolynomial

/-! Scalar payload sizes of the stored prefix matrices. -/

namespace LeanPapers.LowRankCuts

def BinaryPrefixArchive.fractionCount {w : ℕ} : {j r : ℕ} → BinaryPrefixArchive w j r → ℕ
  | _, _, .start => 0
  | _, _, .extend (r := r) (k := k) earlier _ => earlier.fractionCount + (2 * r) * k

def BinaryPrefixArchive.payloadBits {j r w : ℕ} (archive : BinaryPrefixArchive w j r) : ℕ :=
  archive.fractionCount * (2 * w + 1)

theorem BinaryPrefixArchive.payloadBits_le {j r w K p : ℕ} {archive : BinaryPrefixArchive w j r}
    {chain : PrefixChain j r} (ha : archive.Encodes chain) (hchain : PrefixMapBounds K p chain)
    (hK : 0 < K) : archive.payloadBits ≤ (j * ((2 * K) * K)) * (2 * w + 1) := by
  unfold BinaryPrefixArchive.payloadBits
  apply Nat.mul_le_mul_right
  induction ha with
  | start => simp [BinaryPrefixArchive.fractionCount]
  | @extend j r k earlierArchive earlier b keep he hb ih =>
    cases hchain with
    | @extend _ _ _ _ _ E hprev hk hE hcap hclear hmag =>
      have hr := hprev.rank_le hK
      have h := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hr) hk
      exact (Nat.add_le_add (ih hprev) h).trans_eq (Nat.succ_mul j _).symm

theorem binarySampledPrefix_payloadBits_le {n K m b w U : ℕ} (order : Equiv.Perm (Fin n))
    (g : Cube (Fin n) → BinaryWork (BinaryFraction w)) (g₀ : Cube (Fin n) → ℚ)
    (hG : ∀ x, (g x).value.Valid ∧ (g x).value.interpret = g₀ x)
    (hg : ∀ x, |g₀ x| ≤ 1) (hK : 0 < K) (hm : 0 < m) (hgates : ∀ x, (g x).gates ≤ U)
    {E : ℤ} (hE : 0 < E) {u : ℕ} (hcap : E ≤ (2 : ℤ) ^ u)
    (hclear : ∀ x, ClearsDenominator E (g₀ x)) (hw : binaryPrefixSweepWidth n K u m ≤ w)
    (j : ℕ) (hj : j ≤ n) (z : PrefixTape n m b j)
    (archive : BinaryPrefixArchive w j (retainedDimension K j))
    (hout : (binarySampledPrefix (K := K) order g j hj z).value = some archive) :
    archive.payloadBits ≤ (j * ((2 * K) * K)) * (2 * w + 1) := by
  obtain ⟨out, hv, ha, _⟩ := binarySampledPrefix_polynomial order g g₀ hG hg hK hm hgates hE
    hcap hclear hw j hj z
  have he := Option.some.inj (hv.symm.trans hout)
  exact he ▸ BinaryPrefixArchive.payloadBits_le ha (sampleRationalPrefix_mapBounds hK order g₀ j hj z) hK

end LeanPapers.LowRankCuts
