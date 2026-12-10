import LeanPapers.LowRankCuts.BinaryBoostSelection
import LeanPapers.LowRankCuts.WeakTrialValidation

/-! Binary first-passing validation of a list of weak score programs. -/

namespace LeanPapers.LowRankCuts

abbrev BinaryWeakModel (Ω : Type*) (w : ℕ) := Ω → BinaryWork (BinaryFraction w)

def BinaryWeakModel.erase {Ω : Type*} {w : ℕ} (h : BinaryWeakModel Ω w) : Ω → ℚ :=
  fun x => (h x).value.interpret

def binaryWeakTrialTest {Ω : Type*} {w : ℕ} (g h : BinaryWeakModel Ω w) (threshold : BinaryFraction w)
    (m b : ℕ) (pool : Samples (Samples Ω m) b) : BinaryWork Bool :=
  let estimate := binaryMedianOfSampledWork w (fun x => binaryProductWork (g x) (h x)) m b pool
  let compare := binaryFractionLt estimate.value threshold
  ⟨!compare.value, estimate.gates + compare.gates + 1⟩

def binaryWeakTrialTestGateBound (w m b U V : ℕ) : ℕ :=
  binaryMedianSampledWorkGateBound w m b (U + V + registerOperationGateBound w) +
    binaryComparisonGateBound w + 1

theorem binaryWeakTrialTest_spec {Ω : Type*} {w U V m b p : ℕ} (g h : BinaryWeakModel Ω w)
    (hg : ∀ x, (g x).value.Valid ∧ (g x).gates ≤ U) (hh : ∀ x, (h x).value.Valid ∧ (h x).gates ≤ V)
    (threshold : BinaryFraction w) (ht : threshold.Valid)
    (pool : Samples (Samples Ω m) b) (hm : 0 < m)
    {D : ℤ} (hD : 0 < D) (hcap : D ≤ (2 : ℤ) ^ p)
    (hprod : ∀ x, ClearsDenominator D (g.erase x * h.erase x))
    (hmag : ∀ x, |g.erase x * h.erase x| ≤ 1)
    (hw : p + unsignedBits m + 1 ≤ w) :
    (binaryWeakTrialTest g h threshold m b pool).value =
      decide (threshold.interpret ≤ rationalTrialEstimate g.erase h.erase m b pool) ∧
      (binaryWeakTrialTest g h threshold m b pool).gates ≤ binaryWeakTrialTestGateBound w m b U V := by
  let product (x : Ω) := binaryProductWork (g x) (h x)
  let f₀ (x : Ω) := g.erase x * h.erase x
  have hs (x : Ω) : (product x).value.Valid ∧ (product x).value.interpret = f₀ x ∧
      (product x).gates ≤ U + V + registerOperationGateBound w := by
    have hf : RationalWordFits w (f₀ x) := by
      have h := rationalEncodingBound_of_common_den hD hcap (hprod x) (b := 0)
        (by simpa only [pow_zero] using hmag x)
      exact h.wordFits_of_le (by omega) (by omega)
    obtain ⟨hv, he, hg'⟩ := binaryProductWork_spec (g x) (h x) (hg x).1 (hh x).1 hf
    exact ⟨hv, he, hg'.trans (Nat.add_le_add_right (Nat.add_le_add (hg x).2 (hh x).2) _)⟩
  let estimate := binaryMedianOfSampledWork w product m b pool
  obtain ⟨hv, he, hc⟩ := binaryMedianOfSampledWork_spec w product f₀ (fun x => (hs x).1) (fun x => (hs x).2.1)
    hm b pool hD hcap hprod (e := 0) (fun x => by simpa only [pow_zero] using hmag x)
    (by simpa only [Nat.add_zero] using hw) _ (fun x => (hs x).2.2)
  obtain ⟨hcmp, hcg⟩ := binaryFractionLt_spec estimate.value threshold hv ht
  have he' : estimate.value.interpret = rationalTrialEstimate g.erase h.erase m b pool := he
  rw [he'] at hcmp
  refine ⟨?_, ?_⟩
  · apply Bool.eq_iff_iff.mpr
    change (!(binaryFractionLt estimate.value threshold).value) = true ↔ _
    rw [Bool.not_eq_true', ← Bool.not_eq_true, hcmp, not_lt, decide_eq_true_iff]
  · exact Nat.add_le_add_right (Nat.add_le_add hc (show _ ≤ binaryComparisonGateBound w from hcg.le)) _

def binaryWeakValidate {Ω : Type*} {w : ℕ} (g : BinaryWeakModel Ω w) (models : List (BinaryWeakModel Ω w))
    (threshold : BinaryFraction w) (m b : ℕ) (pool : Samples (Samples Ω m) b) :
    BinaryWork (BinaryWeakModel Ω w) :=
  let pick := binaryFirstPassing (fun h => binaryWeakTrialTest g h threshold m b pool) models
  ⟨pick.value.getD (fun _ => ⟨binaryFractionZero w, 0⟩), pick.gates⟩

theorem binaryWeakValidate_spec {Ω : Type*} {w U V m b p : ℕ} (g : BinaryWeakModel Ω w)
    (hg : ∀ x, (g x).value.Valid ∧ (g x).gates ≤ U) (models : List (BinaryWeakModel Ω w))
    (hh : ∀ h ∈ models, ∀ x, (h x).value.Valid ∧ (h x).gates ≤ V)
    (threshold : BinaryFraction w) (ht : threshold.Valid) (hw₀ : 0 < w)
    (pool : Samples (Samples Ω m) b) (hm : 0 < m)
    (hprod : ∀ h ∈ models, ∃ D : ℤ, 0 < D ∧ D ≤ (2 : ℤ) ^ p ∧
      ∀ x, ClearsDenominator D (g.erase x * h.erase x) ∧ |g.erase x * h.erase x| ≤ 1)
    (hw : p + unsignedBits m + 1 ≤ w) :
    let result := binaryWeakValidate g models threshold m b pool
    result.value.erase =
      ((models.map BinaryWeakModel.erase).find? (fun h =>
        decide (threshold.interpret ≤ rationalTrialEstimate g.erase h m b pool))).getD (fun _ => 0) ∧
      result.gates ≤ models.length * binaryWeakTrialTestGateBound w m b U V ∧
      ∀ x, (result.value x).value.Valid ∧ (result.value x).gates ≤ V := by
  let test (h : BinaryWeakModel Ω w) := binaryWeakTrialTest g h threshold m b pool
  let good (h : Ω → ℚ) := decide (threshold.interpret ≤ rationalTrialEstimate g.erase h m b pool)
  let pick := binaryFirstPassing test models
  have hc (h : BinaryWeakModel Ω w) (hmem : h ∈ models) :
      (test h).value = good h.erase ∧ (test h).gates ≤ binaryWeakTrialTestGateBound w m b U V := by
    obtain ⟨D, hD, hcap, hp⟩ := hprod h hmem
    exact binaryWeakTrialTest_spec g h hg (hh h hmem) threshold ht pool hm hD hcap
      (fun x => (hp x).1) (fun x => (hp x).2) hw
  obtain ⟨hv, hgates⟩ := binaryFirstPassing_spec test models _ (fun h hh => (hc h hh).2)
  have he : pick.value.map BinaryWeakModel.erase = (models.map BinaryWeakModel.erase).find? good := by
    rw [show pick.value = _ from hv, List.find?_map]
    exact congrArg (Option.map BinaryWeakModel.erase)
      (list_find?_congr_on (fun h => (test h).value) (good ∘ BinaryWeakModel.erase) models (fun h hh => (hc h hh).1))
  refine ⟨?_, hgates, ?_⟩
  · change (pick.value.getD (fun _ => ⟨binaryFractionZero w, 0⟩)).erase = _
    change _ = ((models.map BinaryWeakModel.erase).find? good).getD (fun _ => 0)
    rw [← he]
    cases hp : pick.value
    · have hz := (binaryFractionZero_spec hw₀).1
      ext x
      simp only [Option.getD_none, Option.map_none, BinaryWeakModel.erase, hz]
    · simp only [Option.getD_some, Option.map_some]
  · intro x
    change ((pick.value.getD (fun _ => ⟨binaryFractionZero w, 0⟩)) x).value.Valid ∧
      ((pick.value.getD (fun _ => ⟨binaryFractionZero w, 0⟩)) x).gates ≤ V
    cases hp : pick.value with
    | none =>
      simp only [Option.getD_none]
      exact ⟨(binaryFractionZero_spec hw₀).2, Nat.zero_le _⟩
    | some model =>
      have hmem := List.mem_of_find?_eq_some (hv.symm.trans hp)
      simpa only [Option.getD_some] using hh model hmem x

end LeanPapers.LowRankCuts
