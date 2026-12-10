import LeanPapers.LowRankCuts.BinaryMedianTrace

/-! The costed median-of-means estimator evaluates each input sample once. -/

namespace LeanPapers.LowRankCuts

theorem sampleValues_mapSamples {X Y A : Type*} (f : Y → A) (g : X → Y)
    (m : ℕ) (z : Samples X m) :
    sampleValues f m (mapSamples g m z) = sampleValues (f ∘ g) m z := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sampleValues, mapSamples, ih, Function.comp_apply]

def sampledGateCount {X B : Type*} (f : X → BinaryWork B) (m : ℕ) (z : Samples X m) : ℕ :=
  (sampleValues (fun x => (f x).gates) m z).sum

theorem sampledGateCount_le {X B : Type*} (f : X → BinaryWork B) (m : ℕ) (z : Samples X m)
    (G : ℕ) (hG : ∀ x, (f x).gates ≤ G) : sampledGateCount f m z ≤ m * G := by
  induction m with
  | zero => simp [sampledGateCount, sampleValues]
  | succ m ih =>
    change (f z.1).gates + sampledGateCount f m z.2 ≤ _
    exact (Nat.add_le_add (hG z.1) (ih z.2)).trans_eq (by rw [Nat.succ_mul, Nat.add_comm])

def binaryMedianOfSampledWork {Ω : Type*} (w : ℕ) (f : Ω → BinaryWork (BinaryFraction w))
    (m b : ℕ) (z : Samples (Samples Ω m) b) : BinaryWork (BinaryFraction w) :=
  let tape := mapSamples (mapSamples f m) b z
  let answer := binaryMedianOfMeans w BinaryWork.value m b tape
  let gates := (sampleValues (sampledGateCount id m) b tape).sum
  ⟨answer.value, gates + answer.gates⟩

def binaryMedianSampledWorkGateBound (w m b G : ℕ) : ℕ :=
  b * (m * G) + b * ((2 * m + 3) * registerInstructionGateBound w) +
    b ^ 2 * (binaryComparisonGateBound w + 1)

theorem binaryMedianOfSampledWork_spec {Ω : Type*} (w : ℕ) (f : Ω → BinaryWork (BinaryFraction w))
    (f₀ : Ω → ℚ) (hf : ∀ x, (f x).value.Valid) (he : ∀ x, (f x).value.interpret = f₀ x)
    {m : ℕ} (hm : 0 < m) (b : ℕ) (z : Samples (Samples Ω m) b)
    {D : ℤ} (hD : 0 < D) {p e : ℕ} (hcap : D ≤ (2 : ℤ) ^ p)
    (hclear : ∀ x, ClearsDenominator D (f₀ x)) (hmag : ∀ x, |f₀ x| ≤ (2 : ℚ) ^ e)
    (hw : p + (unsignedBits m + e) + 1 ≤ w) (G : ℕ) (hG : ∀ x, (f x).gates ≤ G) :
    (binaryMedianOfSampledWork w f m b z).value.Valid ∧
      (binaryMedianOfSampledWork w f m b z).value.interpret = rationalMedianOfMeans f₀ m b z ∧
      (binaryMedianOfSampledWork w f m b z).gates ≤ binaryMedianSampledWorkGateBound w m b G := by
  let tape := mapSamples (mapSamples f m) b z
  let good (x : Ω) := (f x).value
  have heng (b : ℕ) (z : Samples (Samples Ω m) b) :
      (sampleValues (sampledGateCount id m) b (mapSamples (mapSamples f m) b z)).sum ≤ b * (m * G) := by
    rw [sampleValues_mapSamples]
    let g (s : Samples Ω m) : BinaryWork Unit := ⟨(), sampledGateCount id m (mapSamples f m s)⟩
    have hgs (s : Samples Ω m) : (g s).gates ≤ m * G := by
      change sampledGateCount id m (mapSamples f m s) ≤ _
      unfold sampledGateCount
      rw [sampleValues_mapSamples]
      exact sampledGateCount_le f m s G hG
    exact sampledGateCount_le g b z _ hgs
  have hmorph (m : ℕ) (s : Samples Ω m) :
      binaryMean w BinaryWork.value m (mapSamples f m s) = binaryMean w good m s := by
    have ht (t : ℕ) (s : Samples Ω t) :
        sampleSumTrace w BinaryWork.value t (mapSamples f t s) = sampleSumTrace w good t s := by
      induction t with
      | zero => rfl
      | succ t ih => simp only [mapSamples, sampleSumTrace, ih, good]
    simp only [binaryMean, sampleMeanTrace, ht m s]
  have hvalue : binaryMedianOfMeans w BinaryWork.value m b tape = binaryMedianOfMeans w good m b z := by
    unfold binaryMedianOfMeans tape
    rw [sampleValues_mapSamples]
    have hg : binaryMean w BinaryWork.value m ∘ mapSamples f m = binaryMean w good m := funext (hmorph m)
    rw [hg]
  obtain ⟨hv, hval, hg⟩ := binaryMedianOfMeans_spec w good hf hm b z hD hcap
    (fun x => (he x).symm ▸ hclear x) (fun x => (he x).symm ▸ hmag x) hw
  have hfun : (fun x => (good x).interpret) = f₀ := funext he
  rw [hfun] at hval
  refine ⟨?_, ?_, ?_⟩
  · change (binaryMedianOfMeans w BinaryWork.value m b tape).value.Valid
    rwa [hvalue]
  · change (binaryMedianOfMeans w BinaryWork.value m b tape).value.interpret = _
    rwa [hvalue]
  · change (sampleValues (sampledGateCount id m) b tape).sum +
        (binaryMedianOfMeans w BinaryWork.value m b tape).gates ≤ _
    rw [hvalue]
    exact (Nat.add_le_add (heng b z) hg).trans_eq (by unfold binaryMedianSampledWorkGateBound; ring)

end LeanPapers.LowRankCuts
