import LeanPapers.LowRankCuts.RealSpectralLearner

/-! Query locality for the exact spectral learner's sampled prefix stage. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix

noncomputable section

def poolDraws {Ω : Type*} (m b : ℕ) (z : Samples (Samples Ω m) b) : List Ω :=
  (sampleValues (sampleValues id m) b z).flatten

theorem poolDraws_length {Ω : Type*} (m b : ℕ) (z : Samples (Samples Ω m) b) :
    (poolDraws m b z).length = b * m := by
  induction b with
  | zero => simp [poolDraws, sampleValues]
  | succ b ih =>
    change (sampleValues id m z.1 ++ poolDraws m b z.2).length = _
    rw [List.length_append, sampleValues_length, ih, Nat.succ_mul, Nat.add_comm]

theorem sampleValues_congr_on {X Y : Type*} (f g : X → Y) (n : ℕ) (z : Samples X n)
    (h : ∀ x ∈ sampleValues id n z, f x = g x) :
    sampleValues f n z = sampleValues g n z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f z.1 :: sampleValues f n z.2 = g z.1 :: sampleValues g n z.2
    have hz : f z.1 = g z.1 := h z.1 List.mem_cons_self
    rw [hz]
    congr 1
    exact ih z.2 (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem medianOfMeans_congr_on {X : Type*} (f g : X → ℝ) (m b : ℕ) (z : Samples (Samples X m) b)
    (h : ∀ x ∈ poolDraws m b z, f x = g x) : medianOfMeans f m b z = medianOfMeans g m b z := by
  unfold medianOfMeans
  apply congrArg (median 0)
  apply sampleValues_congr_on
  intro w hw
  have hw' : sampleValues id m w ∈ sampleValues (sampleValues id m) b z := by
    have hmap : (sampleValues id b z).map (sampleValues id m) = sampleValues (sampleValues id m) b z := by
      clear h hw w
      induction b with
      | zero => rfl
      | succ b ih =>
        change sampleValues id m z.1 :: (sampleValues id b z.2).map (sampleValues id m) =
          sampleValues id m z.1 :: sampleValues (sampleValues id m) b z.2
        rw [ih]
    rw [← hmap]
    exact List.mem_map_of_mem hw
  unfold sampleMean
  rw [sampleSum_congr_on _ _ _ _ (fun x hx => h x (List.mem_flatten.mpr ⟨_, hw', hx⟩))]

def covarianceQueryPoints {n j m b : ℕ} (order : Equiv.Perm (Fin n)) (hj : j ≤ n)
    (z : CutPool n j m b) : List (Cube (Fin n)) :=
  (poolDraws m b z).flatMap fun t =>
    [cutView order j hj (t.2.1, t.1), cutView order j hj (t.2.2, t.1)]

theorem covarianceQueryPoints_length {n j m b : ℕ} (order : Equiv.Perm (Fin n)) (hj : j ≤ n)
    (z : CutPool n j m b) : (covarianceQueryPoints order hj z).length = (b * m) * 2 := by
  unfold covarianceQueryPoints
  rw [← poolDraws_length m b z]
  generalize poolDraws m b z = inputs
  induction inputs with
  | nil => simp
  | cons v tail ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
    omega

theorem stageCovariance_congr_on {n j d m b : ℕ} (order : Equiv.Perm (Fin n)) (hj : j < n)
    {g h : Cube (Fin n) → ℝ} (φ : Fin d → Cube (Fin j) → ℝ)
    (z : CutPool n (j + 1) m b)
    (hquery : ∀ x ∈ covarianceQueryPoints order hj z, g x = h x) :
    stageCovariance order hj g φ z = stageCovariance order hj h φ z := by
  ext i k
  unfold stageCovariance covarianceMedian
  apply medianOfMeans_congr_on
  intro t ht
  have h₁ := hquery (cutView order (j + 1) hj (t.2.1, t.1))
    (List.mem_flatMap.mpr ⟨t, ht, by simp⟩)
  have h₂ := hquery (cutView order (j + 1) hj (t.2.2, t.1))
    (List.mem_flatMap.mpr ⟨t, ht, by simp⟩)
  simp only [symmetricSharedSuffix, sharedSuffixSample, Function.comp_apply, h₁, h₂]

def prefixQueryPoints {n m b : ℕ} (order : Equiv.Perm (Fin n)) :
    (j : ℕ) → j ≤ n → PrefixTape n m b j → List (Cube (Fin n))
  | 0, _, _ => []
  | j + 1, hj, z => prefixQueryPoints order j (by omega) z.1 ++ covarianceQueryPoints order hj z.2

theorem prefixQueryPoints_length {n m b : ℕ} (order : Equiv.Perm (Fin n))
    (j : ℕ) (hj : j ≤ n) (z : PrefixTape n m b j) :
    (prefixQueryPoints order j hj z).length = j * ((b * m) * 2) := by
  induction j with
  | zero => simp [prefixQueryPoints]
  | succ j ih =>
    change (prefixQueryPoints order j (by omega) z.1 ++ covarianceQueryPoints order hj z.2).length = _
    rw [List.length_append, covarianceQueryPoints_length, ih, Nat.succ_mul]

theorem samplePrefix_basis_congr_on {n K m b : ℕ} (order : Equiv.Perm (Fin n))
    {g h : Cube (Fin n) → ℝ} (j : ℕ) (hj : j ≤ n) (z : PrefixTape n m b j)
    (hquery : ∀ x ∈ prefixQueryPoints order j hj z, g x = h x) :
    (samplePrefix n K m b order g j hj z).basis = (samplePrefix n K m b order h j hj z).basis := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hjs : j < n := by omega
    let s := samplePrefix n K m b order g j (by omega) z.1
    let s' := samplePrefix n K m b order h j (by omega) z.1
    have hp : s.basis = s'.basis := ih (by omega) z.1 (fun x hx =>
      hquery x (List.mem_append_left _ hx))
    have he : stageCovariance order hjs g s.basis z.2 = stageCovariance order hjs h s'.basis z.2 := by
      rw [← hp]
      exact stageCovariance_congr_on order hjs s.basis z.2 (fun x hx => hquery x (List.mem_append_right _ hx))
    have hlemma {φ ψ : Fin (retainedDimension K j) → Cube (Fin j) → ℝ}
        {A B : Matrix (Fin (2 * retainedDimension K j)) (Fin (2 * retainedDimension K j)) ℝ}
        (hA : A.IsHermitian) (hB : B.IsHermitian) (hφ : φ = ψ) (hAB : A = B) :
        spectralRetain (K := K) (candidateBasis φ) hA = spectralRetain (K := K) (candidateBasis ψ) hB := by
      subst ψ
      subst B
      rfl
    exact hlemma (stageCovariance_hermitian order hjs g s.basis z.2)
      (stageCovariance_hermitian order hjs h s'.basis z.2) hp he

end

end LeanPapers.LowRankCuts

