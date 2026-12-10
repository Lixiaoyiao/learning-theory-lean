import LeanPapers.LowRankCuts.PrefixEvaluationWork

/-! Scalar work in the shared-suffix covariance sampling loops. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Matrix

def workCandidate {j d : ℕ} (p : PrefixChain j d) (i : Fin (2 * d))
    (x : Cube (Fin (j + 1))) : RationalWork ℚ :=
  let q := rationalExtensionIndex d i
  let v := workPrefixFeatures p (fun k => x k.castSucc)
  let bit := if q.2 then rationalBit (x (Fin.last j)) else 1
  ⟨v.value.get q.1 * bit, v.steps + 1⟩

theorem workCandidate_value {j d : ℕ} (p : PrefixChain j d) (i : Fin (2 * d))
    (x : Cube (Fin (j + 1))) :
    (workCandidate p i x).value = rationalCandidate p i x := by
  simp only [workCandidate, rationalCandidate, PrefixChain.basis, workPrefixFeatures_value]

def workSymmetricSuffix {X Y : Type*} (g : X × Y → RationalWork ℚ) (φ ψ : X → RationalWork ℚ)
    (z : Y × (X × X)) : RationalWork ℚ :=
  let g₁ := g (z.2.1, z.1)
  let g₂ := g (z.2.2, z.1)
  let p₁ := φ z.2.1
  let p₂ := φ z.2.2
  let q₁ := ψ z.2.1
  let q₂ := ψ z.2.2
  let product := g₁.value * g₂.value
  ⟨(product * p₁.value * q₂.value + product * q₁.value * p₂.value) / 2,
    g₁.steps + g₂.steps + p₁.steps + p₂.steps + q₁.steps + q₂.steps + 7⟩

theorem workSymmetricSuffix_value {X Y : Type*} (g : X × Y → RationalWork ℚ) (φ ψ : X → RationalWork ℚ)
    (z : Y × (X × X)) :
    (workSymmetricSuffix g φ ψ z).value =
      rationalSymmetricSuffix (fun x => (g x).value) (fun x => (φ x).value) (fun x => (ψ x).value) z :=
  rfl

theorem workSymmetricSuffix_steps_le {X Y : Type*} (g : X × Y → RationalWork ℚ) (φ ψ : X → RationalWork ℚ)
    (z : Y × (X × X)) (Cg Cφ : ℕ) (hg : ∀ x, (g x).steps ≤ Cg)
    (hφ : ∀ x, (φ x).steps ≤ Cφ) (hψ : ∀ x, (ψ x).steps ≤ Cφ) :
    (workSymmetricSuffix g φ ψ z).steps ≤ 2 * Cg + 4 * Cφ + 7 := by
  dsimp only [workSymmetricSuffix]
  have h₁ := hg (z.2.1, z.1)
  have h₂ := hg (z.2.2, z.1)
  have h₃ := hφ z.2.1
  have h₄ := hφ z.2.2
  have h₅ := hψ z.2.1
  have h₆ := hψ z.2.2
  omega

def workStageCovariance {n j d m b : ℕ} (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → RationalWork ℚ) (p : PrefixChain j d) (pool : CutPool n (j + 1) m b) :
    RationalWork (Matrix (Fin (2 * d)) (Fin (2 * d)) ℚ) :=
  let e := cutView order (j + 1) hj
  let cells := Vector.ofFn fun i => Vector.ofFn fun k =>
    workMedianOfMeans (workSymmetricSuffix (g ∘ e) (workCandidate p i) (workCandidate p k)) m b pool
  ⟨fun i k => ((cells.get i).get k).value, ∑ i, ∑ k, ((cells.get i).get k).steps⟩

theorem workStageCovariance_spec {n j d m b : ℕ} (order : Equiv.Perm (Fin n)) (hj : j < n)
    (g : Cube (Fin n) → RationalWork ℚ) (p : PrefixChain j d) (pool : CutPool n (j + 1) m b)
    (Cg Cp : ℕ) (hg : ∀ x, (g x).steps ≤ Cg) (hp : ∀ x, (workPrefixFeatures p x).steps ≤ Cp) :
    (workStageCovariance order hj g p pool).value =
      rationalStageCovariance order hj (fun x => (g x).value) p pool ∧
      (workStageCovariance order hj g p pool).steps ≤
        (2 * d) ^ 2 * (b * (m * (2 * Cg + 4 * (Cp + 1) + 8) + 1) + b ^ 2) := by
  let e := cutView order (j + 1) hj
  let C := 2 * Cg + 4 * (Cp + 1) + 7
  let f (i k : Fin (2 * d)) := workSymmetricSuffix (g ∘ e) (workCandidate p i) (workCandidate p k)
  have hc (i : Fin (2 * d)) (x : Cube (Fin (j + 1))) : (workCandidate p i x).steps ≤ Cp + 1 :=
    Nat.add_le_add_right (hp (fun k => x k.castSucc)) 1
  have hs (i k : Fin (2 * d)) (z : CutSample n (j + 1)) : (f i k z).steps ≤ C :=
    workSymmetricSuffix_steps_le _ _ _ _ Cg (Cp + 1) (fun x => hg (e x)) (hc i) (hc k)
  have hh (i k : Fin (2 * d)) := workMedianOfMeans_spec (f i k) m b pool C (hs i k)
  have hv {k : ℕ} {X : Type} (h : Fin k → X) (i : Fin k) :
      (Vector.ofFn h).get i = h i := Vector.getElem_ofFn i.isLt
  constructor
  · ext i k
    change (((Vector.ofFn fun i => Vector.ofFn fun k =>
      workMedianOfMeans (f i k) m b pool).get i).get k).value = _
    rw [hv, hv, (hh i k).1]
    unfold rationalStageCovariance
    congr 1
    funext z
    simp only [f, workSymmetricSuffix_value, workCandidate_value, Function.comp_def, e]
  · simp only [workStageCovariance, hv]
    change (∑ i : Fin (2 * d), ∑ k : Fin (2 * d), (workMedianOfMeans (f i k) m b pool).steps) ≤ _
    calc
      _ ≤ ∑ _i : Fin (2 * d), ∑ _k : Fin (2 * d), (b * (m * (C + 1) + 1) + b ^ 2) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro k _
        exact (hh i k).2
      _ = _ := by simp [C]; ring

end LeanPapers.LowRankCuts
