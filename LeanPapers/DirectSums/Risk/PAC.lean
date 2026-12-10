import LeanPapers.DirectSums.Risk.Bayes

/-! Finite discrete realizable, agnostic, and uniform deviation curves. -/

open scoped BigOperators
open Set

noncomputable section

namespace LeanPapers.DirectSums.Risk

abbrev LabeledSample (X Y : Type*) (n : ℕ) := Fin n → X × Y
abbrev Learner (X Y : Type*) (n : ℕ) := LabeledSample X Y n → X → Y

section PAC

variable {X Y : Type*} [Fintype X] [Fintype Y]

def populationLoss (p : Law (X × Y)) (h : X → Y) : ℝ :=
  p.expect fun xy => error (h xy.1) xy.2

def empiricalLoss {n : ℕ} (s : LabeledSample X Y n) (h : X → Y) : ℝ :=
  (∑ i, error (h (s i).1) (s i).2) / (n : ℝ)

def expectedLoss {n : ℕ} (p : Law (X × Y)) (A : Learner X Y n) : ℝ :=
  (Law.pi (fun _ : Fin n => p)).expect fun s => populationLoss p (A s)

def graphLaw (p : Law X) (h : X → Y) : Law (X × Y) := p.map (fun x => (x, h x))

def realizableLoss {n : ℕ} (p : Law X) (h : X → Y) (A : Learner X Y n) : ℝ :=
  expectedLoss (graphLaw p h) A

theorem realizableLoss_eq {n : ℕ} (p : Law X) (h : X → Y) (A : Learner X Y n) :
    realizableLoss p h A =
      (Law.pi (fun _ : Fin n => p)).expect fun s =>
        p.expect fun x => error (A (fun i => (s i, h (s i))) x) (h x) := by
  unfold realizableLoss expectedLoss graphLaw populationLoss
  rw [← Law.map_pi]
  simp [Function.comp_def]

def distributionFreeRealizableRisk (H : Set (X → Y)) (n : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ A : Learner X Y n, ∀ (p : Law X) (h : X → Y), h ∈ H →
    realizableLoss p h A ≤ v}

def fixedMarginalDeterministicRisk (H : Set (X → Y)) (p : Law X) (n : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ A : Learner X Y n, ∀ (h : X → Y), h ∈ H → realizableLoss p h A ≤ v}

def agnosticExcess {n : ℕ} (H : Set (X → Y)) (p : Law (X × Y)) (A : Learner X Y n) : ℝ :=
  expectedLoss p A - sInf (populationLoss p '' H)

def agnosticRisk (H : Set (X → Y)) (n : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ A : Learner X Y n, ∀ p : Law (X × Y), agnosticExcess H p A ≤ v}

def uniformDeviation (H : Set (X → Y)) (n : ℕ) : ℝ :=
  sSup (range fun p : Law (X × Y) => (Law.pi (fun _ : Fin n => p)).expect fun s =>
    sSup ((fun h => |empiricalLoss s h - populationLoss p h|) '' H))

/-- Realizable fixed-input-law PAC experiment, with a transcript and an independent test input. -/
def realizableExperiment (p : Law X) (n : ℕ) :
    Experiment (X → Y) (LabeledSample X Y n × X) Y :=
  fun h =>
    let row := graphLaw p h
    ((Law.pi (fun _ : Fin n => row)).prod row).map (fun z => ((z.1, z.2.1), z.2.2))

def fixedMarginalRandomizedRisk (H : Set (X → Y)) (p : Law X) (n : ℕ) : ℝ :=
  minimaxRisk (fun h : H => realizableExperiment p n h.1)

/-- One sample identifies the label at every future input if any label agreement forces
equality of concepts. This is the exceptional zero-risk case in Section 2. -/
theorem distributionFreeRealizableRisk_eq_zero_of_identifiable [Nonempty X] [Nonempty Y]
    (H : Set (X → Y)) (hH : H.Nonempty) (n : ℕ)
    (hid : ∀ {f g : X → Y}, f ∈ H → g ∈ H → ∀ x, f x = g x → f = g) :
    distributionFreeRealizableRisk H (n + 1) = 0 := by
  classical
  unfold distributionFreeRealizableRisk
  let A : Learner X Y (n + 1) := fun s =>
    if h : ∃ g ∈ H, g (s 0).1 = (s 0).2 then h.choose else fun _ => Classical.choice ‹Nonempty Y›
  have hA : ∀ p : Law X, ∀ g : X → Y, g ∈ H → realizableLoss p g A = 0 := by
    intro p g hg
    rw [realizableLoss_eq]
    have htest (s : Fin (n + 1) → X) : A (fun i => (s i, g (s i))) = g := by
      unfold A
      split
      · rename_i h
        exact hid h.choose_spec.1 hg (s 0) h.choose_spec.2
      · rename_i h
        exact (h ⟨g, hg, rfl⟩).elim
    simp [htest, error]
  obtain ⟨g, hg⟩ := hH
  have hn : {v : ℝ | ∃ A : Learner X Y (n + 1), ∀ (p : Law X) (h : X → Y), h ∈ H →
      realizableLoss p h A ≤ v}.Nonempty := ⟨0, A, fun p g hg => (hA p g hg).le⟩
  have hb (v : ℝ) : (∃ A : Learner X Y (n + 1), ∀ (p : Law X) (h : X → Y), h ∈ H →
      realizableLoss p h A ≤ v) → 0 ≤ v := by
    rintro ⟨B, hB⟩
    let p := Law.point (Classical.choice ‹Nonempty X›)
    refine le_trans ?_ (hB p g hg)
    rw [realizableLoss_eq]
    exact (Law.pi (fun _ : Fin (n + 1) => p)).expect_nonneg _ fun s =>
      p.expect_nonneg _ fun x => error_nonneg _ _
  exact le_antisymm (csInf_le ⟨0, hb⟩ ⟨A, fun p g hg => (hA p g hg).le⟩) (le_csInf hn hb)

end PAC

section Product

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {X Y : ι → Type*}
  [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

def marginal {A : ι → Type*} [∀ i, Fintype (A i)] (p : Law (∀ i, A i)) (i : ι) : Law (A i) :=
  p.map (fun x => x i)

def coordinateLearner {n : ℕ} (A : ∀ i, Learner (X i) (Y i) n) :
    Learner (∀ i, X i) (∀ i, Y i) n :=
  fun s x i => A i (fun j => ((s j).1 i, (s j).2 i)) (x i)

/-- The distribution-free upper-bound step in Section 2 on finite spaces. The training
rows are i.i.d. and the joint law of inputs within one row is arbitrary. -/
theorem coordinateLearner_realizableLoss_le {n : ℕ}
    (p : Law (∀ i, X i)) (h : ∀ i, X i → Y i) (A : ∀ i, Learner (X i) (Y i) n) :
    realizableLoss p (fun x i => h i (x i)) (coordinateLearner A) ≤
      ∑ i, realizableLoss (marginal p i) (h i) (A i) := by
  classical
  simp only [realizableLoss_eq]
  refine ((Law.pi (fun _ : Fin n => p)).expect_mono (fun s =>
    expected_error_pi_le_sum p _ _)).trans_eq ?_
  rw [Law.expect_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (Law.pi (fun _ : Fin n => p)).expect (fun s => p.expect (fun x =>
    error (A i (fun j => (s j i, h i (s j i))) (x i)) (h i (x i)))) = _
  change _ = (Law.pi (fun _ : Fin n => p.map (fun x => x i))).expect (fun s =>
    (p.map (fun x => x i)).expect (fun x => error (A i (fun j => (s j, h i (s j))) x) (h i x)))
  rw [← Law.map_pi]
  simp [Function.comp_def]

end Product

end LeanPapers.DirectSums.Risk
