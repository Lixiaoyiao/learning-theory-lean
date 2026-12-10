import A4CHAtomicSuccessSection
import LeanPapers.DirectSums.Risk.FinitePriorPointwise
import LeanPapers.DirectSums.Risk.Insertion

/-! A finite prior bounds the actual named decision graph pointwise on
each rectangular training/test atom. -/

open LeanPapers.DirectSums.Risk LeanPapers.DirectSums.Risk.FinitePrior
open Lattice A4SectionRisk
open scoped bSet Flypitch Classical

noncomputable section

namespace A4CH

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]

private theorem successAt_forces_label_lookup {Γ : B}
    (rule obs lab A Y t s x a y : bSet B)
    (hObs : Γ ≤ bSet.is_func obs) (hLab : Γ ≤ bSet.is_func lab)
    (hO : Γ ≤ bSet.pair (bSet.pair t (bSet.pair s x)) a ∈ᴮ obs)
    (hL : Γ ≤ bSet.pair (bSet.pair t (bSet.pair s x)) y ∈ᴮ lab)
    (h : Γ ≤ successAtValue rule obs lab A Y t s x) :
    Γ ≤ bSet.pair (bSet.pair (bSet.pair s x) a) y ∈ᴮ rule := by
  let key := bSet.pair t (bSet.pair s x)
  refine (le_inf le_rfl h).trans ?_
  unfold successAtValue
  rw [inf_iSup_eq']
  apply iSup_le
  intro a'
  rw [← inf_assoc,inf_iSup_eq']
  apply iSup_le
  intro y'
  let Δ := (Γ ⊓ (a' ∈ᴮ A)) ⊓ ((y' ∈ᴮ Y) ⊓
    (((bSet.pair key a' ∈ᴮ obs) ⊓ (bSet.pair key y' ∈ᴮ lab)) ⊓
      (bSet.pair (bSet.pair (bSet.pair s x) a') y' ∈ᴮ rule)))
  change Δ ≤ _
  have hΓ : Δ ≤ Γ := inf_le_left.trans inf_le_left
  have hPair : Δ ≤ ((bSet.pair key a' ∈ᴮ obs) ⊓ (bSet.pair key y' ∈ᴮ lab)) ⊓
      (bSet.pair (bSet.pair (bSet.pair s x) a') y' ∈ᴮ rule) := inf_le_right.trans inf_le_right
  have ha : Δ ≤ a' =ᴮ a := bSet.eq_of_is_func_of_eq (hΓ.trans hObs)
    bSet.bv_refl (hPair.trans (inf_le_left.trans inf_le_left)) (hΓ.trans hO)
  have hy : Δ ≤ y' =ᴮ y := bSet.eq_of_is_func_of_eq (hΓ.trans hLab)
    bSet.bv_refl (hPair.trans (inf_le_left.trans inf_le_right)) (hΓ.trans hL)
  exact bSet.mem_congr (bSet.pair_congr (bSet.pair_congr bSet.bv_refl ha) hy) bSet.bv_refl
    (hPair.trans inf_le_right)

set_option maxHeartbeats 1200000 in
/-- On any nonzero branch of a finite success mask, the exact named rule
success has prior-weighted mass at most the finite Bayes value. -/
theorem atomicNamedPrior_pointwise_bound {Θ O Y : Type} [Fintype Θ] [Fintype O] [Fintype Y] [Nonempty Y]
    (π : Law Θ) (rule obs lab A L s x : bSet B) (target : Θ → bSet B)
    (observation : Θ → O) (label : Θ → Y) (a : O → bSet B) (y : Y → bSet B)
    (hSep : ∀ u v, u ≠ v → (y u =ᴮ y v) = ⊥)
    (mask : Θ → Bool) {Γ : B} (hNonzero : Γ ≠ ⊥)
    (hObs : Γ ≤ bSet.is_func obs) (hLab : Γ ≤ bSet.is_func lab) (hRule : Γ ≤ bSet.is_func rule)
    (hO : ∀ i, Γ ≤ bSet.pair (bSet.pair (target i) (bSet.pair s x)) (a (observation i)) ∈ᴮ obs)
    (hL : ∀ i, Γ ≤ bSet.pair (bSet.pair (target i) (bSet.pair s x)) (y (label i)) ∈ᴮ lab)
    (hMask : ∀ i, mask i = true → Γ ≤ successAtValue rule obs lab A L (target i) s x) :
    π.expect (fun i => if mask i then 1 else 0) ≤ bayesAccuracy (pointExperiment observation label) π := by
  have hLook (i : Θ) (hi : mask i = true) :
      Γ ≤ bSet.pair (bSet.pair (bSet.pair s x) (a (observation i))) (y (label i)) ∈ᴮ rule :=
    successAt_forces_label_lookup rule obs lab A L (target i) s x (a (observation i)) (y (label i))
      hObs hLab (hO i) (hL i) (hMask i hi)
  have hConsistent (i j : Θ) (hi : mask i = true) (hj : mask j = true)
      (hEq : observation i = observation j) : label i = label j := by
    by_contra! hne
    have hEqKey : Γ ≤ bSet.pair (bSet.pair s x) (a (observation i)) =ᴮ
        bSet.pair (bSet.pair s x) (a (observation j)) := by rw [hEq]; exact bSet.bv_refl
    have he := bSet.eq_of_is_func_of_eq hRule hEqKey (hLook i hi) (hLook j hj)
    exact hNonzero (le_bot_iff.mp (he.trans_eq (hSep _ _ hne)))
  let pick (o : O) : Y := if h : ∃ i, observation i = o ∧ mask i = true then label h.choose else Classical.choice ‹Nonempty Y›
  let E := pointExperiment observation label
  let R := fun o => Law.point (pick o)
  refine (π.expect_mono (g := accuracy E R) (fun i => ?_)).trans (average_accuracy_le_bayes E π R)
  by_cases hi : mask i = true
  · have hex : ∃ j, observation j = observation i ∧ mask j = true := ⟨i,rfl,hi⟩
    have heq : pick (observation i) = label i := by
      unfold pick
      rw [dif_pos hex]
      exact hConsistent hex.choose i hex.choose_spec.2 hi hex.choose_spec.1
    have hAcc : accuracy E R i = 1 := by
      change (Law.point (observation i,label i)).expect
        (fun pair => (Law.point (pick pair.1)).mass pair.2) = 1
      rw [Law.expect_point]
      change (Law.point (pick (observation i))).mass (label i) = 1
      rw [heq]
      simp [Law.point]
    rw [if_pos hi,hAcc]
  · rw [if_neg hi]
    exact accuracy_nonneg E R i

variable {Tr Te Θ O Y : Type} [Fintype Tr] [Fintype Te] [Fintype Θ] [Fintype O] [Fintype Y] [Nonempty Y]

def atomicTestFirstSuccess (train : Law Tr) (test : Law Te) (mask : Tr → Te → Θ → Bool) (i : Θ) : ℝ :=
  train.expect (fun s => test.expect (fun x => if mask s x i then 1 else 0))

def atomicTestFirstBayes (train : Law Tr) (test : Law Te) (π : Law Θ)
    (obs : Tr → Te → Θ → O) (label : Tr → Te → Θ → Y) : ℝ :=
  train.expect (fun s => test.expect (fun x => bayesAccuracy (pointExperiment (obs s x) (label s x)) π))

/-- The graph-level finite-prior comparison integrated in the paper's
test-first order under the independent finite training and test laws. -/
theorem atomicNamedPrior_testFirst_bound
    (train : Law Tr) (test : Law Te) (π : Law Θ) (rule obs lab A L : bSet B)
    (t : Θ → bSet B) (s : Tr → bSet B) (x : Te → bSet B)
    (observations : Tr → Te → Θ → O) (labels : Tr → Te → Θ → Y)
    (a : O → bSet B) (y : Y → bSet B) (hSep : ∀ u v, u ≠ v → (y u =ᴮ y v) = ⊥)
    (mask : Tr → Te → Θ → Bool) {Γ : B} (hNonzero : Γ ≠ ⊥)
    (hObs : Γ ≤ bSet.is_func obs) (hLab : Γ ≤ bSet.is_func lab) (hRule : Γ ≤ bSet.is_func rule)
    (hO : ∀ j k i, Γ ≤ bSet.pair (bSet.pair (t i) (bSet.pair (s j) (x k))) (a (observations j k i)) ∈ᴮ obs)
    (hL : ∀ j k i, Γ ≤ bSet.pair (bSet.pair (t i) (bSet.pair (s j) (x k))) (y (labels j k i)) ∈ᴮ lab)
    (hMask : ∀ j k i, mask j k i = true →
      Γ ≤ successAtValue rule obs lab A L (t i) (s j) (x k)) :
    π.expect (atomicTestFirstSuccess train test mask) ≤ atomicTestFirstBayes train test π observations labels := by
  unfold atomicTestFirstSuccess atomicTestFirstBayes
  rw [Law.expect_comm π train]
  apply train.expect_mono
  intro j
  rw [Law.expect_comm π test]
  apply test.expect_mono
  intro k
  exact atomicNamedPrior_pointwise_bound π rule obs lab A L (s j) (x k) t (observations j k) (labels j k)
    a y hSep (mask j k) hNonzero hObs hLab hRule (hO j k) (hL j k) (hMask j k)

#print axioms atomicNamedPrior_pointwise_bound
#print axioms atomicNamedPrior_testFirst_bound

end A4CH
