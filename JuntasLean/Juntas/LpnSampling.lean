import Juntas.ChoiceSamples
import Juntas.CappedRank

/-! One joint sampling law for the alignment, row values and
coloring in the LPN test. Independent coefficients and noise for the
challenge are supplied externally. -/
noncomputable section
open scoped Classical
namespace Juntas.Decoding
variable {K L N J O : Type} [Field K] [Fintype K] [DecidableEq K]
    [Fintype L] [DecidableEq L] [Fintype N] [DecidableEq N]
    [Fintype O] [DecidableEq O] [Fintype J] [DecidableEq J] [Nonempty J]
    {η : ℝ} {h₀ : 0 ≤ η} {h₁ : η ≤ 1}
    {c : Codec K} {S : TableBook h₀ h₁ c J L} {b d : ℕ}

abbrev Secrets (K J O N L : Type) :=
  Arrangement J O N × (J → L → K) × (N → J)

def hidden (ρ : Law (Arrangement J O N)) (μ : Law (J → L → K))
    (σ : Arrangement J O N → Law (N → J)) : Law (Secrets K J O N L) :=
  ρ.bind fun e => μ.bind fun H => (σ e).map fun χ => (e,H,χ)

variable {X : Type} [Fintype X]

def averageLpn (p : Law X) (f : X → LpnDecision d) : LpnDecision d :=
  fun B z => p.mean fun x => f x B z

theorem average_valid (p : Law X) {f : X → LpnDecision d} (hf : ∀ x B, Test (f x B))
    (B : LpnMap d) : Test (averageLpn p f B) :=
  fun z => p.test_mean (fun x => hf x B z)

theorem average_close {p q : Law X} {δ : ℝ} (h : Close δ p q)
    {f : X → LpnDecision d} (hf : ∀ x B, Test (f x B)) (μ : Law (Bin (Fin (d^2)))) :
    |lpnGap μ (averageLpn p f) - lpnGap μ (averageLpn q f)| ≤ 2*δ :=
  lpn_perturb μ (fun B z => h _ (fun x => hf x B z))

def outerPenalty (n k j : ℕ) :=
  2*(1/(2:ℝ)^j+(1/2^j+colorError n k j))

variable {n k : ℕ} [NeZero (n.choose k)] [Nonempty (Weight (Fin n) k)]
    [Nonempty (Fin k)]
    {S₁ : TableBook h₀ h₁ c (Fin k) (Fin (k/2))} (W : Kit S₁ b)

def Kit.approximateChoices (j : ℕ) :=
  hidden (supportSample n k j) (legalSample K k j) (fun e => W.matchedColors e j)

theorem choices_close (hk : 32 ≤ k) (j : ℕ) :
    Close (1/(2:ℝ)^j+(1/2^j+colorError n k j))
      (hidden (supportLaw (Fin n) k) (values c hk) conditionedColors)
      (W.approximateChoices (n := n) j) := by
  apply (support_close j).bind_both
  intro e
  apply (legal_close c hk j).bind_both
  intro H
  have h := matched_close W e j
  rw [show colorError (Fintype.card (Fin n)) (Fintype.card (Fin k)) j = colorError n k j by simp] at h
  exact h.map _

end Juntas.Decoding
