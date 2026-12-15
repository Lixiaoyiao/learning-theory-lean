import Juntas.CoreParameters
import Juntas.PairEndpoint
import Juntas.PaddedLower
import Juntas.One

/-! Theorem 2, both correlated models. Every oracle call in the
simulation has been converted to an iid tape slot. On the upper side
PairCost.paired_upper gives the two exact-recovery probabilities. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Juntas.Pairing
open LWE
variable {α β c : ℝ} {T M : ℕ → ℕ} {mode : Mode}

def coreReads (α : ℝ) (M : ℕ → ℕ) (d : ℕ) :=
  tapeLength (capTrials α d) (M (inputLength α d))

theorem core_read_small (ha : 0 < α) (ha' : α ≤ 1)
    (hm : Subexp (M ∘ inputLength α)) : Subexp (coreReads α M) := by
  have hl : Subexp (lengthAt α) := Subexp.index.mono (length_small ha ha')
  exact (Subexp.constant 1).add (hm.mul ((Subexp.constant 1).add (hl.pow 4)))

def PairTask (mode : Mode) (α : ℝ) (M T : ℕ → ℕ) :=
  (∀ᶠ n in atTop, M n ≤ T n) ∧
    ∀ᶠ n in atTop, Learns mode (correlation α n) n (Nat.log 2 n) (M n)

theorem core_inference (ha : 0 < α) (ha' : α ≤ 1)
    (ht : Subexp (T ∘ inputLength α)) (hl : PairTask mode α M T) :
    ∀ᶠ d in atTop, LWE.Learns (coreSize α d) (lengthAt α d) (coreReads α M d) := by
  have hn := inputLength_tends ha ha'
  have hm : Subexp (M ∘ inputLength α) := ht.mono (hn.eventually hl.1)
  have he := shrink_eventually ((rejection_decay ha ha').times hm).tendsto
    (by norm_num : (0:ℝ)<1/20)
  filter_upwards [large_eventually ha ha',hn.eventually hl.2,he] with d hd hL hh
  have hr : Nat.log 2 (inputLength α d) = lengthAt α d := Nat.log_pow (by decide) _
  rw [hr] at hL
  exact core (capTrials α d) hL hd.fits hd.rejection hh

theorem pair_reduction (ha : 0 < α) (ha' : α ≤ 1) (hc : 1 ≤ c)
    (ht : Subexp (T ∘ inputLength α)) (hl : PairTask mode α M T) :
    ∀ᶠ d in atTop, SourceGap d (c^2*d) (1/3) := by
  have hm := ht.mono (g := M ∘ inputLength α)
    ((inputLength_tends ha ha').eventually hl.1)
  have he := reduction_eventually (n := coreSize α) (r := lengthAt α)
    hc (small_columns ha ha') (core_read_small ha ha' hm) (entropy ha ha')
    ((large_eventually ha ha').mono (fun _ hd => hd.sparsity))
    ((large_eventually ha ha').mono (fun _ hd => ⟨le_rfl,hd.positions⟩))
  filter_upwards [he,core_inference ha ha' ht hl] with d h₁ h₂
  exact h₁ h₂

theorem lower_2 (ha : 0 < α) (ha' : α ≤ 1) (hc : 1 ≤ c)
    (ht : Fast (rateScale α) T) (hl : PairTask mode α M T) :
    SourceConsequence 1 c (inputLength α) T := by
  have hs := clock_small ha ha' ht
  exact ⟨source_poly (by norm_num) (below_one (small_input ha ha')) (below_one hs),
    pair_reduction ha ha' hc hs hl⟩

theorem polynomial_2 (ha : 0 < α) (ha' : α ≤ 1)
    (hb : 1/(1+α) < β) (hb' : β ≤ 1) (hc : 1 ≤ c)
    (ht : Poly T) (hl : PairTask mode α M T) :
    SourceConsequence β c (inputLength α) T := by
  have hn := input_below ha ha' hb
  have hp : 0 < β := lt_trans (by positivity) hb
  have hs : Below β (T ∘ inputLength α) :=
    compose_poly (β := β) ht (inputLength_tends ha ha') hn hp
  exact ⟨source_poly hp hn hs,pair_reduction ha ha' hc (hs.subexp hb') hl⟩

end Juntas.Pairing
