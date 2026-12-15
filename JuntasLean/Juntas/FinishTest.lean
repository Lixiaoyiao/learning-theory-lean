import Juntas.UniformCap

/-! Completing the reduction from any valid sparse test, including
one obtained from a stopped run. The test is run on fresh batches
with independently shifted secrets, followed by the norm guesses. -/
noncomputable section
open scoped Classical
namespace Juntas.LWE
open Gaussian
variable {d N k m : ℕ} [NeZero (N.choose k)]
    {g : (Fin (costRows m) → Response (Fin N) (modulus d)) → ℝ}
    (hg : Test g)

def compareBatches (k : ℕ) [NeZero (N.choose k)] (hg : Test g) :=
  boost ((boundedOptions d N (modulus d) (costRows m) k).run_test (I := Fin d) hg)
    (cutBatches (repetitions d m) (Fin N)) (1/(10*costRows m))

def finish (k : ℕ) [NeZero (N.choose k)] (hg : Test g) := finiteAny (compareBatches (k := k) hg)

theorem finish_valid : Test (finish (k := k) hg) :=
  finiteAny_test (boost_valid _ _ _)

variable [Nonempty (Weight (Fin N) k)]

theorem finish_gap {U : ℝ} (hd : 2 ≤ d) (hk : 0 < k) (hkd : k ≤ d)
    (hU : 1 ≤ U) (hs : SafeCap d N k m U) (hp : 1/2 ≤ sparseAdv (sigma_pos hd) k g) :
    Distinguishes d (modulus d) (wrap (zero_lt_one.trans_le hU) (modulus d))
      (99/100) (finish (k := k) hg) := by
  let t := repetitions d m
  have ht : 0 < t := repetitions_positive (by omega : 0 < d) _
  have h₀ : 0 < 1/(10*(costRows m:ℝ)) := by have := NeZero.pos (costRows m); positivity
  let R := boundedOptions d N (modulus d) (costRows m) k
  have hD := finite_advantage hd hk hkd hg hp hs.2.1
  have hv : Test (compareBatches (k := k) hg) := boost_valid _ _ _
  have hn : ((Law.uniform _).iid _).mean (compareBatches (k := k) hg) ≤
      ampLoss t (1/(10*costRows m)) :=
    boost_null (R.run_test (I := Fin d) hg) (cutBatches t (Fin N)) ht h₀
  have ha (s : Fin d → ZMod (modulus d)) :
      1-ampLoss t (1/(10*costRows m)) ≤
      ((ordinary s (wrap (sigma_pos hd) _)).iid _).mean (compareBatches (k := k) hg) := by
    apply boost_planted _ _ _ _ ht h₀
    rw [show 2*(1/(10*(costRows m:ℝ)))=1/(5*costRows m) by ring]
    exact hD
  have he := finite_guesses hv (size_parameters hd) hd (zero_lt_one.trans_le hU) hU hn ha
  simp only [batchLength,Fintype.card_fin] at he
  have hh := (le_of_eq (by norm_num : (99:ℝ)/100=1-1/100)).trans (sub_le_sub_left hs.2.2 1)
  rw [finiteLoss,← sub_sub] at hh
  exact ⟨he.1,fun s => hh.trans (he.2 s)⟩

end Juntas.LWE
