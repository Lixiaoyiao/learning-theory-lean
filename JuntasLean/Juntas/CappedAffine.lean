import Juntas.AffineSampler
import Juntas.ToSparse

/-! Replacing both the unbounded integer Gaussian and the ideal
center law by bounded fair-bit sampling, before training and validation. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE
open Gaussian
variable {B H q d b k L m r t : ℕ} [NeZero q]
    {J α Ω X : Type} [Fintype J] [DecidableEq J] [Fintype α] [DecidableEq α]
    [Fintype Ω] [Fintype X]
    (ν : Law Ω) (eval : X → Cube α → Ω → Bool) (A : Learner (Cube α) X m)

def implementationLoss (m t : ℕ) := (m+400:ℕ) * (1/(2:ℝ)^t)

theorem implementation_price {Y : Type} [Fintype Y] {K K' : Y → Law (Example (Cube α))}
    (hs : ∀ z, Close (1/(2:ℝ)^t) (K' z) (K z)) (μ : Law Y) :
    |(μ.iid (m+400)).mean (sourceTest ν eval A K' 400) -
      (μ.iid (m+400)).mean (sourceTest ν eval A K 400)| ≤ implementationLoss m t := by
  have he := ((Close.under μ hs).iid (m+400)) _ (validator_test ν eval A 400)
  rw [validator_mean,validator_mean] at he
  rw [source_mean,source_mean]
  exact he

namespace Encoding
variable {μ : Law (Small L)} (U : Encoding μ B H q b k d J α) (R : U.Sampler t)

def detector (R : U.Sampler t) :=
  sourceTest ν eval A (U.adapter (R.draw U)) 400 ∘ Law.cut (chop m)

theorem detector_test : Test (U.detector ν eval A R) := fun _ => source_test ν eval A _ _ _

theorem cut_test (K : (Fin 9 → Response J q) → Law (Example (Cube α)))
    (μ₀ : Law (Response J q)) :
    (μ₀.iid (costRows m)).mean (sourceTest ν eval A K 400 ∘ Law.cut (chop m)) =
    ((μ₀.iid 9).iid (m+400)).mean (sourceTest ν eval A K 400) := by
  have hu := congrArg (fun p => Law.mean p (sourceTest ν eval A K 400))
    (Law.iid_cut μ₀ (chop m))
  dsimp only at hu
  rw [Law.mean_map] at hu
  exact hu

variable {V : ℝ} (hv : 0 < V)

theorem detector_gap {N : ℕ}
    (hc : Close (lawError V L N) (wrap hv q) (μ.map fun x => (x.val : ZMod q)))
    (hr : 9*b*(k+1) ≤ r)
    (hs : ∀ f : Cube α → Bool, IsJunta f r → 2/3-1/20 ≤ success ν eval A (labeled f) (1/4))
    (S : Finset J) (hS : S.card = k) :
    3/5 - inputLoss m k L N V - 2*implementationLoss m t ≤
      ((sparse (wrap hv q) S).iid (costRows m)).mean (U.detector ν eval A R) -
      ((Law.uniform _).iid (costRows m)).mean (U.detector ν eval A R) := by
  obtain ⟨hj,he⟩ := U.planted S hS
  have hJ : IsJunta (U.target S) r := by
    obtain ⟨W,hw,hf⟩ := hj
    exact ⟨W,hw.trans hr,hf⟩
  have hh := sparse_stability hc S
  rw [hS] at hh
  have ht := (hh.iid 9).bind U.ideal
  rw [he] at ht
  have hx := after_simulation ν eval A U.ideal U.null _ _ ht (hs _ hJ)
  have ha := abs_le.mp (implementation_price ν eval A (U.sampled R)
    ((sparse (wrap hv q) S).iid 9))
  have hb' := abs_le.mp (implementation_price ν eval A (U.sampled R) (Law.uniform _))
  unfold detector
  rw [cut_test,cut_test,Law.mass_iid_uniform (α := Response J q) 9]
  rw [Nat.cast_ofNat] at hx
  unfold inputLoss
  linarith only [ha.1,hb'.2,hx]

theorem detector_advantage [Nonempty (Weight J k)] {N : ℕ}
    (hc : Close (lawError V L N) (wrap hv q) (μ.map fun x => (x.val : ZMod q)))
    (hr : 9*b*(k+1) ≤ r)
    (hs : ∀ f : Cube α → Bool, IsJunta f r → 2/3-1/20 ≤ success ν eval A (labeled f) (1/4))
    (hcost : inputLoss m k L N V + 2*implementationLoss m t ≤ 1/10) :
    1/2 ≤ sparseAdv hv k (U.detector ν eval A R) := by
  unfold sparseAdv
  rw [le_sub_iff_add_le]
  refine le_trans (le_of_eq ((Law.uniform (Weight J k)).mean_const _).symm) ?_
  apply Law.mean_mono
  intro S
  have he := U.detector_gap ν eval A R hv hc hr hs S.val (mem_powersetCard.mp S.property).2
  linarith only [he,hcost]

end Encoding
end Juntas.LWE
