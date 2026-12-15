import Juntas.Effective
import Juntas.TimedValidation

/-! Validation after stopping is sound on the joint clean experiment
even if the runtime depends on the hidden support. No pointwise
per-support cutoff guarantee is assumed. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.LWE.Device
open Gaussian Clock

abbrev Point (n : ℕ) := Example (Cube (Fin n))
variable {d n N k m : ℕ} (V : Device d n k N)

def onSupport (S : Weight (Fin N) k) : Law (Point n) := labeled (V.code.target S.val)

def sampleRow := V.code.adapter (V.sampler.draw V.code)

def applyTest (g : Runs (Point n) m → ℝ) :=
  postBatch V.sampleRow g ∘ Law.cut (chop m)

theorem test_post {g : Runs (Point n) m → ℝ} (hg : Test g) : Test (V.applyTest g) :=
  fun _ => post_test _ hg _

theorem post_exp (g : Runs (Point n) m → ℝ)
    (μ : Law (Response (Fin N) (modulus d))) :
    (μ.iid (costRows m)).mean (V.applyTest g) =
      (((μ.iid 9).bind V.sampleRow).iid (m+400)).mean g := by
  rw [← post_mean]
  have hh := congrArg (fun ν => Law.mean ν (postBatch V.sampleRow g))
    (Law.iid_cut μ (chop m))
  dsimp only at hh
  rw [Law.mean_map] at hh
  exact hh

theorem null_post (g : Runs (Point n) m → ℝ) (hg : Test g) :
    ((Law.uniform _).iid (costRows m)).mean (V.applyTest g) ≤
      ((Law.uniform _).iid (m+400)).mean g + implementationLoss m (d^2) := by
  have he := ((Close.under (Law.uniform _) (V.code.sampled V.sampler)).iid (m+400)) g hg
  rw [V.code.null,abs_le] at he
  rw [V.post_exp,Law.mass_iid_uniform]
  exact sub_le_iff_le_add'.mp he.2

theorem planted_post (hd : 2 ≤ d) (g : Runs (Point n) m → ℝ) (hg : Test g)
    (S : Weight (Fin N) k) :
    ((V.onSupport S).iid (m+400)).mean g - (implementationLoss m (d^2)+tableLoss d k m) ≤
      ((sparse (wrap (sigma_pos hd) (modulus d)) S.val).iid
        (costRows m)).mean (V.applyTest g) := by
  have hh := sparse_stability (inputLaw_error hd) S.val
  rw [(mem_powersetCard.mp S.property).2] at hh
  have ht := (hh.iid 9).bind V.code.ideal
  rw [(V.code.planted _ (mem_powersetCard.mp S.property).2).2] at ht
  let A := (sparse (wrap (sigma_pos hd) (modulus d)) S.val).iid 9
  have he := (((Close.under A (V.code.sampled V.sampler)).trans ht).iid (m+400)) g hg
  rw [abs_le,mul_add,Nat.cast_ofNat] at he
  rw [V.post_exp]
  rw [onSupport,implementationLoss,tableLoss,inputLoss]
  unfold A at he
  unfold sampleRow
  linarith only [he.1]

variable [Nonempty (Weight (Fin N) k)]

def pilotLaw (m : ℕ) := Timed.clean (Law.uniform _) V.onSupport m

theorem test_advantage (hd : 2 ≤ d) {g : Runs (Point n) m → ℝ} (hg : Test g)
    (h : 11/20 ≤ (V.pilotLaw m).mean g - ((Law.uniform _).iid (m+400)).mean g)
    (h₁ : setupLoss d k m ≤ 1/20) :
    1/2 ≤ sparseAdv (sigma_pos hd) k (V.applyTest g) := by
  have he : (V.pilotLaw m).mean g - (implementationLoss m (d^2) + tableLoss d k m) ≤
      (Law.uniform (Weight (Fin N) k)).mean (fun S =>
        ((sparse (wrap (sigma_pos hd) (modulus d)) S.val).iid
          (costRows m)).mean (V.applyTest g)) := by
    rw [pilotLaw,Timed.clean,Law.mean_bind]
    conv_lhs => rhs; rw [← (Law.uniform (Weight (Fin N) k)).mean_const (implementationLoss m (d^2) + tableLoss d k m)]
    rw [← Law.mean_sub]
    exact Law.mean_mono _ (V.planted_post hd g hg)
  unfold setupLoss at h₁
  unfold sparseAdv
  linarith only [he,h,V.null_post g hg,h₁]

end Juntas.LWE.Device
