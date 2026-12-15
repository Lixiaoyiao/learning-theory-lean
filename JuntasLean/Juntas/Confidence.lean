import Juntas.Amplify
import Juntas.BatchShift
import Juntas.Regroup

/-! Confidence amplification with disjoint batches. The random shift is
fresh for every batch, and the result holds for every fixed secret. -/
noncomputable section
open Finset Real
namespace Juntas.LWE
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {q t M : ℕ} [NeZero q] {γ : ℝ} {D : Public I J q → Response J q → ℝ}
    (hd : ∀ A, Test (D A)) (e : Fin t × Option J ≃ Fin M)

def boost (hd : ∀ A, Test (D A)) (e : Fin t × Option J ≃ Fin M) (γ : ℝ) :=
  amplify (shifted_valid hd) (Law.uniform _) γ t ∘ Law.cut e

theorem boost_valid (γ : ℝ) : Test (boost hd e γ) := fun _ => amplify_valid _ _ _ _ _

theorem boost_null (ht : 0 < t) (hγ : 0 < γ) :
    ((Law.uniform _).iid M).mean (boost hd e γ) ≤ ampLoss t γ := by
  have hn := amplify_null (shifted_valid hd) (Law.uniform _) ht hγ
  rw [boost,Law.mass_iid_uniform]
  have hh := Law.cut_uniform (X := Row I q) e
  have he := congrArg (fun μ => Law.mean μ (amplify (shifted_valid hd) (Law.uniform _) γ t)) hh
  dsimp only at he
  rw [Law.mean_map] at he
  rw [Law.mass_iid_uniform] at hn
  exact he.trans_le hn

theorem boost_planted (ν : Law (ZMod q)) (s : I → ZMod q)
    (ht : 0 < t) (hγ : 0 < γ)
    (hg : 2*γ ≤ advantage (Law.uniform _) (lweChallenge ν) randomResponse D) :
    1-ampLoss t γ ≤ ((ordinary s ν).iid M).mean (boost hd e γ) := by
  rw [← shifted_gap s ν D] at hg
  have hh := amplify_planted (shifted_valid hd) _ _ ht hγ hg
  unfold equations at hh
  rw [← Law.iid_cut _ e,Law.mean_map] at hh
  exact hh

def batchLength (t : ℕ) (J : Type) [Fintype J] := t*(Fintype.card J+1)

def cutBatches (t : ℕ) (J : Type) [Fintype J] :
    Fin t × Option J ≃ Fin (batchLength t J) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin]; simp [batchLength])

variable {k m : ℕ} [Nonempty (Weight J k)] {U : ℝ} (hu : 0 < U)
    (hk : 0 < k) {g : (Fin m → Response J q) → ℝ} (hg : Test g)

include hk hg in
theorem high_width_test (I : Type) [Fintype I] [DecidableEq I] (hU : 6 ≤ U) (hm : 0 < m)
    (hgap : 1/2 ≤ sparseAdv hu k g)
    (he : matrixGap (Fintype.card I) (Fintype.card J) q k m U ≤ 1/10) (ht : 0 < t) :
    ∃ D' : (Fin (batchLength t J) → Row I q) → ℝ,
      Test D' ∧
      ((Law.uniform _).iid _).mean D' ≤ ampLoss t (1/(10*m)) ∧
      ∀ s, 1-ampLoss t (1/(10*m)) ≤ ((ordinary s (Gaussian.wrap hu q)).iid _).mean D' := by
  have hh := rowTest_test (I := I) hu hk hg hm
  have hp : 0 < 1/(10*(m:ℝ)) := by positivity
  refine ⟨boost hh (cutBatches t J) (1/(10*m)),boost_valid _ _ _,boost_null _ _ ht hp,?_⟩
  intro s
  apply boost_planted _ _ _ _ ht hp
  rw [show 2*(1/(10*(m:ℝ))) = 1/(5*m) by ring]
  exact sparse_constant hu hk hU hm hg hgap he

end Juntas.LWE
