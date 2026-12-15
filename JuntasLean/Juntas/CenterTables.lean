import Juntas.BalanceGrid
import Juntas.Scheme
import Juntas.BinarySimulation

/-! Polynomial bit bounds on the two balancing systems. These apply
to their actual (unique) priors. For decoding the number of states is
Q^ℓ, and for disjoint parity it is 2^b. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas
variable {I : Type} [Fintype I] [DecidableEq I] {d : ℕ}
    {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1)

def bitBound (states cost : ℕ) := Mixtures.bits states cost states

theorem majority_table {P : Cube I → Prop}
    (he : η = 1/(2:ℝ)^d) (hp : 0 < (errors I η h₀ h₁).prob P)
    (M : Cube I → Equiv.Perm (Cube I)) (hM : ∀ c, BinaryLinear (M c))
    (π : Law (Cube I)) (hd : (Fintype.card (Cube I):ℝ) *
      (1-((errors I η h₀ h₁).condition P hp).w (zeros I)) < 1/2)
    (hπ : π.bind (fun c => ((errors I η h₀ h₁).condition P hp).map
      (fun x => shift c (M c x))) = Law.uniform _) :
    ∃ B : ℕ, 0 < B ∧ B ≤ 2^bitBound (2^Fintype.card I) (d*Fintype.card I) ∧ Grid B π := by
  let μ := (errors I η h₀ h₁).condition P hp
  have hc := close_of_atom μ (zeros I) (fun c x => shift c (M c x))
    (fun c => by simp [(hM c).zero,shift_zeros]) hd (by unfold μ; linarith)
  obtain ⟨D,hD,hD',hm⟩ := (error_grid h₀ h₁ he).restrict (by positivity) hp
  have hh := uniform_bits _ hD hD' (fun c => hm.map (fun x => shift c (M c x))) π hπ hc
  simpa only [bitBound,Cube,Fintype.card_fun,Fintype.card_bool] using hh

namespace Decoding
variable {K J L : Type} [Field K] [Fintype K] [DecidableEq K]
    [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
    {c : Codec K} {H : J → L → K}

theorem allNoise_grid (he : η = 1/(2:ℝ)^d) :
    Grid (2^(d*512*Fintype.card I)) (allNoise h₀ h₁ I) := by
  have hu : Grid (2^(d*512)) (cleanNoise h₀ h₁) := by
    have hh := (error_grid (I := Bits) h₀ h₁ he).map (capErrors 2)
    simpa only [cleanNoise,Fintype.card_fin] using hh
  rw [pow_mul _ (d*512)]
  exact Grid.pi (fun _ => hu)

theorem scheme_table (S : Scheme h₀ h₁ c H) (he : η = 1/(2:ℝ)^d)
    (hη : 512*η ≤ 1)
    (ht : columnCost (Fintype.card J+Fintype.card L) (Fintype.card K) η < 1/2) :
    ∃ B : ℕ, 0 < B ∧ B ≤ 2^bitBound (Fintype.card K^Fintype.card L)
        (d*512*(Fintype.card J+Fintype.card L)) ∧ Grid B S.π := by
  let G := systematic H
  let R := fun w => (allNoise h₀ h₁ (J ⊕ L)).map (transform c (S.M w))
  have hc : CloseColumns (fun w => (transition R G w).w) := by
    apply transition_close R G.map_zero (fun w => transform_zero h₀ h₁ c (S.linear w) hη)
      (envelope η) _ (fun w x => transform_le h₀ h₁ c (S.linear w) x)
    · rw [env_total,Fintype.card_sum]
      exact ht
    simp [envelope,majorant]
  have hh : S.π.bind (transition R G) = Law.uniform _ := by
    refine Eq.trans ?_ S.uniform
    apply congrArg S.π.bind
    funext w
    rw [transition]
    unfold R
    rw [Law.map_comp]
    rfl
  have hg (w) : Grid (2^(d*512*Fintype.card (J ⊕ L))) (transition R G w) :=
    ((allNoise_grid h₀ h₁ he).map (transform c (S.M w))).map (fun x => w + G x)
  have hu := uniform_bits _ (by positivity) le_rfl hg _ hh hc
  simpa only [bitBound,Fintype.card_fun,Fintype.card_sum] using hu

end Decoding
end Juntas
