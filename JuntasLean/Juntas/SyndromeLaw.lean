import Juntas.WordNoise

/-! A normalized joint simulator for the syndrome and its noiseless
label. The prior uses the full column bound, not a pessimistic factor
equal to the number of syndromes. -/
noncomputable section
open Finset
open scoped Classical
namespace Juntas.Decoding
variable {K I L : Type} [AddCommGroup K] [Fintype K] [DecidableEq K]
    [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
    {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1)
    (c : Codec K) (G : (I → K) →+ (L → K))

def columnCost (m Q : ℕ) (η : ℝ) :=
  m * (512 * η) + ((1 + ((Q:ℝ)-1)*η)^m - 1)

theorem allNoise_safe {x : I → Word} (hx : 0 < (allNoise h₀ h₁ I).w x)
    (i : I) : wt (x i) ≤ 2 := by
  apply capped_safe h₀ h₁ 2
  rcases (cleanNoise h₀ h₁).nonneg (x i) |>.eq_or_lt with he|hh
  · have hz : (allNoise h₀ h₁ I).w x = 0 := by
      change (∏ j, (cleanNoise h₀ h₁).w (x j)) = _
      exact prod_eq_zero (mem_univ i) he.symm
    exact (hx.ne' hz).elim
  exact hh

def sendNoise (M : (L → K) → I → Equiv.Perm Word) (w : L → K) (a : I → Word) :=
  w + G (transform c (M w) a)

theorem balance_syndrome {M : (L → K) → I → Equiv.Perm Word}
    (hM : ∀ w i, BinaryLinear (M w i)) (hη : 512*η ≤ 1)
    (ht : columnCost (Fintype.card I) (Fintype.card K) η < 1/2) :
    ∃ π : Law (L → K), (∀ w, 0 < π.w w) ∧
      π.bind (fun w => (allNoise h₀ h₁ I).map (sendNoise c G M w)) = Law.uniform _ := by
  let R := fun w => (allNoise h₀ h₁ I).map (transform c (M w))
  have hc : CloseColumns (fun w => (transition R G w).w) := by
    apply transition_close R G.map_zero (fun w => transform_zero h₀ h₁ c (hM w) hη)
      (envelope η) _ (fun w x => transform_le h₀ h₁ c (hM w) x)
    · rw [env_total]
      exact ht
    simp [envelope,majorant]
  obtain ⟨π,hπ,he⟩ := balanced_prior _ hc
  refine ⟨π,hπ,?_⟩
  rw [← he]
  apply congrArg π.bind
  funext w
  unfold transition R
  rw [Law.map_comp]
  rfl

theorem syndrome_transport (h : Separated c G) (hη : 512*η ≤ 1)
    (ht : columnCost (Fintype.card I) (Fintype.card K) η < 1/2) :
    ∃ M : (L → K) → I → Equiv.Perm Word,
      (∀ w i, BinaryLinear (M w i)) ∧
      ∃ π : Law (L → K), (∀ w, 0 < π.w w) ∧
        π.bind (fun w => (allNoise h₀ h₁ I).map (sendNoise c G M w)) = Law.uniform _ ∧
        ∀ w x, 0 < (allNoise h₀ h₁ I).w x →
          member c G (sendNoise c G M w x) = member c G w := by
  choose M hM hm using syndrome_basis c G h
  obtain ⟨π,hπ,he⟩ := balance_syndrome h₀ h₁ c G hM hη ht
  exact ⟨M,hM,π,hπ,he,fun w x hx => hm w x (allNoise_safe h₀ h₁ hx)⟩

end Juntas.Decoding
