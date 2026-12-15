import Juntas.Crop

/-! Specialization of Lemma 24 to the public simulator, expanded in
the fixed binary basis. A standard length-d² LPN row suffices. -/
noncomputable section
open Finset Module
open scoped Classical
namespace Juntas.Decoding

variable {K N L J O D : Type} [Field K] [Module F2 K] [Fintype K] [DecidableEq K]
    [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
    [Fintype O] [DecidableEq O] [Fintype N] [DecidableEq N]
    [Fintype D] [DecidableEq D] {d M : ℕ}
    {η : ℝ} {h₀ : 0 ≤ η} {h₁ : η ≤ 1} (hη : η < 1/2)
    {c : Codec K} {H : J → L → K} (S : Scheme h₀ h₁ c H)
    (e : Arrangement J O N) (χ : N → J)

abbrev LpnMap (d : ℕ) := Bin (Fin d) →ₗ[F2] Bin (Fin (d^2))
abbrev LpnDecision (d : ℕ) := LpnMap d → Bin (Fin (d^2)) → ℝ

omit [DecidableEq K] in
theorem dimension_512 (c : Codec K) : finrank F2 K = 512 := by
  have he := Module.card_eq_pow_finrank (K := F2) (V := K)
  rw [c.cardinal,show Fintype.card F2 = 2 from ZMod.card 2] at he
  exact (Nat.pow_right_injective (by decide : 1 < 2) he).symm

omit [DecidableEq K] [DecidableEq J] [DecidableEq D] in
theorem code_rank (c : Codec K)
    (hd : Fintype.card D = d + 512*Fintype.card J) :
    finrank F2 (Bin D) = finrank F2 (J → K) + finrank F2 (Bin (Fin d)) := by
  simp only [Bin,Module.finrank_pi,Module.finrank_pi_fintype,dimension_512 c,
    Fintype.card_fin,hd,sum_const,card_univ,smul_eq_mul]
  ring

def viewGap (g : (N → D → K) → (Fin M → Example (Input K N L)) → ℝ) :=
  avg fun A => ((S.publicRows χ A (syndromeMatrix A (place e H))).iid M).mean (g A)
    - ((labeled (detected c (place e H) (systematic H))).iid M).mean (g A)

theorem split_gap (hχ : Aligned e χ)
    (g : (N → D → K) → (Fin M → Example (Input K N L)) → ℝ) :
    viewGap S e χ g =
      selectedGap S.aux (S.changeRest χ e) (S.output e) (clippedField c h₀ h₁ O)
        (fun C B => g ((binSplit e D K).symm (C,B))) := by
  let f := fun z : (Bin D →ₗ[F2] (J → K)) × (Bin D →ₗ[F2] (O → K)) =>
    let A := (binSplit e D K).symm z
    ((realRows S.aux (S.changeRest χ e) (S.output e) (clippedField c h₀ h₁ O) z.1 z.2).iid M).mean (g A) -
      ((idealRows S.aux (S.output e)).iid M).mean (g A)
  refine Eq.trans (b := avg f) ?_ (avg_prod f)
  apply avg_equiv (binSplit e D K)
  intro A
  unfold f
  rw [Equiv.symm_apply_apply,S.ideal_clean,S.public_eq χ A e hχ]
  rfl

theorem crop_exists (J : Type) [Fintype J] (hp : Fintype.card J * 512 ≤ d^2) :
    Nonempty (Arrangement (J × Bits) (Fin (d^2-Fintype.card J * 512)) (Fin (d^2))) := by
  refine ⟨Fintype.equivOfCardEq ?_⟩
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  omega

include hη in
theorem view_replacement (hχ : Aligned e χ)
    (hd : Fintype.card D = d + 512*Fintype.card J)
    (hp : Fintype.card O * 512 ≤ d^2) (hm : 0 < M)
    {g : (N → D → K) → (Fin M → Example (Input K N L)) → ℝ} (hg : ∀ A, Test (g A)) :
    ∃ F : LpnDecision d, (∀ A, Test (F A)) ∧
      |viewGap S e χ g - lpnGap (binaryNoise η h₀ h₁ _) F *
        (M * absMass (fieldCorrection c O h₀ h₁ hη).k)| ≤ 1/(2:ℝ)^d := by
  obtain ⟨A,hA,he⟩ := row_replacement (fieldCorrection c O h₀ h₁ hη)
    S.aux (S.changeRest χ e) (S.output e) (Bin (Fin d)) (code_rank c hd)
    (g := fun C B => g ((binSplit e D K).symm (C,B))) (fun _ _ => hg _) hm
  obtain ⟨layout⟩ := crop_exists O hp
  let P := crop c layout
  refine ⟨fun B z => A (P.comp B) (P z),fun _ _ => hA _ _,?_⟩
  rw [project_lpn P (crop_surj c layout),show (binaryNoise η h₀ h₁ _).map P =
    fieldNoise c h₀ h₁ O from crop_error c layout h₀ h₁,split_gap S e χ hχ]
  simpa only [Bin,Module.finrank_pi,Fintype.card_fin] using he

end Juntas.Decoding
