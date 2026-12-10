import LeanPapers.LowRankCuts.RationalDNFWitnessSchedule

/-! Oracle dependence and resource estimates for the executable energy graph. -/

namespace LeanPapers.LowRankCuts

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem rationalClosedBag_congr_on {m : ℕ} (z w : EnergyTape I m) (η τ : ℚ) {f g : Cube I → ℚ}
    (h : ∀ x ∈ energyQueryTape z w, f x = g x) :
    rationalClosedBag f z w η τ = rationalClosedBag g z w η τ := by
  have h' : ∀ x ∈ energyQueryTape z w, realCast f x = realCast g x := fun x hx =>
    congrArg (fun q : ℚ => (q : ℝ)) (h x hx)
  obtain ⟨hv,hp⟩ := energyEstimates_congr_on z w h'
  have hu : graphUpper (realCast f) z η = graphUpper (realCast g) z η := by
    funext i
    exact congrArg (fun a : ℝ => a+(η:ℝ)) (congrFun hv i)
  have hl : graphLower (realCast f) w η = graphLower (realCast g) w η := by
    funext i j
    exact congrArg (fun a : ℝ => max 0 (a-(η:ℝ))) (congrFun (congrFun hp i) j)
  rw [rationalClosedBag_eq,rationalClosedBag_eq]
  funext v
  exact congrArg₂ (fun upper lower => insert v (observedNeighbors upper lower (τ:ℝ) v)) hu hl

theorem rationalCommonDNFBags_queries (n s r k : ℕ) (γ : ℚ) {m : ℕ}
    (z : EnergyTape (Fin n) m × EnergyTape (Fin n) m) :
    (energyQueryTape z.1 z.2).length = m*(4*n+8*n^2) ∧
    ∀ f g : Cube (Fin n) → ℚ, (∀ x ∈ energyQueryTape z.1 z.2, f x = g x) →
      rationalCommonDNFBags n s r k γ f z = rationalCommonDNFBags n s r k γ g z := by
  refine ⟨by simpa only [Fintype.card_fin] using energyQueryTape_length z.1 z.2, ?_⟩
  exact fun _ _ h => rationalClosedBag_congr_on z.1 z.2 _ _ h

def dnfGraphTargetInverseBound (γ B : ℚ) : ℚ := 2*(64*B/γ)^2

theorem rationalDNFGraphTarget_inv_le {γ B : ℚ} (hγ : 0 < γ) (hB : 0 < B) (D : ℕ) :
    0 < rationalDNFGraphTarget γ B (rationalDNFGraphNoise D) D ∧
    (rationalDNFGraphTarget γ B (rationalDNFGraphNoise D) D)⁻¹ ≤ dnfGraphTargetInverseBound γ B := by
  let α := rationalDNFGraphNoise D
  let C := (γ/(64*B))^2
  have hC : 0 < C := by unfold C; positivity
  have haR : (1/2:ℝ) ≤ ((α:ℝ)^2)^D := by
    simpa only [α,rationalDNFGraphNoise_cast] using (dnfGraphNoise_budget D).2.2
  have ha : (1/2:ℚ) ≤ (α^2)^D := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact haR
  have hl : C/2 ≤ C*(α^2)^D := by
    simpa only [mul_one_div, mul_one] using mul_le_mul_of_nonneg_left ha hC.le
  constructor
  · exact (half_pos hC).trans_le hl
  · refine ((inv_le_inv₀ ((half_pos hC).trans_le hl) (half_pos hC)).mpr hl).trans_eq ?_
    unfold C dnfGraphTargetInverseBound
    field_simp [hγ.ne', hB.ne']

theorem rationalDNFGraphNoise_inv_sub (D : ℕ) :
    (1-rationalDNFGraphNoise D)⁻¹ = 8*((D:ℚ)+1) := by
  unfold rationalDNFGraphNoise
  ring_nf
  simp

theorem rationalDNFGraphThreshold_inv_le {γ B : ℚ} (hγ : 0 < γ) (hB : 0 < B) (D d : ℕ) :
    0 < rationalDNFGraphThreshold γ B (rationalDNFGraphNoise D) D d ∧
    (rationalDNFGraphThreshold γ B (rationalDNFGraphNoise D) D d)⁻¹ ≤
      1+dnfGraphTargetInverseBound γ B*(32*((D:ℚ)+1)*((d:ℚ)+1)) := by
  let α := rationalDNFGraphNoise D
  let T := rationalDNFGraphTarget γ B α D
  let K := 4*((d:ℚ)+1)
  have hα : 0 < 1-α := by
    unfold α rationalDNFGraphNoise
    rw [sub_sub_cancel]
    positivity
  have hK : 0 < K := by unfold K; positivity
  have hT := rationalDNFGraphTarget_inv_le hγ hB D
  let a := T*(1-α)/K
  have ha : 0 < a := div_pos (mul_pos hT.1 hα) hK
  have hb : a⁻¹ ≤ dnfGraphTargetInverseBound γ B*(32*((D:ℚ)+1)*((d:ℚ)+1)) := by
    have he : a⁻¹ = T⁻¹*(32*((D:ℚ)+1)*((d:ℚ)+1)) := by
      unfold a
      rw [inv_div, div_eq_mul_inv, mul_inv, show (1-α)⁻¹ = 8*((D:ℚ)+1) from rationalDNFGraphNoise_inv_sub D]
      unfold K
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_right hT.2 (by positivity)
  change 0 < min 1 a ∧ (min 1 a)⁻¹ ≤ _
  refine ⟨lt_min zero_lt_one ha,?_⟩
  rcases le_total (1:ℚ) a with hc | hc
  · rw [min_eq_left hc,inv_one]
    unfold dnfGraphTargetInverseBound
    linarith [show 0 ≤ 2*(64*B/γ)^2*(32*((D:ℚ)+1)*((d:ℚ)+1)) by positivity]
  · rw [min_eq_right hc]
    linarith

theorem rationalDNFGraphPrecision_inv_le {γ B : ℚ} (hγ : 0 < γ) (hB : 0 < B) (D n : ℕ) :
    0 < rationalDNFGraphPrecision γ B (rationalDNFGraphNoise D) D n ∧
    (rationalDNFGraphPrecision γ B (rationalDNFGraphNoise D) D n)⁻¹ ≤
      dnfGraphTargetInverseBound γ B*(8*((n:ℚ)^2+1)) := by
  have h := rationalDNFGraphTarget_inv_le hγ hB D
  unfold rationalDNFGraphPrecision
  refine ⟨div_pos h.1 (by positivity),?_⟩
  rw [inv_div,div_eq_mul_inv,mul_comm]
  exact mul_le_mul_of_nonneg_right h.2 (by positivity)

theorem rationalCommonDNFGraphSamples_le (n s r k : ℕ) {γ : ℚ} (hγ : 0 < γ) :
    (rationalCommonDNFGraphSamples n s r k γ:ℚ) ≤
      4*((n:ℚ)+(n:ℚ)^2)*
        (dnfGraphTargetInverseBound γ (rationalDNFGraphMomentBound r γ)*(8*((n:ℚ)^2+1)))^2+2 := by
  let B := rationalDNFGraphMomentBound r γ
  have hB : 0 < B := by unfold B rationalDNFGraphMomentBound; positivity
  let η := rationalCommonDNFPrecision n s r k γ
  have hη := rationalDNFGraphPrecision_inv_le hγ hB (rationalDNFDegree s r k γ) n
  change 0 < η ∧ η⁻¹ ≤ _ at hη
  have hpow := pow_le_pow_left₀ (inv_nonneg.mpr hη.1.le) hη.2 2
  unfold rationalCommonDNFGraphSamples
  push_cast
  change ((⌈4*((n:ℚ)+(n:ℚ)^2)/η^2⌉₊:ℕ):ℚ)+1 ≤ _
  let q : ℚ := 4*((n:ℚ)+(n:ℚ)^2)/η^2
  have hq : 0 ≤ q := by unfold q; positivity
  have hc := (Nat.ceil_lt_add_one hq).le
  have hp := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 4*((n:ℚ)+(n:ℚ)^2))
  have he : q = 4*((n:ℚ)+(n:ℚ)^2)*(η⁻¹)^2 := by unfold q; rw [div_eq_mul_inv, inv_pow]
  change (⌈q⌉₊:ℚ)+1 ≤ _
  refine (add_le_add hc (le_refl (1:ℚ))).trans ?_
  change _ ≤ 4*((n:ℚ)+(n:ℚ)^2)*(dnfGraphTargetInverseBound γ B*(8*((n:ℚ)^2+1)))^2+2
  linarith [he]

theorem rationalDNFMarkRadius_le (s r k : ℕ) {γ : ℚ} (hγ : 0 < γ) :
    rationalDNFMarkRadius s r k γ ≤
      32*((8*((rationalDNFDegree s r k γ:ℚ)+1)*
        (1+dnfGraphTargetInverseBound γ (rationalDNFGraphMomentBound r γ)*
          (32*((rationalDNFDegree s r k γ:ℚ)+1)*((r*rationalDNFWidth s r γ:ℕ)+1)))+2)^2+1) := by
  let D := rationalDNFDegree s r k γ
  let d := r*rationalDNFWidth s r γ
  let B := rationalDNFGraphMomentBound r γ
  let τ := rationalCommonDNFThreshold s r k γ
  let X : ℚ := (1-rationalDNFGraphNoise D)⁻¹/τ
  have hB : 0 < B := by unfold B rationalDNFGraphMomentBound; positivity
  have ht := rationalDNFGraphThreshold_inv_le hγ hB D d
  change 0 < τ ∧ τ⁻¹ ≤ _ at ht
  have he : X = 8*((D:ℚ)+1)*τ⁻¹ := by unfold X; rw [div_eq_mul_inv,rationalDNFGraphNoise_inv_sub]
  have hX : 0 ≤ X := by rw [he]; exact mul_nonneg (by positivity) (inv_nonneg.mpr ht.1.le)
  have hx := mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ 8*((D:ℚ)+1))
  rw [← he] at hx
  have hceil := (Nat.ceil_lt_add_one hX).le
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (⌈X⌉₊:ℚ)+1)
    (show (⌈X⌉₊:ℚ)+1 ≤ _ from add_le_add hceil (le_refl (1:ℚ))) 2
  have hh := hp.trans (pow_le_pow_left₀ (by linarith : 0 ≤ X+1+1)
    (show X+1+1 ≤ _ from add_le_add (add_le_add hx (le_refl (1:ℚ))) (le_refl (1:ℚ))) 2)
  have hR : rationalDNFMarkRadius s r k γ = 32*(((⌈X⌉₊:ℚ)+1)^2+1) := by
    unfold rationalDNFMarkRadius rationalDNFCenterRate rationalDNFBagDegree
    change 4/(1/(8*((((⌈X⌉₊+1)^2:ℕ):ℚ)+1))) = _
    push_cast
    rw [div_div_eq_mul_div]
    ring
  rw [hR]
  linarith

end LeanPapers.LowRankCuts
