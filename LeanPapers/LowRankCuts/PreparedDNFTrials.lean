import LeanPapers.LowRankCuts.PreparedWitnessOrders

/-! Budgeting and validating the spectral trials using the actual full witness. -/

namespace LeanPapers.LowRankCuts
open scoped BigOperators Classical
open LeanPapers.DirectSums.Risk (Law)
noncomputable section

def preparedSweepCutoff (n r K : ℕ) (γ R hit : ℝ) : ℝ :=
  (preparedWitnessErrorOffset r K γ +
    Real.log (preparedWitnessErrorScale r γ R/(hit/(16*(n:ℝ))))) / regularCutTilt r

theorem preparedSweepCutoff_budget {n r : ℕ} (hn : 0 < n) (hr : 0 < r) (K : ℕ)
    (γ R : ℝ) (hR : 1 ≤ R) {hit : ℝ} (hhit : 0 < hit) :
    preparedWitnessErrorScale r γ R *
      Real.exp (-regularCutTilt r * preparedSweepCutoff n r K γ R hit + preparedWitnessErrorOffset r K γ) =
      hit/(16*(n:ℝ)) := by
  let B := preparedWitnessErrorScale r γ R
  let u := preparedWitnessErrorOffset r K γ
  let a := regularCutTilt r
  let tol := hit/(16*(n:ℝ))
  let T := preparedSweepCutoff n r K γ R hit
  have hB : 0 < B := by unfold B preparedWitnessErrorScale exceptionalCutNormBudget; positivity
  have ha : 0 < a := by
    unfold a regularCutTilt
    exact div_pos (Real.log_pos (by norm_num)) (by positivity)
  have ht : 0 < tol := by unfold tol; positivity
  have he : -a*T+u = -Real.log (B/tol) := by
    change -a*((u+Real.log (B/tol))/a)+u = _
    field_simp [ha.ne']
    ring
  change B * Real.exp (-a*T+u) = tol
  rw [he,Real.exp_neg,Real.exp_log (div_pos hB ht)]
  field_simp

variable {H N : Type*} [Fintype H] [DecidableEq H] [Fintype N] [DecidableEq N]
variable {n m : ℕ}

/-- The calibrated spectral search and fresh validation run on independent
selected-center draws. The cluster representation and its witness enter the
proof of the single-trial probability, and are absent from the trial inputs. -/
theorem rationalPreparedDNFTrials_failure_of_fiber_of_rank (e : H ⊕ Fin n ≃ Fin (m+1)) (head : Cube H)
    (C : N → Conjunction (Fin n)) (U : Finset N) {s r k : ℕ} (hs : Fintype.card N ≤ s) (hr : 0 < r) (hk : Fintype.card H ≤ k)
    {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ (C i).support)).card ≤ r)
    (f : Cube (Fin (m+1)) → ℚ) (hf : IsBounded (realCast f))
    (adj : Fin (m+1) → Fin (m+1) → Prop) (bag : Fin (m+1) → Finset (Fin (m+1)))
    (hself : ∀ v, v ∈ bag v) (hbag : ∀ u v, adj u v → v ∈ bag u)
    (hedge : γ/2 ≤ correlation (fun x => realCast f (joinCube e head x)) (preparedDNFMasked C U r γ (tailGraph e adj)))
    (d K : ℕ) (hdeg : ∀ u, Fintype.card {v // bagIntersects bag u v} ≤ d)
    {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) (hqsmall : 4*q*d ≤ 1/2) (hK : 0 < K)
    (hcap : ((m+1:ℕ):ℝ)*q*dyadicMass K ≤ (dyadicMass k*γ)/(16*preparedWitnessNormBudget r γ (4/q)))
    (hit norm : ℚ) (hhit : 0 < (hit:ℝ)) (hγhit : (hit:ℝ) ≤ dyadicMass k*γ/8)
    (hNorm : preparedWitnessNormBudget r γ (4/q) ≤ (norm:ℝ))
    (rank : ℕ) (hRank : preparedWitnessRank s r γ (preparedSweepCutoff (m+1) r K γ (4/q) hit) ≤ rank)
    (a : ℕ) {samples blocks : ℕ} (hsamples : 0 < samples) (hblocks : 0 < blocks)
    (hsize : 64 / (((hit:ℝ)/(norm:ℝ))^2/64/2)^2 ≤ (samples:ℝ)) :
    let R := 4/q
    let σ := 5*(dyadicMass k*γ)/(16*preparedWitnessNormBudget r γ R)
    let Seed := RationalSweepSeed m rank (8*(hit/norm))
    let centers := Law.pi (fun _ : Fin (m+1) => dnfCenterLaw q hq.le hq₁)
    let μ := centers.prod (trialUniformLaw Seed)
    let order (draw : Fin (m+1) → Bool) :=
      (executableBagOrder bag (Finset.univ.filter (fun v => draw v = true))).symm
    let δ : ℚ := (hit/norm)^2/64
    let weak (z : (Fin (m+1) → Bool) × Seed) := rationalSpectralWeak m rank (8*(hit/norm)) (order z.1) f z.2
    let valLaw := trialUniformLaw (Samples (Samples (Cube (Fin (m+1))) samples) blocks)
    ((sampleLaw μ a).prod valLaw).expect (indicator (fun z =>
      correlation (realCast f) (realCast (rationalValidatedTrials weak f δ a samples blocks z.1 z.2)) <
        (δ:ℝ)/2)) ≤ (1-3*σ/4)^a+(a:ℝ)*(19/32:ℝ)^blocks := by
  let R := 4/q
  let σ := 5*(dyadicMass k*γ)/(16*preparedWitnessNormBudget r γ R)
  let T := preparedSweepCutoff (m+1) r K γ R hit
  let order (draw : Fin (m+1) → Bool) :=
    (executableBagOrder bag (Finset.univ.filter (fun v => draw v = true))).symm
  let centers := Law.pi (fun _ : Fin (m+1) => dnfCenterLaw q hq.le hq₁)
  let good (draw : Fin (m+1) → Bool) :=
    preparedOrderGood (realCast f) (Fintype.card N) r K γ R (dyadicMass k*γ/8) (order draw)
  have hR : 1 ≤ R := (le_div_iff₀ hq).mpr (by linarith)
  have hγnorm : (hit:ℝ) ≤ (norm:ℝ) := by
    have h := mul_le_mul_of_nonneg_right (dyadicMass_le_one k) hγ.le
    have hN := preparedWitnessNorm_ge_one r γ R hR
    linarith
  have hgood : σ ≤ centers.expect (indicator good) :=
    preparedGoodOrders_probability e head C U hr hk hγ hγ₁ hread (realCast f) hf
      adj bag hself hbag hedge d K hdeg hq hq₁ hqsmall hK hcap
  have hW (z : Fin (m+1) → Bool) (hz : good z) :
      ∃ witness : Cube (Fin (m+1)) → ℝ,
        l2Norm witness ≤ (norm:ℝ) ∧ (hit:ℝ) ≤ correlation (realCast f) witness ∧
        HasLowRankCuts (order z) witness rank ((hit:ℝ)/(16*((m+1:ℕ):ℝ))) := by
    obtain ⟨v,hn,he,hcut⟩ := hz
    refine ⟨v,hn.trans hNorm,hγhit.trans he,?_⟩
    have hh := hcut T
    rw [preparedSweepCutoff_budget (Nat.succ_pos m) hr K γ R hR hhit] at hh
    intro j hj hj'
    obtain ⟨M,hM,hErr⟩ := hh j hj hj'
    refine ⟨M,hM.trans (le_trans ?_ hRank),hErr⟩
    unfold preparedWitnessRank
    gcongr
  exact rationalValidatedSpectralOrders_failure centers order f hf hit norm hhit hγnorm good hgood hW a hsamples hblocks hsize

theorem rationalPreparedDNFTrials_failure_of_fiber (e : H ⊕ Fin n ≃ Fin (m+1)) (head : Cube H)
    (C : N → Conjunction (Fin n)) (U : Finset N) {s r k : ℕ} (hs : Fintype.card N ≤ s) (hr : 0 < r) (hk : Fintype.card H ≤ k)
    {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ (C i).support)).card ≤ r)
    (f : Cube (Fin (m+1)) → ℚ) (hf : IsBounded (realCast f))
    (adj : Fin (m+1) → Fin (m+1) → Prop) (bag : Fin (m+1) → Finset (Fin (m+1)))
    (hself : ∀ v, v ∈ bag v) (hbag : ∀ u v, adj u v → v ∈ bag u)
    (hedge : γ/2 ≤ correlation (fun x => realCast f (joinCube e head x)) (preparedDNFMasked C U r γ (tailGraph e adj)))
    (d K : ℕ) (hdeg : ∀ u, Fintype.card {v // bagIntersects bag u v} ≤ d)
    {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) (hqsmall : 4*q*d ≤ 1/2) (hK : 0 < K)
    (hcap : ((m+1:ℕ):ℝ)*q*dyadicMass K ≤ (dyadicMass k*γ)/(16*preparedWitnessNormBudget r γ (4/q)))
    (hit norm : ℚ) (hhit : 0 < (hit:ℝ)) (hγhit : (hit:ℝ) ≤ dyadicMass k*γ/8)
    (hNorm : preparedWitnessNormBudget r γ (4/q) ≤ (norm:ℝ))
    (a : ℕ) {samples blocks : ℕ} (hsamples : 0 < samples) (hblocks : 0 < blocks)
    (hsize : 64 / (((hit:ℝ)/(norm:ℝ))^2/64/2)^2 ≤ (samples:ℝ)) :
    let R := 4/q
    let σ := 5*(dyadicMass k*γ)/(16*preparedWitnessNormBudget r γ R)
    let T := preparedSweepCutoff (m+1) r K γ R hit
    let rank := preparedWitnessRank s r γ T
    let Seed := RationalSweepSeed m rank (8*(hit/norm))
    let centers := Law.pi (fun _ : Fin (m+1) => dnfCenterLaw q hq.le hq₁)
    let μ := centers.prod (trialUniformLaw Seed)
    let order (draw : Fin (m+1) → Bool) :=
      (executableBagOrder bag (Finset.univ.filter (fun v => draw v = true))).symm
    let δ : ℚ := (hit/norm)^2/64
    let weak (z : (Fin (m+1) → Bool) × Seed) := rationalSpectralWeak m rank (8*(hit/norm)) (order z.1) f z.2
    let valLaw := trialUniformLaw (Samples (Samples (Cube (Fin (m+1))) samples) blocks)
    ((sampleLaw μ a).prod valLaw).expect (indicator (fun z =>
      correlation (realCast f) (realCast (rationalValidatedTrials weak f δ a samples blocks z.1 z.2)) <
        (δ:ℝ)/2)) ≤ (1-3*σ/4)^a+(a:ℝ)*(19/32:ℝ)^blocks :=
  rationalPreparedDNFTrials_failure_of_fiber_of_rank e head C U hs hr hk hγ hγ₁ hread f hf adj bag
    hself hbag hedge d K hdeg hq hq₁ hqsmall hK hcap hit norm hhit hγhit hNorm _ le_rfl
    a hsamples hblocks hsize

end
end LeanPapers.LowRankCuts
