import LeanPapers.LowRankCuts.PreparedWitnessRank

/-! Probability of good orders for the actual prepared full-cube witness. -/

namespace LeanPapers.LowRankCuts
open scoped BigOperators Classical
open LeanPapers.DirectSums.Risk (Law)
noncomputable section

def dnfCenterLaw (q : ℝ) (hq : 0 ≤ q) (hq₁ : q ≤ 1) : Law Bool where
  mass b := if b then q else 1-q
  mass_nonneg b := by cases b <;> simp [hq,sub_nonneg.mpr hq₁]
  sum_mass := by simp

private theorem option_isSome_centerLaw {P : Type*} [Fintype P] (p : Law (Option P))
    {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) (h : p.mass none = 1-q) :
    p.map Option.isSome = dnfCenterLaw q hq hq₁ := by
  let q' := p.map Option.isSome
  have hfalse : q'.mass false = 1-q := by
    unfold q' Law.map
    dsimp only
    rw [Fintype.sum_option]
    simp [h]
  have htrue : q'.mass true = q := by
    have hs := q'.sum_mass
    rw [Fintype.sum_bool,hfalse] at hs
    linarith
  apply Law.ext
  funext x
  cases x
  · exact hfalse
  · exact htrue

private theorem score_le_norm {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f v : Ω → ℝ) (hf : IsBounded f) :
    correlation f v ≤ l2Norm v := by
  have hnorm : l2Norm f ≤ 1 := by
    unfold l2Norm l2Sq
    rw [← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    refine (average_mono ?_).trans_eq (average_const (Ω := Ω) 1)
    intro x
    simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg (f x)) zero_le_one).mpr (hf x)
  exact (le_abs_self _).trans ((abs_correlation_le f v).trans
    (by simpa using mul_le_mul_of_nonneg_right hnorm (Real.sqrt_nonneg _)))

def preparedOrderGood {n : ℕ} (f : Cube (Fin n) → ℝ) (s r K : ℕ) (γ R hit : ℝ)
    (order : Equiv.Perm (Fin n)) : Prop :=
  ∃ witness : Cube (Fin n) → ℝ,
    l2Norm witness ≤ preparedWitnessNormBudget r γ R ∧ hit ≤ correlation f witness ∧
      ∀ T : ℝ, HasLowRankCuts order witness (preparedWitnessRank s r γ T)
        (preparedWitnessErrorScale r γ R * Real.exp (-regularCutTilt r*T + preparedWitnessErrorOffset r K γ))

variable {H N : Type*} [Fintype H] [DecidableEq H] [Fintype N] [DecidableEq N]
variable {n m : ℕ}

/-- The center-only experiment yields a good executable order. This uses
the same witness in expectation, norm, and every cut of the sampled order. -/
theorem preparedGoodOrders_probability (e : H ⊕ Fin n ≃ Fin (m+1)) (head : Cube H)
    (C : N → Conjunction (Fin n)) (U : Finset N) {r k : ℕ} (hr : 0 < r) (hk : Fintype.card H ≤ k)
    {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ (C i).support)).card ≤ r)
    (f : Cube (Fin (m+1)) → ℝ) (hf : IsBounded f)
    (adj : Fin (m+1) → Fin (m+1) → Prop) (bag : Fin (m+1) → Finset (Fin (m+1)))
    (hself : ∀ v, v ∈ bag v) (hbag : ∀ u v, adj u v → v ∈ bag u)
    (hedge : γ/2 ≤ correlation (fun x => f (joinCube e head x))
      (preparedDNFMasked C U r γ (tailGraph e adj)))
    (d K : ℕ) (hdeg : ∀ u, Fintype.card {v // bagIntersects bag u v} ≤ d)
    {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) (hqsmall : 4*q*d ≤ 1/2) (hK : 0 < K)
    (hcap : ((m+1:ℕ):ℝ)*q*dyadicMass K ≤ (dyadicMass k*γ)/(16*preparedWitnessNormBudget r γ (4/q))) :
    let R := 4/q
    let α := dyadicMass k*γ
    let centers := Law.pi (fun _ : Fin (m+1) => dnfCenterLaw q hq.le hq₁)
    5*α/(16*preparedWitnessNormBudget r γ R) ≤ centers.expect (indicator (fun draw : Fin (m+1) → Bool =>
      preparedOrderGood f (Fintype.card N) r K γ R (α/8)
        (executableBagOrder bag (Finset.univ.filter (fun v => draw v = true))).symm)) := by
  let R := 4/q
  let B := preparedWitnessNormBudget r γ R
  let α := dyadicMass k*γ
  obtain ⟨mass, mark,hn,hs,hnone,hmnone,hmarks,hmom⟩ := exists_root_of_unity_marker r q hq hq₁
  let P := Option (Fin (2*r+1))
  let p : Law P := ⟨mass, hn, hs⟩
  let score (σ : Fin (m+1) → P) := correlation f
    (preparedLiftedWitness e head C U r γ R adj (fun v => mark (σ v) / (R:ℂ)))
  have hR : 1 ≤ R := (le_div_iff₀ hq).mpr (by linarith)
  have hα : 0 < α := mul_pos (dyadicMass_pos k) hγ
  have hnorm (σ : Fin (m+1) → P) :
      l2Norm (preparedLiftedWitness e head C U r γ R adj (fun v => mark (σ v) / (R:ℂ))) ≤ B :=
    preparedLiftedWitness_norm e head C U hr hγ hγ₁ R hR hread adj _ (fun v => hmarks (σ v))
  have hsCap (σ : Fin (m+1) → P) : score σ ≤ B := (score_le_norm f _ hf).trans (hnorm σ)
  have hexp := preparedLiftedWitness_expect e head C U r γ R (by positivity : 0 < R).ne'
    hread adj f p mark hmom
  have hscore : α/2 ≤ (Law.pi (fun _ : Fin (m+1) => p)).expect score := by
    change _ ≤ (Law.pi (fun _ : Fin (m+1) => p)).expect (fun σ =>
      correlation f (preparedLiftedWitness e head C U r γ R adj (fun v => mark (σ v) / (R:ℂ))))
    rw [hexp]
    calc
      _ = dyadicMass k*(γ/2) := by unfold α; ring
      _ ≤ dyadicMass (Fintype.card H)*(γ/2) :=
        mul_le_mul_of_nonneg_right (dyadicMass_antitone hk) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hedge (dyadicMass_pos _).le
  let good := preparedOrderGood f (Fintype.card N) r K γ R (α/8)
  have hh := sampled_bag_good_order_probability bag p Option.isSome hq.le
    (option_marker_selection_mass p hnone) d hdeg hqsmall K hK score
    (preparedWitnessNorm_positive r γ R hR) hα hsCap hscore hcap
    (executableBagOrder bag) good
  have hgood (σ : Fin (m+1) → P) :
      let sel := Finset.univ.filter (fun u => (σ u).isSome = true)
      (∀ b : BagComponent bag sel, (bagComponentCenters bag sel b).card ≤ K) →
        α/8 ≤ score σ → good (executableBagOrder bag sel).symm := by
    let sel := Finset.univ.filter (fun u => (σ u).isSome = true)
    dsimp only
    intro hsize hscore
    let marks := fun v => mark (σ v) / (R:ℂ)
    have hsel (v : Fin (m+1)) (hv : marks v ≠ 0) : v ∈ sel := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      cases he : σ v with
      | none => exact (hv (by simp [marks,he,hmnone])).elim
      | some a => rfl
    exact ⟨preparedLiftedWitness e head C U r γ R adj marks, hnorm σ, hscore,
      preparedLiftedWitness_rank e head C U hr hγ hγ₁ R hR hread adj bag hself hbag sel marks
        hsel (fun v => hmarks (σ v)) K hsize (executableBagOrder bag sel) (executableBagOrder_contiguous bag sel)⟩
  specialize hh hgood
  dsimp only at hh ⊢
  rwa [option_isSome_centerLaw p hq.le hq₁ hnone] at hh

end
end LeanPapers.LowRankCuts
