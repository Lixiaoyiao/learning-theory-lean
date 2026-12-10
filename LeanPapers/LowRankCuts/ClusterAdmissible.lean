import LeanPapers.LowRankCuts.DependentMoments

/-! The Fourier envelope of the centered OR of a cluster (Definition B.6). -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical

noncomputable section

variable {I A : Type*} [Fintype I] [DecidableEq I] [DecidableEq A]

private theorem abs_walsh (s x : Cube I) : |walsh s x| = 1 := by
  unfold walsh
  rw [Finset.abs_prod]
  apply Finset.prod_eq_one
  intro i _
  cases hs : s i <;> cases hx : x i <;> norm_num [hs, hx, walshBit, bitValue]

/-- The Fourier coefficient of a literal conjunction vanishes off its
support, and its absolute value is bounded by the activation mass. -/
theorem conjunction_coeff_le_envelope (c : Conjunction I) (s : Cube I) :
    |walshCoeff (indicator c.holds) s| ≤ envelopeCoeff c.support s := by
  by_cases hs : modeWithin c.support s
  · unfold envelopeCoeff
    rw [if_pos hs]
    refine (abs_average_le _).trans_eq ?_
    have he (x : Cube I) : |indicator c.holds x * walsh s x| = indicator c.holds x := by
      rw [abs_mul, abs_walsh, mul_one]
      unfold indicator
      split <;> norm_num
    simp only [he, conjunction_mass]
  · unfold modeWithin at hs
    push Not at hs
    obtain ⟨i, hi, hnot⟩ := hs
    have he (x : Cube I) : c.holds (flipBit i x) ↔ c.holds x := by
      unfold Conjunction.holds
      constructor <;> intro h j hj <;>
        have hn : j ≠ i := fun h => hnot (h ▸ hj)
      · simpa only [flipBit_of_ne hn] using h j hj
      · rw [flipBit_of_ne hn]; exact h j hj
    have hz : queryDerivative i (indicator c.holds) = fun _ => 0 := by
      funext x
      unfold queryDerivative indicator
      rw [he, sub_self, zero_div]
    have hw := walshCoeff_queryDerivative i (indicator c.holds) s
    rw [if_pos hi, hz] at hw
    have hzero : walshCoeff (fun _ : Cube I => 0) s = 0 := by
      simp [walshCoeff, correlation, average_const]
    rw [← hw, hzero, abs_zero]
    unfold envelopeCoeff
    split <;> positivity

def jointHolds (C : A → Conjunction I) (U : Finset A) (x : Cube I) : Prop :=
  ∀ t ∈ U, (C t).holds x

def clusterUnion (C : A → Conjunction I) (U : Finset A) : Finset I := U.biUnion (fun t => (C t).support)

omit [DecidableEq A] in
theorem joint_coeff_le_envelope (C : A → Conjunction I) (U : Finset A) (s : Cube I) :
    |walshCoeff (indicator (jointHolds C U)) s| ≤ envelopeCoeff (clusterUnion C U) s := by
  by_cases h : ∃ x, jointHolds C U x
  · obtain ⟨x, hx⟩ := h
    let c : Conjunction I := ⟨clusterUnion C U, x⟩
    have he : jointHolds C U = c.holds := by
      funext y
      apply propext
      constructor
      · intro hy i hi
        obtain ⟨t, ht, hi'⟩ := Finset.mem_biUnion.mp hi
        exact (hy t ht i hi').trans (hx t ht i hi').symm
      · intro hy t ht i hi
        exact (hy i (Finset.mem_biUnion.mpr ⟨t, ht, hi⟩)).trans (hx t ht i hi)
    rw [he]
    exact conjunction_coeff_le_envelope c s
  · have he : indicator (jointHolds C U) = fun _ => 0 := by
      funext x
      rw [indicator, if_neg (fun hx => h ⟨x, hx⟩)]
    rw [he]
    simp only [walshCoeff, correlation, zero_mul, average_const, abs_zero]
    unfold envelopeCoeff
    split <;> positivity

def clusterOr (C : A → Conjunction I) (F : Finset A) (x : Cube I) : ℝ :=
  indicator (fun x => ∃ i ∈ F, (C i).holds x) x

def centeredCluster (C : A → Conjunction I) (F : Finset A) (x : Cube I) : ℝ :=
  let p := average (clusterOr C F)
  (clusterOr C F x - p) / (1-p)

omit [Fintype I] [DecidableEq I] in
theorem clusterOr_expansion (C : A → Conjunction I) (F : Finset A) (x : Cube I) :
    clusterOr C F x = ∑ U ∈ F.powerset.erase ∅, -((-1 : ℝ)^U.card) * indicator (jointHolds C U) x := by
  have hc : (∏ t ∈ F, (1-indicator (C t).holds x)) = 1-clusterOr C F x := by
    by_cases h : ∃ t ∈ F, (C t).holds x
    · have hh : clusterOr C F x = 1 := by rw [clusterOr, indicator, if_pos h]
      obtain ⟨t, ht, htx⟩ := h
      rw [hh, sub_self]
      exact Finset.prod_eq_zero ht (by rw [indicator, if_pos htx, sub_self])
    · have hh : clusterOr C F x = 0 := by rw [clusterOr, indicator, if_neg h]
      rw [hh, sub_zero]
      exact Finset.prod_eq_one (fun t ht => by
        rw [indicator, if_neg (fun htx => h ⟨t, ht, htx⟩), sub_zero])
  have hprod (U : Finset A) : (∏ t ∈ U, -indicator (C t).holds x) =
      (-1 : ℝ)^U.card * indicator (jointHolds C U) x := by
    rw [Finset.prod_neg]
    congr 1
    by_cases h : jointHolds C U x
    · rw [indicator, if_pos h]
      exact Finset.prod_eq_one (fun t ht => by rw [indicator, if_pos (h t ht)])
    · rw [indicator, if_neg h]
      unfold jointHolds at h
      push Not at h
      obtain ⟨t, ht, htx⟩ := h
      exact Finset.prod_eq_zero ht (by rw [indicator, if_neg htx])
  have he : (∑ U ∈ F.powerset, (-1 : ℝ)^U.card * indicator (jointHolds C U) x) = 1-clusterOr C F x := by
    simpa only [sub_eq_add_neg, hprod] using (Finset.prod_one_add (f := fun t => -indicator (C t).holds x) F).symm.trans hc
  have hremove := Finset.sum_erase_add F.powerset (fun U => (-1:ℝ)^U.card * indicator (jointHolds C U) x)
    (Finset.empty_mem_powerset F)
  have hemp : indicator (jointHolds C (∅ : Finset A)) x = 1 := by
    have hh : jointHolds C (∅ : Finset A) x := fun _ hv => (Finset.notMem_empty _ hv).elim
    rw [indicator, if_pos hh]
  simp only [Finset.card_empty, pow_zero, hemp, mul_one, he] at hremove
  simp only [neg_mul, Finset.sum_neg_distrib]
  linarith

private theorem clusterOr_coeff_le (C : A → Conjunction I) (F : Finset A) (s : Cube I) :
    |walshCoeff (clusterOr C F) s| ≤ ∑ U ∈ F.powerset.erase ∅, envelopeCoeff (clusterUnion C U) s := by
  let f (U : Finset A) := -((-1 : ℝ)^U.card)
  have he : walshCoeff (clusterOr C F) s = ∑ U ∈ F.powerset.erase ∅,
      f U * walshCoeff (indicator (jointHolds C U)) s := by
    unfold walshCoeff correlation
    have hx (x : Cube I) : clusterOr C F x * walsh s x = ∑ U ∈ F.powerset.erase ∅,
        f U * (indicator (jointHolds C U) x * walsh s x) := by
      rw [clusterOr_expansion, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun U _ => mul_assoc _ _ _)
    simp_rw [hx, average_finset_sum, average_const_mul]
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro U _
  rw [abs_mul, show |f U| = 1 by simp [f, abs_pow], one_mul]
  exact joint_coeff_le_envelope C U s

/-- Centering makes the constant mode vanish. Each remaining mode has the
envelope of the nonempty native intersections, with coefficient at most two. -/
theorem centeredCluster_admissible (C : A → Conjunction I) (F : Finset A)
    (hp : average (clusterOr C F) ≤ 1/2) (s : Cube I) :
    |walshCoeff (centeredCluster C F) s| ≤
      ∑ U ∈ F.powerset.erase ∅, 2 * envelopeCoeff (clusterUnion C U) s := by
  let p := average (clusterOr C F)
  have hden : 0 < 1-p := by dsimp [p]; linarith
  let o : Cube I := fun _ => false
  have ho (x : Cube I) : walsh o x = 1 := by simp [o, walsh, walshBit]
  have hc : walshCoeff (fun _ : Cube I => p) s =
      p * (if o = s then 1 else 0) := by
    unfold walshCoeff correlation
    rw [average_const_mul]
    have h := walsh_orthonormal o s
    simpa only [correlation, ho, one_mul] using congrArg (fun z : ℝ => p*z) h
  have he : walshCoeff (centeredCluster C F) s =
      (walshCoeff (clusterOr C F) s - walshCoeff (fun _ : Cube I => p) s) / (1-p) := by
    unfold walshCoeff correlation
    have heq (x : Cube I) : centeredCluster C F x * walsh s x =
      ((clusterOr C F x * walsh s x) - p * walsh s x) * (1-p)⁻¹ := by
      dsimp [centeredCluster, p]
      rw [div_eq_mul_inv]
      ring
    simp only [heq, average_mul_const, average_sub, div_eq_mul_inv]
  rw [he, hc]
  by_cases hs : o = s
  · subst s
    have hzero : walshCoeff (clusterOr C F) o = p := by simp [walshCoeff, correlation, ho, p]
    simp only [hzero, if_true, mul_one, sub_self, zero_div, abs_zero]
    exact Finset.sum_nonneg (fun U _ => by unfold envelopeCoeff; split <;> positivity)
  · rw [if_neg hs, mul_zero, sub_zero, abs_div, abs_of_pos hden, ← Finset.mul_sum]
    apply (div_le_iff₀ hden).mpr
    have hmass := clusterOr_coeff_le C F s
    have hnonneg : 0 ≤ ∑ U ∈ F.powerset.erase ∅, envelopeCoeff (clusterUnion C U) s :=
      Finset.sum_nonneg (fun U _ => by unfold envelopeCoeff; split <;> positivity)
    have h₀ : 0 ≤ 1/2 - p := by dsimp [p]; linarith
    nlinarith [mul_nonneg hnonneg h₀]

/-- Masks and phase factors of modulus at most one preserve the concrete
cluster envelope, including at the constant mode. -/
theorem maskedCluster_admissible (C : A → Conjunction I) (F : Finset A)
    (hp : average (clusterOr C F) ≤ 1/2) (mask : Cube I → ℂ) (hm : ∀ s, ‖mask s‖ ≤ 1)
    (s : Cube I) :
    ‖mask s * (walshCoeff (centeredCluster C F) s : ℂ)‖ ≤
      ∑ U ∈ F.powerset.erase ∅, 2 * envelopeCoeff (clusterUnion C U) s := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right (hm s) (abs_nonneg _)).trans ?_
  rw [one_mul]
  exact centeredCluster_admissible C F hp s

variable {J : Type*} [Fintype J]

omit [Fintype I] in
/-- Grouping disjoint native term families into clusters preserves the read
count of the union of supports for each coordinate. -/
theorem clusterUnion_read_le (C : A → Conjunction I) (terms : J → Finset A)
    (hdisj : ∀ i j, i ≠ j → Disjoint (terms i) (terms j)) (v : I) :
    (Finset.univ.filter (fun i => v ∈ clusterUnion C (terms i))).card ≤
      ((Finset.univ.biUnion terms).filter (fun t => v ∈ (C t).support)).card := by
  classical
  let F := Finset.univ.filter (fun i => v ∈ clusterUnion C (terms i))
  have hw (j : ↥F) : ∃ t ∈ terms j.1, v ∈ (C t).support :=
    Finset.mem_biUnion.mp (Finset.mem_filter.mp j.2).2
  choose g hgt hgv using hw
  let e : ↥F ↪ A := ⟨g, fun i j he => by
    apply Subtype.ext
    by_contra hne
    exact (Finset.disjoint_left.mp (hdisj i.1 j.1 hne)) (hgt i) (he ▸ hgt j)⟩
  have hs : F.attach.map e ⊆ (Finset.univ.biUnion terms).filter (fun t => v ∈ (C t).support) := by
    intro t ht
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨j.1, Finset.mem_univ _, hgt j⟩, hgv j⟩
  simpa only [Finset.card_map, Finset.card_attach] using Finset.card_le_card hs

/-- Apply the dependent-edge moment bound to actual centered, masked
clusters of native conjunctions. The graph inputs are degree and pairwise
union-width bounds, and the read assumption is on the native term family. -/
theorem dependent_maskedCluster_fourthMoment_le {n r : ℕ} (hr : 0 < r)
    (C : A → Conjunction (Fin n)) (terms : J → Finset A)
    (hdisj : ∀ i j, i ≠ j → Disjoint (terms i) (terms j))
    (hread : ∀ v, ((Finset.univ.biUnion terms).filter (fun i => v ∈ (C i).support)).card ≤ r)
    (hp : ∀ i, average (clusterOr C (terms i)) ≤ 1/2)
    (mask : J → Cube (Fin n) → ℂ) (hm : ∀ i s, ‖mask i s‖ ≤ 1)
    (F : Finset (Finset J)) (E : Finset (J × J)) (hdist : ∀ e ∈ E, e.1 ≠ e.2)
    (hF : ∀ U ∈ F, ∃ e ∈ E, e.1 ∈ U ∧ e.2 ∈ U)
    (w : J → ℝ) {M L p q g D W : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hcap : ∀ i, 2 * ((terms i).powerset.erase ∅).card ≤ M)
    (hmass : (∑ i, ∑ U ∈ (terms i).powerset.erase ∅, ((2 : ℝ)^(clusterUnion C U).card)⁻¹) ≤ L)
    (hW : ∀ i, W ≤ w i) (hpq : p.HolderConjugate q) (hg : p < g)
    (hdeg : ∀ i, ((E.filter (fun e => e.1 = i)).card : ℝ) ≤ D*w i)
    (hgain : ∀ e ∈ E, ∀ U ∈ (terms e.1).powerset.erase ∅, ∀ V ∈ (terms e.2).powerset.erase ∅,
      g*w e.1 ≤ ((clusterUnion C U ∪ clusterUnion C V).card : ℝ)) :
    let β := Real.log 2 * (g/p - 1)
    let a := fun i s => mask i s * (walshCoeff (centeredCluster C (terms i)) s : ℂ)
    average (fun x => ‖clusterPolynomial F (fun i => complexWalshExpansion (a i)) x‖ ^ 4) ≤
      (Real.exp (L * (Real.exp ((r : ℝ) * ((4*q)*M)) - 1) / (r : ℝ)))^(1/q) *
        ((M^2 * D * (2/β) * Real.exp (-(β/2)*W)) * ∑ i, Real.exp (-(Real.log 2)*w i)) := by
  let K (i : J) := ↥((terms i).powerset.erase ∅)
  let B (i : J) (U : K i) := clusterUnion C U.1
  let c (i : J) (_ : K i) : ℝ := 2
  let a (i : J) (s : Cube (Fin n)) := mask i s * (walshCoeff (centeredCluster C (terms i)) s : ℂ)
  let S (i : J) := clusterUnion C (terms i)
  have ha (i : J) (s : Cube (Fin n)) : ‖a i s‖ ≤ ∑ U, c i U * envelopeCoeff (B i U) s := by
    rw [Finset.univ_eq_attach]
    change ‖a i s‖ ≤ ∑ U ∈ ((terms i).powerset.erase ∅).attach,
      (fun U : Finset A => 2 * envelopeCoeff (clusterUnion C U) s) U.1
    exact (maskedCluster_admissible C (terms i) (hp i) (mask i) (hm i) s).trans_eq
      (Finset.sum_attach _ (fun U => 2 * envelopeCoeff (clusterUnion C U) s)).symm
  have hsub (i : J) (U : K i) : B i U ⊆ S i := by
    intro v hv
    obtain ⟨t, ht, htv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_biUnion.mpr ⟨t,
      Finset.mem_powerset.mp (Finset.mem_erase.mp U.2).2 ht, htv⟩
  have hcap' (i : J) : (∑ U, c i U) ≤ M := by
    simpa [c, nsmul_eq_mul, K, mul_comm] using hcap i
  have hmass' : (∑ i, ∑ U, ((2:ℝ)^(B i U).card)⁻¹) ≤ L := by
    have he (i : J) : (∑ U, ((2:ℝ)^(B i U).card)⁻¹) =
        ∑ U ∈ (terms i).powerset.erase ∅, ((2:ℝ)^(clusterUnion C U).card)⁻¹ := by
      rw [Finset.univ_eq_attach]
      exact Finset.sum_attach _ (fun U => ((2:ℝ)^(clusterUnion C U).card)⁻¹)
    simpa only [he] using hmass
  exact dependent_cluster_fourthMoment_le hr B c (fun _ _ => zero_le_two) a ha F E hdist hF S hsub
    (fun v => (clusterUnion_read_le C terms hdisj v).trans (hread v)) w hM hD hcap' hW hmass' hpq hg hdeg
    (fun e he U V => hgain e he U.1 U.2 V.1 V.2)

/-- The uniform fourth-moment estimate of B.8 for native centered clusters,
with arbitrary retained subfamilies and any masks of modulus at most one. -/
theorem maskedCluster_fourthMoment_le {n r : ℕ} (hr : 0 < r)
    (C : A → Conjunction (Fin n)) (terms : J → Finset A)
    (hdisj : ∀ i j, i ≠ j → Disjoint (terms i) (terms j))
    (hread : ∀ v, ((Finset.univ.biUnion terms).filter (fun i => v ∈ (C i).support)).card ≤ r)
    (hp : ∀ i, average (clusterOr C (terms i)) ≤ 1/2)
    (mask : J → Cube (Fin n) → ℂ) (hm : ∀ i s, ‖mask i s‖ ≤ 1)
    (F : Finset (Finset J)) {M L : ℝ} (hM : 0 ≤ M)
    (hcap : ∀ i, 2 * ((terms i).powerset.erase ∅).card ≤ M)
    (hmass : (∑ i, ∑ U ∈ (terms i).powerset.erase ∅, ((2 : ℝ)^(clusterUnion C U).card)⁻¹) ≤ L) :
    let a := fun i s => mask i s * (walshCoeff (centeredCluster C (terms i)) s : ℂ)
    average (fun x => ‖clusterPolynomial F (fun i => complexWalshExpansion (a i)) x‖ ^ 4) ≤
      Real.exp (L * (Real.exp ((r : ℝ) * (4*M)) - 1) / (r : ℝ)) := by
  let K (i : J) := ↥((terms i).powerset.erase ∅)
  let B (i : J) (U : K i) := clusterUnion C U.1
  let c (i : J) (_ : K i) : ℝ := 2
  let a (i : J) (s : Cube (Fin n)) := mask i s * (walshCoeff (centeredCluster C (terms i)) s : ℂ)
  let S (i : J) := clusterUnion C (terms i)
  have ha (i : J) (s : Cube (Fin n)) : ‖a i s‖ ≤ ∑ U, c i U * envelopeCoeff (B i U) s := by
    rw [Finset.univ_eq_attach]
    exact (maskedCluster_admissible C (terms i) (hp i) (mask i) (hm i) s).trans_eq
      (Finset.sum_attach _ (fun U => 2 * envelopeCoeff (clusterUnion C U) s)).symm
  have hsub (i : J) (U : K i) : B i U ⊆ S i := by
    intro v hv
    obtain ⟨t, ht, htv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_powerset.mp (Finset.mem_erase.mp U.2).2 ht, htv⟩
  have hcap' (i : J) : (∑ U, c i U) ≤ M := by
    simpa [c, nsmul_eq_mul, K, mul_comm] using hcap i
  have hmass' : (∑ i, ∑ U, ((2:ℝ)^(B i U).card)⁻¹) ≤ L := by
    have he (i : J) : (∑ U, ((2:ℝ)^(B i U).card)⁻¹) =
        ∑ U ∈ (terms i).powerset.erase ∅, ((2:ℝ)^(clusterUnion C U).card)⁻¹ := by
      rw [Finset.univ_eq_attach]
      exact Finset.sum_attach _ (fun U => ((2:ℝ)^(clusterUnion C U).card)⁻¹)
    simpa only [he] using hmass
  exact cluster_fourthMoment_le hr B c (fun _ _ => zero_le_two) a ha F S hsub
    (fun v => (clusterUnion_read_le C terms hdisj v).trans (hread v)) hM hcap' hmass'

end
end LeanPapers.LowRankCuts
