import LeanPapers.LowRankCuts.SplitGrid
import LeanPapers.LowRankCuts.PositionCut
import LeanPapers.LowRankCuts.MarkedCutOrder

/-! The concrete lifted witness with the short and exceptional budgets filled in. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical Matrix

noncomputable section

variable {I A N E J : Type*} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq N] [Fintype E] [Fintype J]

def splitGridRegularProduct {s : ℕ} (g : J → Cube I → ℂ) (k : RootGridIndex s) (x : Cube I) : ℂ :=
  ∏ j, (1-rootGridNode s k.1*rootGridNode s k.2*g j x)

def splitGridProduct {s : ℕ} (native : N → Conjunction I) (exceptional : E → Finset N)
    (g : J → Cube I → ℂ) (k : RootGridIndex s) (x : Cube I) : ℂ :=
  (∏ i, (1-rootGridNode s k.1*(centeredCluster native (exceptional i) x : ℂ))) *
    splitGridRegularProduct g k x

def liftedSplitGridWitness (s : ℕ) (head : Conjunction I)
    (short : A → Conjunction I) (ℓ₀ ℓ : ℕ) (R : ℝ) (a₀ : ℂ)
    (native : N → Conjunction I) (exceptional : E → Finset N) (g : J → Cube I → ℂ) (x : Cube I) : ℝ :=
  indicator head.holds x *
    (gridWitness ℓ R a₀ (fun x => (shortConjunctionPolynomial short ℓ₀ x : ℂ))
      (splitGridProduct native exceptional g : RootGridIndex s → Cube I → ℂ) x).re

omit [DecidableEq N] in
/-- The short-term budget and a moment bound on the full split grid bound the
norm of the lifted real witness, including the actual head indicator. -/
theorem liftedSplitGridWitness_norm_le {s : ℕ} (head : Conjunction I)
    (short : A → Conjunction I) (ℓ₀ ℓ : ℕ)
    (hshort : average (fun x => ((∏ i, (1-indicator (short i).holds x)) -
      shortConjunctionPolynomial short ℓ₀ x)^4) ≤ 1)
    (R : ℝ) (hR : 1 ≤ R) (a₀ : ℂ) (ha₀ : ‖a₀‖ ≤ 1)
    (native : N → Conjunction I) (exceptional : E → Finset N) (g : J → Cube I → ℂ)
    (B : ℝ) (hB : 0 ≤ B)
    (hG : ∀ k : RootGridIndex s, average (fun x => ‖splitGridProduct native exceptional g k x‖^4) ≤ B^4) :
    l2Norm (liftedSplitGridWitness s head short ℓ₀ ℓ R a₀ native exceptional g) ≤
      1 + 4 * (((ℓ:ℝ)+1)^2*R^ℓ) * B := by
  let F := gridWitness ℓ R a₀ (fun x => (shortConjunctionPolynomial short ℓ₀ x : ℂ))
    (splitGridProduct native exceptional g : RootGridIndex s → Cube I → ℂ)
  have hm : l2Norm (liftedSplitGridWitness s head short ℓ₀ ℓ R a₀ native exceptional g) ≤
      l2Norm (fun x => (F x).re) := by
    apply Real.sqrt_le_sqrt
    apply average_mono
    intro x
    change (indicator head.holds x * (F x).re)^2 ≤ (F x).re^2
    rcases conjunction_indicator_cases head x with hx | hx <;> simp [hx, sq_nonneg]
  refine hm.trans ((l2Norm_realPart_le F).trans ?_)
  exact gridWitness_norm_le ℓ R hR a₀ ha₀ _ (shortConjunctionPolynomial_L4_le_two short ℓ₀ hshort)
    _ B hB (fun k => complexL4Norm_le_of_fourthMoment _ hB (hG k))

def shortCutRankBudget (count degree : ℕ) : ℕ :=
  ⌈Real.exp (Real.log ((count:ℝ)+1)*degree+1)⌉₊

def exceptionalCutRankBudget (count r degree : ℕ) : ℕ :=
  ⌈Real.exp (Real.log ((count:ℝ)*(1+2^r)+1)*degree+1)⌉₊

def exceptionalCutNormBudget (count degree : ℕ) : ℝ :=
  Real.exp (Real.log ((count:ℝ)+1)*degree+1)

/-- At a fixed cut, attach the concrete short-factor and exceptional-factor
budgets to the uniform regular-product approximants. The output is for
the original, untrimmed-grid witness, lifted by the actual head indicator. -/
theorem liftedSplitGridWitness_cut_certificate {s : ℕ} (hs : Fintype.card E + Fintype.card J ≤ s)
    (head : Conjunction I) (short : A → Conjunction I) (ℓ₀ ℓ r : ℕ)
    (hshort : average (fun x => ((∏ i, (1-indicator (short i).holds x)) - shortConjunctionPolynomial short ℓ₀ x)^4) ≤ 1)
    (R : ℝ) (hR : 1 ≤ R) (a₀ : ℂ) (ha₀ : ‖a₀‖ ≤ 1)
    (native : N → Conjunction I) (exceptional : E → Finset N)
    (hcount : ∀ i, (exceptional i).card ≤ r) (hp : ∀ i, average (clusterOr native (exceptional i)) ≤ 1/2)
    (g : J → Cube I → ℂ) (L : Finset I) {q : ℕ} {Btail : ℝ} (ht : 0 ≤ Btail)
    (hreg : ∀ k : RootGridIndex s, ∃ M : Matrix (Cube ↥L) (Cube ↥(Lᶜ)) ℂ,
      M.rank ≤ q ∧ average (fun x => ‖splitGridRegularProduct g k x -
        M (restrictCutSides L x).1 (restrictCutSides L x).2‖^4) ≤ Btail^4) :
    ∃ M : Matrix (Cube ↥L) (Cube ↥(Lᶜ)) ℝ,
      M.rank ≤ 2+2*(s+1)^2*shortCutRankBudget (Fintype.card A) ℓ₀*
        exceptionalCutRankBudget (Fintype.card E) r ℓ*q ∧
      l2Norm (fun x => liftedSplitGridWitness s head short ℓ₀ ℓ R a₀ native exceptional g x -
        M (restrictCutSides L x).1 (restrictCutSides L x).2) ≤
        4*(((ℓ:ℝ)+1)^2*R^ℓ)*exceptionalCutNormBudget (Fintype.card E) ℓ*Btail := by
  let view := restrictCutSides L
  let P₀ := shortConjunctionMatrix short ℓ₀ L
  let G (k : RootGridIndex s) := splitGridRegularProduct g k
  let D (k : RootGridIndex s) := degreeTruncatedMatrix
    (fun i => phasedClusterCutMatrix native (exceptional i) (-rootGridNode s k.1) L) ℓ
  let Be := exceptionalCutNormBudget (Fintype.card E) ℓ
  let Lh (x : Cube ↥L) := indicator (conjunctionLeftHolds L head) x
  let Rh (y : Cube ↥(Lᶜ)) := indicator (conjunctionRightHolds L head) y
  choose C hCrank hCerr using hreg
  have hE (k : RootGridIndex s) := exceptionalClusterProduct_budget native exceptional r ℓ hcount hp
    (-rootGridNode s k.1) (by rw [norm_neg, norm_rootGridNode]) L
  have heRank (k : RootGridIndex s) : (D k).rank ≤ exceptionalCutRankBudget (Fintype.card E) r ℓ := by
    have h : ((D k).rank:ℝ) ≤ (exceptionalCutRankBudget (Fintype.card E) r ℓ:ℝ) :=
      ((hE k).1).trans (Nat.le_ceil _)
    exact_mod_cast h
  have hP : P₀.rank ≤ shortCutRankBudget (Fintype.card A) ℓ₀ := by
    have h : (P₀.rank:ℝ) ≤ (shortCutRankBudget (Fintype.card A) ℓ₀:ℝ) :=
      (shortConjunctionMatrix_rank_le short ℓ₀ L).trans (Nat.le_ceil _)
    exact_mod_cast h
  have hlift (x : Cube I) : indicator head.holds x = Lh (view x).1 * Rh (view x).2 := by
    have h := conjunction_cut_split L head (view x).1 (view x).2
    rw [show joinCutSides L (view x).1 (view x).2 = x from joinCutSides_restrict _ _] at h
    exact indicator_of_iff_and h
  have hl (x : Cube I) : |Lh (view x).1 * Rh (view x).2| ≤ 1 := by
    rw [← hlift]
    rcases conjunction_indicator_cases head x with h | h <;> norm_num [h]
  have hPxe (x : Cube I) : P₀ (view x).1 (view x).2 = (shortConjunctionPolynomial short ℓ₀ x:ℂ) := by
    simp [P₀, view, shortConjunctionMatrix]
  have hPnorm : complexL4Norm (fun x => P₀ (view x).1 (view x).2) ≤ 2 := by
    simpa only [hPxe] using shortConjunctionPolynomial_L4_le_two short ℓ₀ hshort
  have hDxe (k : RootGridIndex s) (x : Cube I) : D k (view x).1 (view x).2 =
      degreeTruncatedProduct (fun i => -(rootGridNode s k.1 * (centeredCluster native (exceptional i) x:ℂ))) ℓ := by
    simp [D, view, degreeTruncatedMatrix, phasedClusterCutMatrix, neg_mul]
  have hw (x : Cube I) : liftedSplitGridWitness s head short ℓ₀ ℓ R a₀ native exceptional g x =
      Lh (view x).1 * Rh (view x).2 *
        (gridWitness ℓ R a₀ (fun z => P₀ (view z).1 (view z).2)
          (fun k z => D k (view z).1 (view z).2*G k z) x).re := by
    simp only [liftedSplitGridWitness, hlift, hPxe, hDxe, gridWitness, G, splitGridProduct, splitGridRegularProduct]
    rw [readGrid_splitProduct_trimming hs ℓ R (fun i => (centeredCluster native (exceptional i) x:ℂ)) (fun j => g j x)]
  obtain ⟨M, hM, hErr⟩ := gridWitness_lifted_cut_certificate ℓ R hR view Lh Rh hl a₀ ha₀
    P₀ D C G hP heRank hCrank Be Btail (Real.exp_pos _).le ht (fun k x => (hE k).2 _ _) hCerr
  refine ⟨M, hM, ?_⟩
  simp only [hw]
  refine hErr.trans ?_
  have hK : 0 ≤ ((ℓ:ℝ)+1)^2*R^ℓ := mul_nonneg (sq_nonneg _) (pow_nonneg (zero_le_one.trans hR) _)
  have hBe : 0 ≤ Be := (Real.exp_pos _).le
  have hbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hPnorm (mul_nonneg zero_le_two hK)) hBe) ht
  refine hbound.trans_eq ?_
  change 2 * (((ℓ:ℝ)+1)^2*R^ℓ) * 2 * Be * Btail = 4 * (((ℓ:ℝ)+1)^2*R^ℓ) * Be * Btail
  ring

private theorem complexWalshExpansion_scale (c : ℂ) (f : Cube I → ℂ) (x : Cube I) :
    complexWalshExpansion (fun s => c*f s) x = c*complexWalshExpansion f x := by
  unfold complexWalshExpansion
  rw [Finset.mul_sum]
  simp only [mul_assoc]

/-- The grid of the actual exceptional and masked regular native clusters has
a uniform fourth moment. All cluster supports share the same read budget. -/
theorem splitGridProduct_fourthMoment {s n r : ℕ} (hr : 0 < r)
    (native : N → Conjunction (Fin n)) (exceptional : E → Finset N) (regular : J → Finset N)
    (hdisj : ∀ i j : E ⊕ J, i ≠ j → Disjoint (Sum.elim exceptional regular i) (Sum.elim exceptional regular j))
    (hread : ∀ v, ((Finset.univ.biUnion (Sum.elim exceptional regular)).filter
      (fun i => v ∈ (native i).support)).card ≤ r)
    (hp : ∀ i : E ⊕ J, average (clusterOr native (Sum.elim exceptional regular i)) ≤ 1/2)
    (mask : J → Cube (Fin n) → ℂ) (hm : ∀ i u, ‖mask i u‖ ≤ 1)
    {M L : ℝ} (hM : 0 ≤ M)
    (hcap : ∀ i : E ⊕ J, 2 * (((Sum.elim exceptional regular i).powerset.erase ∅).card : ℝ) ≤ M)
    (hmass : (∑ i : E ⊕ J, ∑ U ∈ (Sum.elim exceptional regular i).powerset.erase ∅,
      ((2 : ℝ)^(clusterUnion native U).card)⁻¹) ≤ L)
    (k : RootGridIndex s) :
    let g := fun i => complexWalshExpansion
      (fun u => mask i u * (walshCoeff (centeredCluster native (regular i)) u : ℂ))
    average (fun x => ‖splitGridProduct native exceptional g k x‖^4) ≤
      Real.exp (L * (Real.exp ((r : ℝ) * (4*M)) - 1) / (r : ℝ)) := by
  let g := fun i => complexWalshExpansion
    (fun u => mask i u * (walshCoeff (centeredCluster native (regular i)) u : ℂ))
  let terms : E ⊕ J → Finset N := Sum.elim exceptional regular
  let K (i : E ⊕ J) := ↥((terms i).powerset.erase ∅)
  let B (i : E ⊕ J) (U : K i) := clusterUnion native U.1
  let c (i : E ⊕ J) (_ : K i) : ℝ := 2
  let S (i : E ⊕ J) := clusterUnion native (terms i)
  let m : E ⊕ J → Cube (Fin n) → ℂ := Sum.elim (fun _ _ => -rootGridNode s k.1)
    (fun i u => -(rootGridNode s k.1*rootGridNode s k.2)*mask i u)
  let a (i : E ⊕ J) (u : Cube (Fin n)) :=
    m i u * (walshCoeff (centeredCluster native (terms i)) u : ℂ)
  have hm' (i : E ⊕ J) (u : Cube (Fin n)) : ‖m i u‖ ≤ 1 := by
    cases i with
    | inl i => simp [m, norm_rootGridNode]
    | inr i => simpa [m, norm_rootGridNode] using hm i u
  have ha (i : E ⊕ J) (u : Cube (Fin n)) : ‖a i u‖ ≤ ∑ U, c i U * envelopeCoeff (B i U) u := by
    rw [Finset.univ_eq_attach]
    change ‖a i u‖ ≤ ∑ U ∈ ((terms i).powerset.erase ∅).attach,
      (fun U : Finset N => 2 * envelopeCoeff (clusterUnion native U) u) U.1
    exact (maskedCluster_admissible native (terms i) (hp i) (m i) (hm' i) u).trans_eq
      (Finset.sum_attach _ (fun U => 2 * envelopeCoeff (clusterUnion native U) u)).symm
  have hsub (i : E ⊕ J) (U : K i) : B i U ⊆ S i := by
    intro v hv
    obtain ⟨t, ht, htv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_powerset.mp (Finset.mem_erase.mp U.2).2 ht, htv⟩
  have hcap' (i : E ⊕ J) : (∑ U, c i U) ≤ M := by
    simpa [c, nsmul_eq_mul, K, terms, mul_comm] using hcap i
  have hmass' : (∑ i, ∑ U : K i, ((2:ℝ)^(B i U).card)⁻¹) ≤ L := by
    have he (i : E ⊕ J) : (∑ U : K i, ((2:ℝ)^(B i U).card)⁻¹) =
        ∑ U ∈ (terms i).powerset.erase ∅, ((2:ℝ)^(clusterUnion native U).card)⁻¹ := by
      rw [Finset.univ_eq_attach]
      exact Finset.sum_attach _ (fun U => ((2:ℝ)^(clusterUnion native U).card)⁻¹)
    simpa only [he] using hmass
  have hrd (v : Fin n) : (Finset.univ.filter (fun i => v ∈ S i)).card ≤ r :=
    (clusterUnion_read_le native terms hdisj v).trans (hread v)
  have hinv (i : E) (x : Cube (Fin n)) : complexWalshExpansion
      (fun u => (walshCoeff (centeredCluster native (exceptional i)) u : ℂ)) x =
        (centeredCluster native (exceptional i) x : ℂ) := by
    unfold complexWalshExpansion
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum]
    exact congrArg Complex.ofReal (walsh_inversion (centeredCluster native (exceptional i)) x).symm
  have hleft (i : E) (x : Cube (Fin n)) :
      complexWalshExpansion (a (.inl i)) x =
        -(rootGridNode s k.1 * (centeredCluster native (exceptional i) x : ℂ)) := by
    change complexWalshExpansion
      (fun u => -rootGridNode s k.1 * (walshCoeff (centeredCluster native (exceptional i)) u : ℂ)) x = _
    rw [complexWalshExpansion_scale, hinv, neg_mul]
  have hright (i : J) (x : Cube (Fin n)) : complexWalshExpansion (a (.inr i)) x =
      -(rootGridNode s k.1 * rootGridNode s k.2 * g i x) := by
    have he : a (.inr i) = fun u =>
        -(rootGridNode s k.1 * rootGridNode s k.2) *
          (mask i u * (walshCoeff (centeredCluster native (regular i)) u : ℂ)) := by
      funext u
      exact mul_assoc _ _ _
    rw [he, complexWalshExpansion_scale, neg_mul]
  have hG (x : Cube (Fin n)) : clusterPolynomial (Finset.univ : Finset (E ⊕ J)).powerset
      (fun i => complexWalshExpansion (a i)) x = splitGridProduct native exceptional g k x := by
    unfold clusterPolynomial
    rw [← Finset.prod_one_add, Fintype.prod_sum_type]
    simp only [hleft, hright, splitGridProduct, splitGridRegularProduct, sub_eq_add_neg]
  have h := cluster_fourthMoment_le hr B c (fun _ _ => by norm_num [c]) a ha
    Finset.univ.powerset S hsub hrd hM hcap' hmass'
  simpa only [hG] using h

/-- The marked lifted witness has the learner's low-rank cuts in one bag
order. It uses the original head indicator, short inclusion–exclusion
polynomial, and grid witness, with no cutwise approximation hypotheses. -/
theorem liftedMarkedWitness_hasLowRankCuts_for_order {n r count b K₀ s : ℕ} (hr : 0 < r)
    (hs : Fintype.card E+Fintype.card J ≤ s) (head : Conjunction (Fin n))
    (short : A → Conjunction (Fin n)) (ℓ₀ ℓ : ℕ)
    (hshort : average (fun x => ((∏ i, (1-indicator (short i).holds x)) - shortConjunctionPolynomial short ℓ₀ x)^4) ≤ 1)
    (R : ℝ) (hR : 1 ≤ R) (a₀ : ℂ) (ha₀ : ‖a₀‖ ≤ 1)
    (native : N → Conjunction (Fin n)) (exceptional : E → Finset N)
    (hcount : ∀ i, (exceptional i).card ≤ r) (hp : ∀ i, average (clusterOr native (exceptional i)) ≤ 1/2)
    {K : J → Type*} [∀ i, Fintype (K i)] (adj : Fin n → Fin n → Prop)
    (bag : Fin n → Finset (Fin n)) (hself : ∀ v, v ∈ bag v) (hbag : ∀ u v, adj u v → v ∈ bag u)
    (sel : Finset (Fin n)) (marks : Fin n → ℂ) (hsel : ∀ v, marks v ≠ 0 → v ∈ sel)
    (hmarks : ∀ v, ‖marks v‖ ≤ 1)
    (hsize : ∀ b : BagComponent bag sel, (bagComponentCenters bag sel b).card ≤ K₀)
    (a : J → Cube (Fin n) → ℂ) (B : ∀ i, K i → Finset (Fin n)) (c : ∀ i, K i → ℝ)
    {C massBudget : ℝ} (hC : 0 ≤ C) (hc : ∀ i k, 0 ≤ c i k) (hcap : ∀ i k, c i k ≤ C)
    (ha : ∀ i s, ‖a i s‖ ≤ ∑ k, c i k * envelopeCoeff (B i k) s)
    (S : J → Finset (Fin n)) (hsub : ∀ i k, B i k ⊆ S i)
    (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ S i)).card ≤ r)
    (w : J → ℕ) (hw : ∀ i k, w i ≤ (B i k).card) (hwidth : ∀ i, (S i).card ≤ b*w i)
    (hN : ∀ i, Fintype.card (TiltEnvelopeIndex (K i)) ≤ count)
    (hmass : (∑ i, dyadicMass (w i)) ≤ massBudget)
    (order : Equiv.Perm (Fin n))
    (hcontig : ∀ b : BagComponent bag sel,
      contiguousBlock (fun x => (order x).val) (componentBagUnion bag sel b)) :
    let g (i : J) := complexWalshExpansion (markedCliqueCoeff adj marks (a i))
    let v := liftedSplitGridWitness s head short ℓ₀ ℓ R a₀ native exceptional g
    ∀ T : ℝ,
      let q := ⌈Real.exp (((b:ℝ)+1)*Real.log 2*T+massBudget)⌉₊
      let Btail := Real.exp (-regularCutTilt r*T + localCutMomentConstant (4*r) count C *
        (massBudget+K₀*r)/(4*(r:ℝ)))
      HasLowRankCuts order.symm v (2+2*(s+1)^2*shortCutRankBudget (Fintype.card A) ℓ₀*
        exceptionalCutRankBudget (Fintype.card E) r ℓ*q)
        (4*(((ℓ:ℝ)+1)^2*R^ℓ)*exceptionalCutNormBudget (Fintype.card E) ℓ*Btail) := by
  let g (i : J) := complexWalshExpansion (markedCliqueCoeff adj marks (a i))
  let v := liftedSplitGridWitness s head short ℓ₀ ℓ R a₀ native exceptional g
  have horder := marked_regularProduct_cut_approximations_for_order hr adj bag hself hbag sel marks
    hsel hmarks hsize a B c hC hc hcap ha S hsub hread w hw hwidth hN hmass order hcontig
  dsimp only
  intro T
  let q := ⌈Real.exp (((b:ℝ)+1)*Real.log 2*T+massBudget)⌉₊
  let Btail := Real.exp (-regularCutTilt r*T + localCutMomentConstant (4*r) count C *
        (massBudget+K₀*r)/(4*(r:ℝ)))
  apply positionCut_to_lowRank order v
  intro cut _ _
  let L := prefixIndices (fun x => (order x).val) cut
  have htail : Btail^4 = Real.exp (-4*regularCutTilt r*T + localCutMomentConstant (4*r) count C *
        (massBudget+K₀*r)/(r:ℝ)) := by
    unfold Btail
    rw [← Real.exp_nat_mul]
    push_cast
    congr 1
    ring
  have hreg (k : RootGridIndex s) : ∃ M : Matrix (Cube ↥L) (Cube ↥(Lᶜ)) ℂ,
      M.rank ≤ q ∧ average (fun x => ‖splitGridRegularProduct g k x -
        M (restrictCutSides L x).1 (restrictCutSides L x).2‖^4) ≤ Btail^4 := by
    let phase := -(rootGridNode s k.1*rootGridNode s k.2)
    have hphase : ‖phase‖ ≤ 1 := by simp [phase, norm_rootGridNode]
    obtain ⟨M,hM,herr⟩ := horder cut phase hphase T
    have hrank : (M.rank:ℝ) ≤ (q:ℝ) := hM.trans (Nat.le_ceil _)
    refine ⟨M, by exact_mod_cast hrank, ?_⟩
    rw [htail]
    have hscale (i : J) (x : Cube (Fin n)) :
        1 + complexWalshExpansion (fun u => phase * markedCliqueCoeff adj marks (a i) u) x =
          1 - rootGridNode s k.1*rootGridNode s k.2*g i x := by
      rw [complexWalshExpansion_scale]
      change 1 + phase * g i x = _
      unfold phase
      ring
    simpa only [hscale, splitGridRegularProduct] using herr
  exact liftedSplitGridWitness_cut_certificate hs head short ℓ₀ ℓ r hshort R hR a₀ ha₀ native
    exceptional hcount hp g L (Real.exp_pos _).le hreg

theorem liftedMarkedWitness_selectedBagOrder_hasLowRankCuts {n r count b K₀ s : ℕ} (hr : 0 < r)
    (hs : Fintype.card E+Fintype.card J ≤ s) (head : Conjunction (Fin n))
    (short : A → Conjunction (Fin n)) (ℓ₀ ℓ : ℕ)
    (hshort : average (fun x => ((∏ i, (1-indicator (short i).holds x)) - shortConjunctionPolynomial short ℓ₀ x)^4) ≤ 1)
    (R : ℝ) (hR : 1 ≤ R) (a₀ : ℂ) (ha₀ : ‖a₀‖ ≤ 1)
    (native : N → Conjunction (Fin n)) (exceptional : E → Finset N)
    (hcount : ∀ i, (exceptional i).card ≤ r) (hp : ∀ i, average (clusterOr native (exceptional i)) ≤ 1/2)
    {K : J → Type*} [∀ i, Fintype (K i)] (adj : Fin n → Fin n → Prop)
    (bag : Fin n → Finset (Fin n)) (hself : ∀ v, v ∈ bag v) (hbag : ∀ u v, adj u v → v ∈ bag u)
    (sel : Finset (Fin n)) (marks : Fin n → ℂ) (hsel : ∀ v, marks v ≠ 0 → v ∈ sel)
    (hmarks : ∀ v, ‖marks v‖ ≤ 1)
    (hsize : ∀ b : BagComponent bag sel, (bagComponentCenters bag sel b).card ≤ K₀)
    (a : J → Cube (Fin n) → ℂ) (B : ∀ i, K i → Finset (Fin n)) (c : ∀ i, K i → ℝ)
    {C massBudget : ℝ} (hC : 0 ≤ C) (hc : ∀ i k, 0 ≤ c i k) (hcap : ∀ i k, c i k ≤ C)
    (ha : ∀ i s, ‖a i s‖ ≤ ∑ k, c i k * envelopeCoeff (B i k) s)
    (S : J → Finset (Fin n)) (hsub : ∀ i k, B i k ⊆ S i)
    (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ S i)).card ≤ r)
    (w : J → ℕ) (hw : ∀ i k, w i ≤ (B i k).card) (hwidth : ∀ i, (S i).card ≤ b*w i)
    (hN : ∀ i, Fintype.card (TiltEnvelopeIndex (K i)) ≤ count)
    (hmass : (∑ i, dyadicMass (w i)) ≤ massBudget) :
    let g (i : J) := complexWalshExpansion (markedCliqueCoeff adj marks (a i))
    let v := liftedSplitGridWitness s head short ℓ₀ ℓ R a₀ native exceptional g
    ∀ T : ℝ,
      let q := ⌈Real.exp (((b:ℝ)+1)*Real.log 2*T+massBudget)⌉₊
      let Btail := Real.exp (-regularCutTilt r*T + localCutMomentConstant (4*r) count C *
        (massBudget+K₀*r)/(4*(r:ℝ)))
      HasLowRankCuts (selectedBagOrder bag sel).symm v (2+2*(s+1)^2*shortCutRankBudget (Fintype.card A) ℓ₀*
        exceptionalCutRankBudget (Fintype.card E) r ℓ*q)
        (4*(((ℓ:ℝ)+1)^2*R^ℓ)*exceptionalCutNormBudget (Fintype.card E) ℓ*Btail) := by
  exact liftedMarkedWitness_hasLowRankCuts_for_order hr hs head short ℓ₀ ℓ hshort R hR a₀ ha₀
    native exceptional hcount hp adj bag hself hbag sel marks hsel hmarks hsize a B c hC hc hcap
    ha S hsub hread w hw hwidth hN hmass (selectedBagOrder bag sel) (selectedBagOrder_contiguous bag sel)

end
end LeanPapers.LowRankCuts
