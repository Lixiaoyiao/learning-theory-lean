import LeanPapers.LowRankCuts.GridExtraction
import LeanPapers.LowRankCuts.RegularCutRank
import LeanPapers.LowRankCuts.ClusterTruncation
import LeanPapers.LowRankCuts.ClusterAdmissible

/-! The short and exceptional factor budgets in B.3 and B.15. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical Matrix

noncomputable section

variable {A I X Y : Type*} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]

def degreeTruncatedProduct {R : Type*} [CommSemiring R] (q : A → R) (ℓ : ℕ) : R :=
  ∑ U ∈ Finset.univ.powerset.filter (fun U : Finset A => U.card ≤ ℓ), ∏ i ∈ U, q i

omit [DecidableEq A] in
/-- Subsets of size at most `ℓ`, counted with nonnegative weights through
an exponential tilt. The resulting estimate works for both rank and norm. -/
theorem degreeTruncation_count_bound (ℓ : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    (((Finset.univ : Finset A).powerset.filter (fun U => U.card ≤ ℓ)).card : ℝ) ≤
      Real.exp (b * ℓ + (Fintype.card A : ℝ) * Real.exp (-b)) := by
  let U := (Finset.univ : Finset A).powerset
  let F := U.filter (fun S => S.card ≤ ℓ)
  have hpoint (S : Finset A) (hS : S ∈ F) : (1:ℝ) ≤ Real.exp (b*ℓ) * ∏ _i ∈ S, Real.exp (-b) := by
    have hcard : (S.card:ℝ) ≤ (ℓ:ℝ) := by exact_mod_cast (Finset.mem_filter.mp hS).2
    rw [Finset.prod_const, ← Real.exp_nat_mul, ← Real.exp_add]
    exact Real.one_le_exp_iff.mpr (by nlinarith [mul_nonneg hb (sub_nonneg.mpr hcard)])
  change (F.card : ℝ) ≤ _
  calc
    _ = ∑ _S ∈ F, (1:ℝ) := by simp
    _ ≤ ∑ S ∈ F, Real.exp (b*ℓ) * ∏ _i ∈ S, Real.exp (-b) := Finset.sum_le_sum hpoint
    _ ≤ Real.exp (b*ℓ) * ∑ S ∈ U, ∏ _i ∈ S, Real.exp (-b) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le))) (Real.exp_pos _).le
    _ = Real.exp (b*ℓ) * ∏ _i : A, (1 + Real.exp (-b)) := by
      rw [Finset.prod_one_add]
    _ ≤ _ := by
      rw [Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have he : (Fintype.card A:ℝ)*Real.exp (-b) = ∑ _i : A, Real.exp (-b) := by simp [nsmul_eq_mul]
      rw [he, Real.exp_sum]
      exact Finset.prod_le_prod (fun _ _ => by positivity)
        (fun _ _ => by linarith [Real.add_one_le_exp (Real.exp (-b))])

omit [DecidableEq A] in
theorem degreeTruncatedProduct_norm_le (q : A → ℂ) (h : ∀ i, ‖q i‖ ≤ 1) (ℓ : ℕ) :
    ‖degreeTruncatedProduct q ℓ‖ ≤ Real.exp (Real.log ((Fintype.card A:ℝ)+1)*ℓ+1) := by
  let F := (Finset.univ : Finset A).powerset.filter (fun U => U.card ≤ ℓ)
  let b := Real.log ((Fintype.card A:ℝ)+1)
  have hN : (1:ℝ) ≤ (Fintype.card A:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card A)]
  have hb : 0 ≤ b := Real.log_nonneg hN
  have he : (Fintype.card A:ℝ)*Real.exp (-b) ≤ 1 := by
    unfold b
    rw [Real.exp_neg, Real.exp_log (by positivity), ← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr (by linarith)
  refine (norm_sum_le F _).trans ?_
  calc
    _ ≤ ∑ _U ∈ F, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro U _
      rw [norm_prod]
      exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => h i)
    _ = (F.card:ℝ) := by simp
    _ ≤ Real.exp (b*ℓ + (Fintype.card A:ℝ)*Real.exp (-b)) := degreeTruncation_count_bound ℓ hb
    _ ≤ _ := Real.exp_le_exp.mpr (by dsimp only [b] at he ⊢; linarith)

variable [Fintype Y]

def degreeTruncatedMatrix (q : A → Matrix X Y ℂ) (ℓ : ℕ) : Matrix X Y ℂ :=
  fun x y => degreeTruncatedProduct (fun i => q i x y) ℓ

theorem degreeTruncatedMatrix_rank_le (q : A → Matrix X Y ℂ) (ℓ p : ℕ)
    (hp : ∀ i, (q i).rank ≤ p) :
    ((degreeTruncatedMatrix q ℓ).rank:ℝ) ≤ Real.exp (Real.log ((Fintype.card A:ℝ)*p+1)*ℓ+1) := by
  let b := Real.log ((Fintype.card A:ℝ)*p+1)
  have hNp : 0 ≤ (Fintype.card A:ℝ)*p := by positivity
  have hb : 0 ≤ b := Real.log_nonneg (by linarith)
  have he : (Fintype.card A:ℝ)*p*Real.exp (-b) ≤ 1 := by
    unfold b
    rw [Real.exp_neg, Real.exp_log (by positivity), ← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hq : (∑ i, Real.exp (-b*(1:ℝ))*((q i).rank:ℝ)) ≤ 1 := by
    calc
      _ ≤ ∑ _i : A, Real.exp (-b)*(p:ℝ) := Finset.sum_le_sum (fun i _ => by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hp i) (Real.exp_pos _).le)
      _ = (Fintype.card A:ℝ)*p*Real.exp (-b) := by simp [nsmul_eq_mul]; ring
      _ ≤ _ := he
  have hEq : degreeTruncatedMatrix q ℓ = widthCutTruncation q (fun _ _ => 1) (fun _ _ => 1)
      (fun _ => 1) (ℓ:ℝ) := by
    ext x y
    simp [degreeTruncatedMatrix, widthCutTruncation, degreeTruncatedProduct]
  rw [hEq]
  exact widthCutTruncation_rank_le_exp _ _ _ _ _ hb hq

omit [Fintype I] [DecidableEq I] in
theorem conjunction_indicator_cases (c : Conjunction I) (x : Cube I) :
    indicator c.holds x = 0 ∨ indicator c.holds x = 1 := by
  unfold indicator
  split <;> simp

def conjunctionLeftHolds (L : Finset I) (c : Conjunction I) (x : Cube ↥L) : Prop :=
  ∀ v : ↥L, v.1 ∈ c.support → x v = c.value v.1

def conjunctionRightHolds (L : Finset I) (c : Conjunction I) (y : Cube ↥(Lᶜ)) : Prop :=
  ∀ v : ↥(Lᶜ), v.1 ∈ c.support → y v = c.value v.1

theorem conjunction_cut_split (L : Finset I) (c : Conjunction I) (x : Cube ↥L) (y : Cube ↥(Lᶜ)) :
    c.holds (joinCutSides L x y) ↔ conjunctionLeftHolds L c x ∧ conjunctionRightHolds L c y := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro v hv
      simpa only [joinCutSides, dif_pos v.2] using h v.1 hv
    · intro v hv
      simpa only [joinCutSides, dif_neg (Finset.mem_compl.mp v.2)] using h v.1 hv
  · rintro ⟨hL, hR⟩ v hv
    by_cases h : v ∈ L
    · simpa only [joinCutSides, dif_pos h] using hL ⟨v, h⟩ hv
    · simpa only [joinCutSides, dif_neg h] using hR ⟨v, Finset.mem_compl.mpr h⟩ hv

theorem indicator_of_iff_and {Ω Ψ Ξ : Type*} {H : Ξ → Prop} {P : Ω → Prop} {Q : Ψ → Prop}
    {z : Ξ} {x : Ω} {y : Ψ} (h : H z ↔ P x ∧ Q y) :
    indicator H z = indicator P x * indicator Q y := by
  unfold indicator
  by_cases hP : P x <;> by_cases hQ : Q y
  · rw [if_pos (h.mpr ⟨hP,hQ⟩), if_pos hP, if_pos hQ, mul_one]
  · rw [if_neg (fun hz => hQ (h.mp hz).2), if_pos hP, if_neg hQ, mul_zero]
  · rw [if_neg (fun hz => hP (h.mp hz).1), if_neg hP, if_pos hQ, zero_mul]
  · rw [if_neg (fun hz => hP (h.mp hz).1), if_neg hP, if_neg hQ, zero_mul]

def shortConjunctionPolynomial (term : A → Conjunction I) (ℓ : ℕ) (z : Cube I) : ℝ :=
  clusterTruncation (fun i => indicator (term i).holds z) ℓ

def shortConjunctionMatrix (term : A → Conjunction I) (ℓ : ℕ) (L : Finset I) : Matrix (Cube ↥L) (Cube ↥(Lᶜ)) ℂ :=
  fun x y => (shortConjunctionPolynomial term ℓ (joinCutSides L x y) : ℂ)

theorem shortConjunctionMatrix_rank_le (term : A → Conjunction I) (ℓ : ℕ) (L : Finset I) :
    ((shortConjunctionMatrix term ℓ L).rank:ℝ) ≤ Real.exp (Real.log ((Fintype.card A:ℝ)+1)*ℓ+1) := by
  let D (i : A) : Matrix (Cube ↥L) (Cube ↥(Lᶜ)) ℂ :=
    fun x y => (-indicator (term i).holds (joinCutSides L x y) : ℝ)
  have hD (i : A) : (D i).rank ≤ 1 := by
    let f (_ : Unit) (x : Cube ↥L) := (-(indicator (conjunctionLeftHolds L (term i)) x):ℂ)
    let g (_ : Unit) (y : Cube ↥(Lᶜ)) := (indicator (conjunctionRightHolds L (term i)) y:ℂ)
    refine (rank_le_index (D i) f g ?_).trans (by simp)
    intro x y
    have he : indicator (term i).holds (joinCutSides L x y) =
        indicator (conjunctionLeftHolds L (term i)) x * indicator (conjunctionRightHolds L (term i)) y := by
      exact indicator_of_iff_and (conjunction_cut_split L (term i) x y)
    simp only [D, f, g, Fintype.sum_unique, Complex.ofReal_neg, he, Complex.ofReal_mul, neg_mul]
  have hEq : shortConjunctionMatrix term ℓ L = degreeTruncatedMatrix D ℓ := by
    ext x y
    simp [shortConjunctionMatrix, shortConjunctionPolynomial, clusterTruncation, degreeTruncatedMatrix,
      degreeTruncatedProduct, D, Complex.ofReal_sum, Complex.ofReal_prod]
  rw [hEq]
  simpa only [Nat.cast_one, mul_one] using degreeTruncatedMatrix_rank_le D ℓ 1 hD

omit [DecidableEq A] in
/-- A direct read-r bound on the short-factor truncation error. It gives
the same `O_r(log(1/γ))` degree choice as the binomial computation. -/
theorem shortConjunctionPolynomial_fourthMoment {n r : ℕ} (hr : 0 < r)
    (term : A → Conjunction (Fin n)) (hread : ∀ v, (Finset.univ.filter (fun i => v ∈ (term i).support)).card ≤ r)
    (ℓ : ℕ) :
    let μ := ∑ i, dyadicMass (term i).support.card
    let t := 4*Real.exp 1
    average (fun x => ((∏ i, (1 - indicator (term i).holds x)) - shortConjunctionPolynomial term ℓ x)^4) ≤
      Real.exp (-4*(ℓ:ℝ) + μ*(Real.exp ((r:ℝ)*t)-1)/(r:ℝ)) := by
  let T (i : A) := indicator (term i).holds
  let t := 4*Real.exp 1
  let F (x : Cube (Fin n)) := (∏ i, (1-T i x)) - shortConjunctionPolynomial term ℓ x
  have hbit (i : A) (x : Cube (Fin n)) := conjunction_indicator_cases (term i) x
  have hT (i : A) (x : Cube (Fin n)) : 0 ≤ T i x := by
    change 0 ≤ indicator (term i).holds x
    rcases hbit i x with h|h
    · rw [h]
    · rw [h]; norm_num
  have hdep (i : A) : CubeDependsOn (term i).support (T i) := by
    intro x y hxy
    have he : (term i).holds x ↔ (term i).holds y := by
      exact ⟨fun h v hv => (hxy v hv).symm.trans (h v hv), fun h v hv => (hxy v hv).trans (h v hv)⟩
    by_cases h : (term i).holds x
    · have h' := he.mp h
      simp [T, indicator,h,h']
    · have h' := mt he.mpr h
      simp [T, indicator,h,h']
  have hp (x : Cube (Fin n)) : F x^4 ≤ Real.exp (-4*(ℓ:ℝ)) * Real.exp (t*∑ i, T i x) := by
    have h := clusterTruncation_error (fun i => T i x) ℓ
    simp only [abs_of_nonneg (hT _ _)] at h
    change |F x| ≤ _ at h
    have h₄ := pow_le_pow_left₀ (abs_nonneg _) h 4
    rw [pow_abs, abs_of_nonneg (by positivity : 0 ≤ F x^4)] at h₄
    exact h₄.trans_eq (by rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; congr 1; unfold t; ring)
  refine (average_mono hp).trans ?_
  rw [average_const_mul, Real.exp_add]
  have hm (i : A) : average (T i) = dyadicMass (term i).support.card := conjunction_mass (term i)
  simpa only [hm, t] using mul_le_mul_of_nonneg_left (read_exp_moment hr (fun i => (term i).support)
    T hbit hdep hread t) (Real.exp_pos _).le

omit [DecidableEq A] in
theorem shortConjunctionPolynomial_L4_le_two (term : A → Conjunction I) (ℓ : ℕ)
    (h : average (fun x => ((∏ i, (1-indicator (term i).holds x)) - shortConjunctionPolynomial term ℓ x)^4) ≤ 1) :
    complexL4Norm (fun x => (shortConjunctionPolynomial term ℓ x : ℂ)) ≤ 2 := by
  let F (x : Cube I) := ∏ i, (1-indicator (term i).holds x)
  let E (x : Cube I) := F x - shortConjunctionPolynomial term ℓ x
  have hF (x : Cube I) : 0 ≤ F x ∧ F x ≤ 1 := by
    have h₁ (i : A) : 0 ≤ 1-indicator (term i).holds x ∧ 1-indicator (term i).holds x ≤ 1 := by
      rcases conjunction_indicator_cases (term i) x with h | h <;> norm_num [h]
    exact ⟨Finset.prod_nonneg (fun i _ => (h₁ i).1), Finset.prod_le_one (fun i _ => (h₁ i).1) (fun i _ => (h₁ i).2)⟩
  have hpoint (x : Cube I) : ‖(shortConjunctionPolynomial term ℓ x : ℂ)‖^4 ≤ 8*(1+E x^4) := by
    have he : shortConjunctionPolynomial term ℓ x = F x - E x := by dsimp [E]; ring
    rw [Complex.norm_real, Real.norm_eq_abs, he]
    have hFa : |F x| ≤ 1 := by simpa only [abs_of_nonneg (hF x).1] using (hF x).2
    have hb : |F x-E x| ≤ 1+|E x| :=
      (abs_sub _ _).trans (add_le_add hFa le_rfl)
    refine (pow_le_pow_left₀ (abs_nonneg _) hb 4).trans ?_
    have hd : 0 ≤ ((|E x|)-1)^2*(7*(|E x|)^2+10*|E x|+7) := by positivity
    have ha : (|E x|)^4 = E x^4 := by rw [pow_abs, abs_of_nonneg (by positivity)]
    nlinarith [hd, ha]
  apply complexL4Norm_le_of_fourthMoment _ (by norm_num)
  refine (average_mono hpoint).trans ?_
  rw [average_const_mul, average_add, average_const]
  change average (fun x => E x^4) ≤ 1 at h
  linarith

omit [Fintype A] [DecidableEq A] in
theorem centeredCluster_abs_le_one (C : A → Conjunction I) (F : Finset A)
    (hp : average (clusterOr C F) ≤ 1/2) (x : Cube I) : |centeredCluster C F x| ≤ 1 := by
  let p := average (clusterOr C F)
  have h₀ : 0 ≤ p := by
    apply average_nonneg
    intro z
    unfold clusterOr indicator
    split <;> norm_num
  have hpos : 0 < 1-p := by dsimp [p]; linarith
  have hT : clusterOr C F x = 0 ∨ clusterOr C F x = 1 := by
    unfold clusterOr indicator
    split <;> simp
  change |(clusterOr C F x-p)/(1-p)| ≤ 1
  rw [abs_div, abs_of_pos hpos]
  apply (div_le_iff₀ hpos).mpr
  rcases hT with h|h
  · rw [h, zero_sub, abs_neg, abs_of_nonneg h₀]
    dsimp [p]
    linarith
  · rw [h, abs_of_pos hpos, one_mul]

def phasedClusterCutMatrix (C : A → Conjunction I) (F : Finset A) (phase : ℂ) (L : Finset I) :
    Matrix (Cube ↥L) (Cube ↥(Lᶜ)) ℂ :=
  fun x y => phase * (centeredCluster C F (joinCutSides L x y):ℂ)

omit [Fintype A] [DecidableEq A] in
private theorem joint_cut_split (C : A → Conjunction I) (U : Finset A) (L : Finset I)
    (x : Cube ↥L) (y : Cube ↥(Lᶜ)) :
    jointHolds C U (joinCutSides L x y) ↔
      (∀ i ∈ U, conjunctionLeftHolds L (C i) x) ∧ ∀ i ∈ U, conjunctionRightHolds L (C i) y := by
  constructor
  · intro h
    exact ⟨fun i hi => ((conjunction_cut_split L (C i) x y).mp (h i hi)).1,
      fun i hi => ((conjunction_cut_split L (C i) x y).mp (h i hi)).2⟩
  · rintro ⟨hL,hR⟩ i hi
    exact (conjunction_cut_split L (C i) x y).mpr ⟨hL i hi,hR i hi⟩

omit [Fintype A] in
theorem phasedClusterCutMatrix_rank_le (C : A → Conjunction I) (F : Finset A) (phase : ℂ) (L : Finset I) :
    (phasedClusterCutMatrix C F phase L).rank ≤ 1+2^F.card := by
  let p := average (clusterOr C F)
  let U := F.powerset.erase ∅
  let K := Option ↥U
  let a (V : Finset A) : ℝ := -((-1:ℝ)^V.card)
  let l (V : Finset A) (x : Cube ↥L) := indicator (fun x => ∀ i ∈ V, conjunctionLeftHolds L (C i) x) x
  let r (V : Finset A) (y : Cube ↥(Lᶜ)) := indicator (fun y => ∀ i ∈ V, conjunctionRightHolds L (C i) y) y
  let base (k : K) (x : Cube ↥L) : ℂ :=
    match k with
    | none => phase*((-p/(1-p):ℝ):ℂ)
    | some V => phase*((a V * l V x/(1-p):ℝ):ℂ)
  let rhs (k : K) (y : Cube ↥(Lᶜ)) : ℂ := k.elim 1 (fun V => r V y)
  refine (rank_le_index (phasedClusterCutMatrix C F phase L) base rhs ?_).trans ?_
  · intro x y
    have hI (V : Finset A) : indicator (jointHolds C V) (joinCutSides L x y) = l V x*r V y := by
      exact indicator_of_iff_and (joint_cut_split C V L x y)
    have hO : clusterOr C F (joinCutSides L x y) = ∑ V ∈ U, a V*(l V x*r V y) := by
      simp only [clusterOr_expansion, hI, a, U]
    have hA (V : Finset A) : ((a V*l V x/(1-p) : ℝ):ℂ)*(r V y : ℂ) =
        ((a V*(l V x*r V y)/(1-p) : ℝ):ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      ring
    change phase * ((centeredCluster C F (joinCutSides L x y):ℝ):ℂ) = ∑ k : Option ↥U, base k x * rhs k y
    rw [Fintype.sum_option]
    simp only [base, rhs, Option.elim_none, Option.elim_some, mul_one, mul_assoc, hA]
    rw [← Finset.mul_sum, ← mul_add]
    congr 1
    rw [Finset.univ_eq_attach U]
    have he := Finset.sum_attach U (fun V => ((a V*(l V x*r V y)/(1-p):ℝ):ℂ))
    rw [he, ← Complex.ofReal_sum, ← Complex.ofReal_add]
    change (((clusterOr C F (joinCutSides L x y)-p)/(1-p):ℝ):ℂ) = _
    rw [hO]
    congr 1
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    ring
  · change Fintype.card (Option ↥U) ≤ _
    rw [Fintype.card_option, Fintype.card_coe]
    have h : U.card ≤ F.powerset.card := Finset.card_le_card (Finset.erase_subset _ _)
    rw [Finset.card_powerset] at h
    omega

variable {J : Type*} [Fintype J] [DecidableEq J]

omit [Fintype A] in
/-- The actual truncated exceptional factor has the uniform norm and cut
rank bounds used in (31). Every cluster may have its own active term set. -/
theorem exceptionalClusterProduct_budget (C : A → Conjunction I) (F : J → Finset A)
    (r ℓ : ℕ) (hcard : ∀ i, (F i).card ≤ r) (hp : ∀ i, average (clusterOr C (F i)) ≤ 1/2)
    (phase : ℂ) (hphase : ‖phase‖ ≤ 1) (L : Finset I) :
    let E := degreeTruncatedMatrix (fun i => phasedClusterCutMatrix C (F i) phase L) ℓ
    ((E.rank:ℝ) ≤ Real.exp (Real.log ((Fintype.card J:ℝ)*(1+2^r)+1)*ℓ+1)) ∧
    ∀ x y, ‖E x y‖ ≤ Real.exp (Real.log ((Fintype.card J:ℝ)+1)*ℓ+1) := by
  let q (i : J) := phasedClusterCutMatrix C (F i) phase L
  have hq (i : J) : (q i).rank ≤ (1+2^r:ℕ) := (phasedClusterCutMatrix_rank_le C (F i) phase L).trans
    (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (hcard i)) _)
  refine ⟨by simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
    degreeTruncatedMatrix_rank_le q ℓ _ hq, ?_⟩
  intro x y
  apply degreeTruncatedProduct_norm_le
  intro i
  change ‖phase * (centeredCluster C (F i) (joinCutSides L x y):ℂ)‖ ≤ 1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h := mul_le_mul hphase (centeredCluster_abs_le_one C (F i) (hp i) (joinCutSides L x y))
    (abs_nonneg _) zero_le_one
  simpa only [one_mul] using h

end
end LeanPapers.LowRankCuts
