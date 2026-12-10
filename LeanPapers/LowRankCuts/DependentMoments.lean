import LeanPapers.LowRankCuts.WalshMajorant
import LeanPapers.LowRankCuts.ReadHolder
import LeanPapers.LowRankCuts.ClusterWeights

/-! Fourth moments for clustered Fourier witnesses. A positive Walsh
majorant permits a read-r bound and a direct union bound over marked edges. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical

noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def allTrue (S : Finset I) (x : Cube I) : ℝ :=
  indicator (fun x => ∀ v ∈ S, x v = true) x

omit [Fintype I] [DecidableEq I] in
theorem allTrue_nonneg (S : Finset I) (x : Cube I) : 0 ≤ allTrue S x := by
  unfold allTrue indicator
  split <;> norm_num

omit [Fintype I] [DecidableEq I] in
theorem allTrue_le_one (S : Finset I) (x : Cube I) : allTrue S x ≤ 1 := by
  unfold allTrue indicator
  split <;> norm_num

theorem allTrue_mass (S : Finset I) : average (allTrue S) = ((2 : ℝ)^S.card)⁻¹ :=
  conjunction_mass ⟨S, fun _ => true⟩

omit [Fintype I] in
theorem allTrue_mul (S T : Finset I) (x : Cube I) :
    allTrue S x * allTrue T x = allTrue (S ∪ T) x := by
  have he : (∀ i ∈ S∪T, x i = true) ↔ (∀ i ∈ S, x i = true) ∧ ∀ i ∈ T, x i = true := by
    constructor
    · intro h
      exact ⟨fun i hi => h i (Finset.mem_union_left _ hi), fun i hi => h i (Finset.mem_union_right _ hi)⟩
    · intro h i hi
      exact (Finset.mem_union.mp hi).elim (h.1 i) (h.2 i)
  unfold allTrue indicator
  by_cases hs : ∀ i ∈ S, x i = true <;> by_cases ht : ∀ i ∈ T, x i = true
  · rw [if_pos hs, if_pos ht, if_pos (he.mpr ⟨hs, ht⟩), one_mul]
  · rw [if_pos hs, if_neg ht, if_neg (fun h => ht (he.mp h).2), mul_zero]
  · rw [if_neg hs, if_pos ht, if_neg (fun h => hs (he.mp h).1), zero_mul]
  · rw [if_neg hs, if_neg ht, if_neg (fun h => hs (he.mp h).1), zero_mul]

theorem average_finset_sum {Ω A : Type*} [Fintype Ω] (S : Finset A)
    (f : A → Ω → ℝ) :
    average (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, average (f i) := by
  simp only [average, Finset.mul_sum]
  rw [Finset.sum_comm]

def clusterEnvelope {K : J → Type*} [∀ i, Fintype (K i)]
    (B : ∀ i, K i → Finset I) (c : ∀ i, K i → ℝ) (i : J) (x : Cube I) : ℝ :=
  ∑ k, c i k * allTrue (B i k) x

def clusterPolynomial {Ω R : Type*} [CommSemiring R]
    (F : Finset (Finset J)) (f : J → Ω → R) (x : Ω) : R := ∑ S ∈ F, ∏ i ∈ S, f i x

omit [Fintype J] [DecidableEq J] in
theorem polynomial_fourthMoment_majorized {K : J → Type*} [∀ i, Fintype (K i)]
    (B : ∀ i, K i → Finset I) (c : ∀ i, K i → ℝ) (a : J → Cube I → ℂ)
    (h : ∀ i s, ‖a i s‖ ≤ ∑ k, c i k * envelopeCoeff (B i k) s)
    (F : Finset (Finset J)) :
    average (fun x => ‖clusterPolynomial F (fun i => complexWalshExpansion (a i)) x‖ ^ 4) ≤
      average (fun x => clusterPolynomial F (clusterEnvelope B c) x ^ 4) := by
  apply WalshMajorized.fourthMoment_le
  apply WalshMajorized.sum
  intro S _
  apply WalshMajorized.prod
  intro i _
  exact envelope_majorizes (B i) (c i) (a i) (h i)

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
private theorem envelope_nonneg {K : J → Type*} [∀ i, Fintype (K i)]
    (B : ∀ i, K i → Finset I) (c : ∀ i, K i → ℝ) (hc : ∀ i k, 0 ≤ c i k) (i x) :
    0 ≤ clusterEnvelope B c i x :=
  Finset.sum_nonneg (fun k _ => mul_nonneg (hc i k) (allTrue_nonneg _ _))

private def envelopeActive {K : J → Type*} (B : ∀ i, K i → Finset I) (i : J) (x : Cube I) : ℝ :=
  indicator (fun x => ∃ k, ∀ v ∈ B i k, x v = true) x

omit [Fintype J] [DecidableEq J] in
private theorem envelopeActive_mass {K : J → Type*} [∀ i, Fintype (K i)]
    (B : ∀ i, K i → Finset I) (i : J) :
    average (envelopeActive B i) ≤ ∑ k, ((2 : ℝ)^(B i k).card)⁻¹ := by
  have h : average (envelopeActive B i) ≤ average (fun x => ∑ k, allTrue (B i k) x) := by
    apply average_mono
    intro x
    by_cases h : ∃ k, ∀ v ∈ B i k, x v = true
    · have he : envelopeActive B i x = 1 := by simp [envelopeActive, indicator, h]
      obtain ⟨k, hk⟩ := h
      rw [he, ← show allTrue (B i k) x = 1 by rw [allTrue, indicator, if_pos hk]]
      exact Finset.single_le_sum (fun j _ => allTrue_nonneg (B i j) x) (Finset.mem_univ k)
    · simp only [envelopeActive, indicator, if_neg h]
      exact Finset.sum_nonneg (fun k _ => allTrue_nonneg _ _)
  exact h.trans_eq (by rw [average_finset_sum]; simp only [allTrue_mass])

omit [DecidableEq J] in
/-- Positive-envelope products have exponential moments with the read-r
constant. The only mass term is the sum of the conjunction masses. -/
theorem envelope_product_moment_le {n r : ℕ} (hr : 0 < r)
    {K : J → Type*} [∀ i, Fintype (K i)] (B : ∀ i, K i → Finset (Fin n))
    (c : ∀ i, K i → ℝ) (hc : ∀ i k, 0 ≤ c i k) (S : J → Finset (Fin n))
    (hsub : ∀ i k, B i k ⊆ S i)
    (hread : ∀ j, (Finset.univ.filter (fun i => j ∈ S i)).card ≤ r)
    {M L t : ℝ} (hM : 0 ≤ M) (ht : 0 ≤ t) (hcap : ∀ i, (∑ k, c i k) ≤ M)
    (hmass : (∑ i, ∑ k, ((2 : ℝ)^(B i k).card)⁻¹) ≤ L) :
    average (fun x => (∏ i, (1 + clusterEnvelope B c i x)) ^ t) ≤
      Real.exp (L * (Real.exp ((r : ℝ) * (t*M)) - 1) / (r : ℝ)) := by
  let T := envelopeActive B
  have hbit (i x) : T i x = 0 ∨ T i x = 1 := by
    unfold T envelopeActive indicator
    split <;> simp
  have hdep (i) : CubeDependsOn (S i) (T i) := by
    intro x y hxy
    have he : (∃ k, ∀ v ∈ B i k, x v = true) ↔ ∃ k, ∀ v ∈ B i k, y v = true := by
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k, fun v hv => (hxy v (hsub i k hv)).symm.trans (hk v hv)⟩
      · rintro ⟨k, hk⟩
        exact ⟨k, fun v hv => (hxy v (hsub i k hv)).trans (hk v hv)⟩
    simp [T, envelopeActive, indicator, he]
  have hT (i x) : clusterEnvelope B c i x ≤ M * T i x := by
    by_cases h : ∃ k, ∀ v ∈ B i k, x v = true
    · have hh : T i x = 1 := by simp [T, envelopeActive, indicator, h]
      rw [hh, mul_one]
      apply le_trans _ (hcap i)
      exact Finset.sum_le_sum (fun k _ => by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (allTrue_le_one (B i k) x) (hc i k))
    · have hh (k : K i) : allTrue (B i k) x = 0 := by
        rw [allTrue, indicator, if_neg (fun hk => h ⟨k, hk⟩)]
      simp [clusterEnvelope, T, envelopeActive, indicator, h, hh]
  have hsum : (∑ i, average (T i)) ≤ L :=
    (Finset.sum_le_sum (fun i _ => envelopeActive_mass B i)).trans hmass
  have hprod (x : Cube (Fin n)) : (∏ i, (1 + clusterEnvelope B c i x)) ≤
      Real.exp (M * ∑ i, T i x) := by
    rw [Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_le_prod (fun i _ => by linarith [envelope_nonneg B c hc i x])
    exact fun i _ => by linarith [hT i x, Real.add_one_le_exp (M * T i x)]
  calc
    _ ≤ average (fun x => Real.exp ((t*M) * ∑ i, T i x)) := by
      apply average_mono
      intro x
      have hn := Finset.prod_nonneg (s := Finset.univ)
        (fun i _ => show 0 ≤ 1 + clusterEnvelope B c i x by linarith [envelope_nonneg B c hc i x])
      have hh := Real.rpow_le_rpow hn (hprod x) ht
      rwa [← Real.exp_mul, show M * (∑ i, T i x) * t = (t*M) * ∑ i, T i x by ring] at hh
    _ ≤ Real.exp ((∑ i, average (T i)) * (Real.exp ((r : ℝ)*(t*M))-1)/(r : ℝ)) :=
      read_exp_moment hr S T hbit hdep hread (t*M)
    _ ≤ _ := by
      have h₀ : 0 ≤ Real.exp ((r : ℝ)*(t*M))-1 := by
        exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsum h₀) (by positivity))

omit [DecidableEq J] in
private theorem pos_poly_le_product {Ω : Type*} (F : Finset (Finset J)) (f : J → Ω → ℝ)
    (x : Ω) (h : ∀ i, 0 ≤ f i x) :
    clusterPolynomial F f x ≤ ∏ i, (1+f i x) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _))
    (fun _ _ _ => Finset.prod_nonneg (fun i _ => h i))

omit [DecidableEq J] in
/-- Full, degree-truncated, and independent-cluster polynomials are all
bounded by the same fourth moment after the Walsh-majorant step. -/
theorem cluster_fourthMoment_le {n r : ℕ} (hr : 0 < r)
    {K : J → Type*} [∀ i, Fintype (K i)] (B : ∀ i, K i → Finset (Fin n))
    (c : ∀ i, K i → ℝ) (hc : ∀ i k, 0 ≤ c i k) (a : J → Cube (Fin n) → ℂ)
    (ha : ∀ i s, ‖a i s‖ ≤ ∑ k, c i k * envelopeCoeff (B i k) s)
    (F : Finset (Finset J)) (S : J → Finset (Fin n)) (hsub : ∀ i k, B i k ⊆ S i)
    (hread : ∀ j, (Finset.univ.filter (fun i => j ∈ S i)).card ≤ r)
    {M L : ℝ} (hM : 0 ≤ M) (hcap : ∀ i, (∑ k, c i k) ≤ M)
    (hmass : (∑ i, ∑ k, ((2 : ℝ)^(B i k).card)⁻¹) ≤ L) :
    average (fun x => ‖clusterPolynomial F (fun i => complexWalshExpansion (a i)) x‖ ^ 4) ≤
      Real.exp (L * (Real.exp ((r : ℝ) * (4*M)) - 1) / (r : ℝ)) := by
  refine (polynomial_fourthMoment_majorized B c a ha F).trans ?_
  refine (average_mono ?_).trans (envelope_product_moment_le hr B c hc S hsub hread hM
    (by norm_num : (0:ℝ) ≤ 4) hcap hmass)
  intro x
  rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  exact pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ =>
    Finset.prod_nonneg (fun i _ => envelope_nonneg B c hc i x)))
    (pos_poly_le_product F _ x (fun i => envelope_nonneg B c hc i x)) 4

private theorem average_holder {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f g : Ω → ℝ) {p q : ℝ} (hpq : p.HolderConjugate q)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    average (fun x => f x * g x) ≤
      (average (fun x => f x ^ p)) ^ (1/p) * (average (fun x => g x ^ q)) ^ (1/q) := by
  let m : ℝ := (Fintype.card Ω : ℝ)⁻¹
  have hm : 0 < m := by unfold m; positivity
  have hpow : m ^ (1/p) * m ^ (1/q) = m := by
    rw [← Real.rpow_add hm, hpq.one_div_add_one_div, div_one, Real.rpow_one]
  calc
    _ ≤ m * ((∑ x, f x ^ p) ^ (1/p) * (∑ x, g x ^ q) ^ (1/q)) :=
      mul_le_mul_of_nonneg_left (Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
        (fun x _ => hf x) (fun x _ => hg x)) hm.le
    _ = (m ^ (1/p) * m ^ (1/q)) * ((∑ x, f x ^ p) ^ (1/p) * (∑ x, g x ^ q) ^ (1/q)) :=
      congrArg (fun z => z * ((∑ x, f x ^ p) ^ (1/p) * (∑ x, g x ^ q) ^ (1/q))) hpow.symm
    _ = _ := by
      change _ = (m * (∑ x, f x ^ p)) ^ (1/p) * (m * (∑ x, g x ^ q)) ^ (1/q)
      rw [Real.mul_rpow hm.le (Finset.sum_nonneg (fun x _ => Real.rpow_nonneg (hf x) _)),
        Real.mul_rpow hm.le (Finset.sum_nonneg (fun x _ => Real.rpow_nonneg (hg x) _))]
      ring

private theorem pointwise_marked_le (F : Finset (Finset J)) (E : Finset (J × J))
    (f : J → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hdist : ∀ e ∈ E, e.1 ≠ e.2)
    (hF : ∀ S ∈ F, ∃ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S) :
    (∑ S ∈ F, ∏ i ∈ S, f i) ≤ (∑ e ∈ E, f e.1 * f e.2) * ∏ i, (1+f i) := by
  let g (S : Finset J) := ∏ i ∈ S, f i
  have hg (S : Finset J) : 0 ≤ g S := Finset.prod_nonneg (fun i _ => hf i)
  let hit (e : J × J) (S : Finset J) := e.1 ∈ S ∧ e.2 ∈ S
  have heach (e : J × J) (he : e ∈ E) :
      (∑ S ∈ F, if hit e S then g S else 0) ≤ (f e.1 * f e.2) * ∏ i, (1+f i) := by
    let A := F.filter (hit e)
    let drop (S : Finset J) := (S.erase e.1).erase e.2
    have hrestore (S : Finset J) (hS : S ∈ A) : insert e.1 (insert e.2 (drop S)) = S := by
      have h := (Finset.mem_filter.mp hS).2
      have hm := Finset.mem_erase.mpr ⟨(hdist e he).symm, h.2⟩
      dsimp [drop]
      rw [Finset.insert_erase hm, Finset.insert_erase h.1]
    have hinj : Set.InjOn drop A := fun x hx y hy h => by
      rw [← hrestore x hx, ← hrestore y hy, h]
    have heq (S : Finset J) (hS : S ∈ A) : g S = f e.1 * f e.2 * g (drop S) := by
      have h := (Finset.mem_filter.mp hS).2
      have hm := Finset.mem_erase.mpr ⟨(hdist e he).symm, h.2⟩
      unfold g drop
      rw [← Finset.mul_prod_erase S f h.1, ← Finset.mul_prod_erase (S.erase e.1) f hm, mul_assoc]
    rw [← Finset.sum_filter]
    calc
      _ = (f e.1 * f e.2) * (∑ S ∈ A.image drop, g S) := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
        exact Finset.sum_congr rfl heq
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hf e.1) (hf e.2))
        exact pos_poly_le_product (A.image drop) (fun i (_ : Unit) => f i) () hf
  calc
    _ ≤ ∑ S ∈ F, ∑ e ∈ E, if hit e S then g S else 0 := by
      apply Finset.sum_le_sum
      intro S hS
      obtain ⟨e, he, hitE⟩ := hF S hS
      have h : hit e S := hitE
      exact (if_pos h).ge.trans (Finset.single_le_sum
        (f := fun j => if hit j S then g S else 0) (fun j _ => by
          dsimp only
          split <;> first | exact hg S | exact le_rfl) he)
    _ = ∑ e ∈ E, ∑ S ∈ F, if hit e S then g S else 0 := Finset.sum_comm
    _ ≤ _ := by rw [Finset.sum_mul]; exact Finset.sum_le_sum heach

private theorem positive_marked_fourth (F : Finset (Finset J)) (E : Finset (J × J))
    (f : J → ℝ) (hf : ∀ i, 0 ≤ f i) (hdist : ∀ e ∈ E, e.1 ≠ e.2)
    (hF : ∀ S ∈ F, ∃ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S) :
    (∑ S ∈ F, ∏ i ∈ S, f i)^4 ≤ (∑ e ∈ E, f e.1 * f e.2) * (∏ i, (1+f i))^4 := by
  let P := ∑ S ∈ F, ∏ i ∈ S, f i
  let H := ∏ i, (1+f i)
  let W := ∑ e ∈ E, f e.1 * f e.2
  have h₀ : 0 ≤ P := Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun i _ => hf i))
  have hPH : P ≤ H := pos_poly_le_product F (fun i (_ : Unit) => f i) () hf
  have hW : 0 ≤ W := Finset.sum_nonneg (fun e _ => mul_nonneg (hf e.1) (hf e.2))
  have h₂ : P ≤ W * H := pointwise_marked_le F E f hf hdist hF
  change P^4 ≤ W * H^4
  calc
    _ = P * P^3 := by ring
    _ ≤ (W*H) * H^3 := mul_le_mul h₂ (pow_le_pow_left₀ h₀ hPH 3) (pow_nonneg h₀ _) (mul_nonneg hW (h₀.trans hPH))
    _ = _ := by ring

private theorem conjunction_fourth_tilt (U : Finset I) (G : Cube I → ℝ) (hG : ∀ x, 0 ≤ G x)
    {p q H : ℝ} (hpq : p.HolderConjugate q) (hH : average (fun x => G x ^ (4*q)) ≤ H) :
    average (fun x => allTrue U x * G x ^ 4) ≤
      (((2 : ℝ)^U.card)⁻¹) ^ (1/p) * H ^ (1/q) := by
  have h := average_holder (allTrue U) (fun x => G x ^ 4) hpq
    (allTrue_nonneg U) (fun x => pow_nonneg (hG x) _)
  have hbit (x : Cube I) : allTrue U x ^ p = allTrue U x := by
    unfold allTrue indicator
    split
    · exact Real.one_rpow _
    · exact Real.zero_rpow hpq.pos.ne'
  have he (x : Cube I) : (G x ^ 4) ^ q = G x ^ (4*q) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hG x)]
    norm_num
  simp only [hbit, he, allTrue_mass] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (average_nonneg (fun x => Real.rpow_nonneg (hG x) _)) hH (by positivity [hpq.symm.pos]))
    (by positivity))

/-- The dependent-edge part of a truncated cluster polynomial. Only the
union mass of one marked edge is needed in each summand; choosing the first
Hölder exponent close to one preserves the gain in that union's width. -/
theorem marked_cluster_fourthMoment_le {n r : ℕ} (hr : 0 < r)
    {K : J → Type*} [∀ i, Fintype (K i)] (B : ∀ i, K i → Finset (Fin n))
    (c : ∀ i, K i → ℝ) (hc : ∀ i k, 0 ≤ c i k) (a : J → Cube (Fin n) → ℂ)
    (ha : ∀ i s, ‖a i s‖ ≤ ∑ k, c i k * envelopeCoeff (B i k) s)
    (F : Finset (Finset J)) (E : Finset (J × J)) (hdist : ∀ e ∈ E, e.1 ≠ e.2)
    (hF : ∀ U ∈ F, ∃ e ∈ E, e.1 ∈ U ∧ e.2 ∈ U)
    (S : J → Finset (Fin n)) (hsub : ∀ i k, B i k ⊆ S i)
    (hread : ∀ j, (Finset.univ.filter (fun i => j ∈ S i)).card ≤ r)
    {M L p q : ℝ} (hM : 0 ≤ M) (hcap : ∀ i, (∑ k, c i k) ≤ M)
    (hmass : (∑ i, ∑ k, ((2 : ℝ)^(B i k).card)⁻¹) ≤ L) (hpq : p.HolderConjugate q) :
    average (fun x => ‖clusterPolynomial F (fun i => complexWalshExpansion (a i)) x‖ ^ 4) ≤
      (Real.exp (L * (Real.exp ((r : ℝ) * ((4*q)*M)) - 1) / (r : ℝ)))^(1/q) *
      ∑ e ∈ E, ∑ k : K e.1, ∑ l : K e.2, (c e.1 k * c e.2 l) *
        (((2 : ℝ)^((B e.1 k ∪ B e.2 l).card))⁻¹)^(1/p) := by
  let G (x : Cube (Fin n)) := ∏ i, (1 + clusterEnvelope B c i x)
  let V := Real.exp (L * (Real.exp ((r : ℝ)*((4*q)*M))-1)/(r : ℝ))
  have hG (x) : 0 ≤ G x := Finset.prod_nonneg (fun i _ => by linarith [envelope_nonneg B c hc i x])
  have hV : average (fun x => G x^(4*q)) ≤ V :=
    envelope_product_moment_le hr B c hc S hsub hread hM (by linarith [hpq.symm.pos]) hcap hmass
  refine (polynomial_fourthMoment_majorized B c a ha F).trans ?_
  have hpoint (x : Cube (Fin n)) := positive_marked_fourth F E (fun i => clusterEnvelope B c i x)
    (fun i => envelope_nonneg B c hc i x) hdist hF
  refine (average_mono hpoint).trans ?_
  change average (fun x => (∑ e ∈ E, clusterEnvelope B c e.1 x * clusterEnvelope B c e.2 x) * G x^4) ≤
    V^(1/q) * ∑ e ∈ E, ∑ k : K e.1, ∑ l : K e.2, (c e.1 k * c e.2 l) *
      (((2 : ℝ)^((B e.1 k ∪ B e.2 l).card))⁻¹)^(1/p)
  have hexpand (e : J × J) (x : Cube (Fin n)) :
      clusterEnvelope B c e.1 x * clusterEnvelope B c e.2 x =
      ∑ k : K e.1, ∑ l : K e.2, (c e.1 k * c e.2 l) * allTrue (B e.1 k ∪ B e.2 l) x := by
    unfold clusterEnvelope
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [mul_mul_mul_comm, allTrue_mul]
  simp_rw [hexpand, Finset.sum_mul, mul_assoc, average_finset_sum, average_const_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  apply Finset.sum_le_sum
  intro k _
  apply Finset.sum_le_sum
  intro l _
  have h := conjunction_fourth_tilt (B e.1 k ∪ B e.2 l) G hG hpq hV
  have hh := mul_le_mul_of_nonneg_left h (mul_nonneg (hc e.1 k) (hc e.2 l))
  calc
    _ = (c e.1 k * c e.2 l) * average (fun x => allTrue (B e.1 k ∪ B e.2 l) x * G x^4) := by ring
    _ ≤ _ := hh
    _ = _ := by ring

private theorem dyadic_tilt (N : ℕ) (p : ℝ) :
    (((2:ℝ)^N)⁻¹)^(1/p) = Real.exp (-(Real.log 2)*(N : ℝ)/p) := by
  rw [← Real.exp_log (by norm_num : (0:ℝ) < 2), ← Real.exp_nat_mul,
    ← Real.exp_neg, ← Real.exp_mul, Real.log_exp]
  congr 1
  ring

omit [Fintype I] in
/-- The edge sum in the marked moment is exponentially small in the
minimum width. Orient each edge from a smaller-width endpoint and use
its degree bound to charge the edge to that endpoint. -/
theorem tilted_edge_envelope_sum_le {K : J → Type*} [∀ i, Fintype (K i)]
    (B : ∀ i, K i → Finset I) (c : ∀ i, K i → ℝ) (hc : ∀ i k, 0 ≤ c i k)
    (E : Finset (J × J)) (w : J → ℝ) {p g M D W : ℝ}
    (hp : 0 < p) (hg : p < g) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hW : ∀ i, W ≤ w i) (hcap : ∀ i, (∑ k, c i k) ≤ M)
    (hdeg : ∀ i, ((E.filter (fun e => e.1 = i)).card : ℝ) ≤ D*w i)
    (hgain : ∀ e ∈ E, ∀ k l,
      g * w e.1 ≤ ((B e.1 k ∪ B e.2 l).card : ℝ)) :
    let β := Real.log 2 * (g/p - 1)
    (∑ e ∈ E, ∑ k : K e.1, ∑ l : K e.2, (c e.1 k * c e.2 l) *
      (((2 : ℝ)^((B e.1 k ∪ B e.2 l).card))⁻¹)^(1/p)) ≤
      (M^2 * D * (2/β) * Real.exp (-(β/2) * W)) * ∑ i, Real.exp (-(Real.log 2) * w i) := by
  let β := Real.log 2 * (g/p - 1)
  let m (x : J) := Real.exp (-(Real.log 2) * w x)
  let Q (x : J) := m x * Real.exp (-β*w x)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hβ : 0 < β := mul_pos hlog (sub_pos.mpr ((lt_div_iff₀ hp).mpr (by simpa using hg)))
  have htail (x : J) : w x * Real.exp (-β*w x) ≤ (2/β)*Real.exp (-(β/2)*W) := by
    have h₁ : w x * Real.exp (-(β/2)*w x) ≤ 2/β := by
      apply (le_div_iff₀ hβ).mpr
      have h := ClusterTree.mul_exp_neg_le ((β/2)*w x)
      rw [show -(β/2*w x) = -(β/2)*w x by ring] at h
      nlinarith
    calc
      _ = (w x * Real.exp (-(β/2)*w x)) * Real.exp (-(β/2)*w x) := by
        rw [show -β*w x = -(β/2)*w x + -(β/2)*w x by ring, Real.exp_add, mul_assoc]
      _ ≤ _ := mul_le_mul h₁ (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (hW x) (neg_nonpos.mpr (half_pos hβ).le))) (Real.exp_pos _).le (by positivity)
  have hb (e : J × J) (he : e ∈ E) (k : K e.1) (l : K e.2) :
      (((2:ℝ)^((B e.1 k ∪ B e.2 l).card))⁻¹)^(1/p) ≤ Q e.1 := by
    rw [dyadic_tilt]
    unfold Q m
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonpos_left (hgain e he k l) (neg_nonpos.mpr hlog.le)
    calc
      _ ≤ -(Real.log 2) * (g*w e.1) / p := div_le_div_of_nonneg_right h hp.le
      _ = _ := by unfold β; ring
  have heach (e : J × J) (he : e ∈ E) :
      (∑ k : K e.1, ∑ l : K e.2, (c e.1 k * c e.2 l) *
        (((2 : ℝ)^((B e.1 k ∪ B e.2 l).card))⁻¹)^(1/p)) ≤ M^2 * Q e.1 := by
    calc
      _ ≤ ∑ k : K e.1, ∑ l : K e.2, (c e.1 k * c e.2 l) * Q e.1 :=
        Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun l _ =>
          mul_le_mul_of_nonneg_left (hb e he k l) (mul_nonneg (hc e.1 k) (hc e.2 l))))
      _ = ((∑ k, c e.1 k) * (∑ l, c e.2 l)) * Q e.1 := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by simpa only [pow_two] using (mul_le_mul (hcap e.1) (hcap e.2)
          (Finset.sum_nonneg (fun k _ => hc e.2 k)) hM))
        (by unfold Q m; positivity)
  have hroot (x : J) :
      (∑ _e ∈ E.filter (fun e => e.1 = x), M^2*Q x) ≤
        (M^2*D*(2/β)*Real.exp (-(β/2)*W)) * m x := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    calc
      _ ≤ (D*w x) * (M^2*Q x) := mul_le_mul_of_nonneg_right (hdeg x) (by unfold Q m; positivity)
      _ = (M^2 * D * m x) * (w x * Real.exp (-β*w x)) := by unfold Q; ring
      _ ≤ (M^2 * D * m x) * ((2/β)*Real.exp (-(β/2)*W)) :=
        mul_le_mul_of_nonneg_left (htail x) (by unfold m; positivity)
      _ = _ := by ring
  change _ ≤ (M^2*D*(2/β)*Real.exp (-(β/2)*W)) * ∑ i, m i
  calc
    _ ≤ ∑ e ∈ E, M^2 * Q e.1 := Finset.sum_le_sum heach
    _ = ∑ x, ∑ _e ∈ E.filter (fun e => e.1 = x), M^2*Q x := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset J))
        (fun e _ => Finset.mem_univ e.1)]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro e he
      rw [(Finset.mem_filter.mp he).2]
    _ ≤ ∑ x, (M^2*D*(2/β)*Real.exp (-(β/2)*W)) * m x := Finset.sum_le_sum (fun x _ => hroot x)
    _ = _ := by rw [← Finset.mul_sum]

/-- The quantitative dependent-edge fourth-moment bound of B.8. The
required separation is a lower bound on every union of two envelopes
from adjacent clusters. The moment bound is exponential in `L` and
decays exponentially in the minimum width `W`. -/
theorem dependent_cluster_fourthMoment_le {n r : ℕ} (hr : 0 < r)
    {K : J → Type*} [∀ i, Fintype (K i)] (B : ∀ i, K i → Finset (Fin n))
    (c : ∀ i, K i → ℝ) (hc : ∀ i k, 0 ≤ c i k) (a : J → Cube (Fin n) → ℂ)
    (ha : ∀ i s, ‖a i s‖ ≤ ∑ k, c i k * envelopeCoeff (B i k) s)
    (F : Finset (Finset J)) (E : Finset (J × J)) (hdist : ∀ e ∈ E, e.1 ≠ e.2)
    (hF : ∀ U ∈ F, ∃ e ∈ E, e.1 ∈ U ∧ e.2 ∈ U)
    (S : J → Finset (Fin n)) (hsub : ∀ i k, B i k ⊆ S i)
    (hread : ∀ j, (Finset.univ.filter (fun i => j ∈ S i)).card ≤ r)
    (w : J → ℝ) {M L p q g D W : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hcap : ∀ i, (∑ k, c i k) ≤ M) (hW : ∀ i, W ≤ w i)
    (hmass : (∑ i, ∑ k, ((2 : ℝ)^(B i k).card)⁻¹) ≤ L) (hpq : p.HolderConjugate q)
    (hg : p < g) (hdeg : ∀ i, ((E.filter (fun e => e.1 = i)).card : ℝ) ≤ D*w i)
    (hgain : ∀ e ∈ E, ∀ k l, g*w e.1 ≤ ((B e.1 k ∪ B e.2 l).card : ℝ)) :
    let β := Real.log 2 * (g/p - 1)
    average (fun x => ‖clusterPolynomial F (fun i => complexWalshExpansion (a i)) x‖ ^ 4) ≤
      (Real.exp (L * (Real.exp ((r : ℝ) * ((4*q)*M)) - 1) / (r : ℝ)))^(1/q) *
        ((M^2 * D * (2/β) * Real.exp (-(β/2)*W)) * ∑ i, Real.exp (-(Real.log 2)*w i)) := by
  refine (marked_cluster_fourthMoment_le hr B c hc a ha F E hdist hF S hsub hread hM hcap hmass hpq).trans ?_
  exact mul_le_mul_of_nonneg_left
    (tilted_edge_envelope_sum_le B c hc E w hpq.pos hg hM hD hW hcap hdeg hgain)
    (Real.rpow_nonneg (Real.exp_pos _).le _)

end
end LeanPapers.LowRankCuts
