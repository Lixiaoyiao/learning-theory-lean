import LeanPapers.LowRankCuts.ReadDNF
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Option

/-! The finite Hölder inequality used in Appendix B.2. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators

noncomputable section

private theorem average_finset_sum {Ω A : Type*} [Fintype Ω] (S : Finset A)
    (f : A → Ω → ℝ) :
    average (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, average (f i) := by
  simp only [average, Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem average_eq_zero_of_nonneg {Ω : Type*} [Fintype Ω] {f : Ω → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hzero : average f = 0) (x : Ω) : f x = 0 := by
  classical
  haveI : Nonempty Ω := ⟨x⟩
  have hc : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  have hs : (∑ y, f y) = 0 :=
    (mul_eq_zero.mp hzero).resolve_left (inv_ne_zero hc.ne')
  have hx := Finset.single_le_sum (f := f) (fun j _ => hf j) (Finset.mem_univ x)
  rw [hs] at hx
  exact le_antisymm hx (hf x)

private theorem rpow_inv_nat_pow (r : ℕ) (hr : 0 < r) {a : ℝ} (ha : 0 ≤ a) :
    (a ^ ((r : ℝ)⁻¹)) ^ r = a := by
  have hR : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha, inv_mul_cancel₀ hR, Real.rpow_one]

private theorem nat_pow_rpow_inv (r : ℕ) (hr : 0 < r) {a : ℝ} (ha : 0 ≤ a) :
    (a ^ r) ^ ((r : ℝ)⁻¹) = a := by
  have hR : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha, mul_inv_cancel₀ hR, Real.rpow_one]

/-- Uniform Hölder with at most `r` factors, proved by normalization and
weighted AM–GM. The slack weight is placed on the constant function one. -/
theorem average_prod_le_rpow_average_pow {Ω A : Type*} [Fintype Ω] [Nonempty Ω]
    [Fintype A] (r : ℕ) (hr : 0 < r) (hcard : Fintype.card A ≤ r)
    (f : A → Ω → ℝ) (hf : ∀ i x, 0 ≤ f i x) :
    average (fun x => ∏ i, f i x) ≤ ∏ i, (average (fun x => f i x ^ r)) ^ ((r : ℝ)⁻¹) := by
  classical
  let R : ℝ := r
  have hR : 0 < R := by dsimp [R]; exact_mod_cast hr
  let moment (i : A) := average (fun x => f i x ^ r)
  let norm (i : A) := moment i ^ R⁻¹
  have hm (i : A) : 0 ≤ moment i := average_nonneg (fun x => pow_nonneg (hf i x) _)
  by_cases hzero : ∃ i, moment i = 0
  · obtain ⟨i, hi⟩ := hzero
    have hz (x : Ω) : f i x = 0 :=
      (pow_eq_zero_iff hr.ne').mp (average_eq_zero_of_nonneg (fun y => pow_nonneg (hf i y) _) hi x)
    have hz' (x : Ω) : (∏ i, f i x) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (hz x)
    have hN : 0 ≤ ∏ i, norm i := Finset.prod_nonneg (fun j _ => Real.rpow_nonneg (hm j) _)
    change average (fun x => ∏ i, f i x) ≤ ∏ i, norm i
    simp only [hz', average_const]
    exact hN
  · have hm_pos (i : A) : 0 < moment i := lt_of_le_of_ne (hm i) (fun h => hzero ⟨i, h.symm⟩)
    have hn (i : A) : 0 < norm i := Real.rpow_pos_of_pos (hm_pos i) _
    let g (i : A) (x : Ω) := f i x / norm i
    have hg (i : A) (x : Ω) : 0 ≤ g i x := div_nonneg (hf i x) (hn i).le
    have hg_avg (i : A) : average (fun x => g i x ^ r) = 1 := by
      change average (fun x => (f i x / norm i) ^ r) = 1
      simp_rw [div_pow, div_eq_mul_inv]
      rw [average_mul_const]
      have hnorm : norm i ^ r = moment i := rpow_inv_nat_pow r hr (hm i)
      change moment i * (norm i ^ r)⁻¹ = 1
      rw [hnorm, mul_inv_cancel₀ (hm_pos i).ne']
    let aCount : ℝ := Fintype.card A
    have hac : aCount ≤ R := by dsimp [aCount, R]; exact_mod_cast hcard
    let w : Option A → ℝ := fun i => i.elim (1 - aCount * R⁻¹) (fun _ => R⁻¹)
    let v (x : Ω) : Option A → ℝ := fun i => i.elim 1 (fun j => g j x ^ r)
    have hweights : (∑ i, w i) = 1 := by
      rw [Fintype.sum_option]
      simp [w, aCount, nsmul_eq_mul]
    have hwn (i : Option A) : 0 ≤ w i := by
      cases i with
      | none =>
        change 0 ≤ 1 - aCount * R⁻¹
        apply sub_nonneg.mpr
        rw [← div_eq_mul_inv, div_le_one hR]
        exact hac
      | some i => exact inv_nonneg.mpr hR.le
    have hpoint (x : Ω) : (∏ i, g i x) ≤ ∑ i, w i * v x i := by
      have hAM := Real.geom_mean_le_arith_mean_weighted Finset.univ w (v x)
        (fun i _ => hwn i) hweights (fun i _ => by cases i <;> simp [v, hg])
      rw [Fintype.prod_option] at hAM
      have hsimp (i : A) : (g i x ^ r) ^ R⁻¹ = g i x := nat_pow_rpow_inv r hr (hg i x)
      simpa [w, v, hsimp] using hAM
    have hprod : average (fun x => ∏ i, g i x) ≤ 1 := by
      apply (average_mono hpoint).trans
      rw [average_finset_sum]
      simp_rw [average_const_mul]
      have hV (i : Option A) : average (fun x => v x i) = 1 := by
        cases i with
        | none => exact average_const 1
        | some i => exact hg_avg i
      simp_rw [hV, mul_one]
      exact hweights.le
    have hfactor (x : Ω) : (∏ i, f i x) = (∏ i, g i x) * ∏ i, norm i := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      exact (div_mul_cancel₀ _ (hn i).ne').symm
    change average (fun x => ∏ i, f i x) ≤ ∏ i, norm i
    simp_rw [hfactor]
    rw [average_mul_const]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hprod (Finset.prod_nonneg (fun i _ => (hn i).le))


private theorem average_cube_cons {n : ℕ} (f : Cube (Fin (n + 1)) → ℝ) :
    average f = average (fun x : Cube (Fin n) => average (fun b : Bool => f (Fin.cons b x))) := by
  let e : Cube (Fin n) × Bool ≃ Cube (Fin (n+1)) :=
    (Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ => Bool))
  exact (average_equiv e f).symm.trans (average_prod (fun p : Cube (Fin n) × Bool => f (e p)))

/-- Coordinates declared in the support suffice to evaluate the function. -/
def CubeDependsOn {n : ℕ} (S : Finset (Fin n)) (f : Cube (Fin n) → ℝ) : Prop :=
  ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y

private theorem local_cube_step {n r : ℕ} {A : Type*} [Fintype A]
    (hr : 0 < r) (support : A → Finset (Fin (n + 1)))
    (f : A → Cube (Fin (n + 1)) → ℝ) (hf : ∀ i x, 0 ≤ f i x)
    (hdep : ∀ i, CubeDependsOn (support i) (f i))
    (hread : (Finset.univ.filter (fun i => 0 ∈ support i)).card ≤ r)
    (x : Cube (Fin n)) :
    average (fun b : Bool => ∏ i, f i (Fin.cons b x)) ≤
      ∏ i, (average (fun b : Bool => f i (Fin.cons b x) ^ r)) ^ ((r : ℝ)⁻¹) := by
  classical
  let S := Finset.univ.filter (fun i => 0 ∈ support i)
  let T := Finset.univ.filter (fun i => 0 ∉ support i)
  let N (i : A) := (average (fun b : Bool => f i (Fin.cons b x) ^ r)) ^ ((r : ℝ)⁻¹)
  have hR : Fintype.card ↥S ≤ r := by
    rw [Fintype.card_coe]
    exact hread
  have hsame (i : A) (hi : 0 ∉ support i) (b : Bool) :
      f i (Fin.cons b x) = f i (Fin.cons false x) := by
    apply hdep i
    intro j hj
    cases j using Fin.cases with
    | zero => exact (hi hj).elim
    | succ j => simp
  have hN (i : A) (hi : i ∈ T) : N i = f i (Fin.cons false x) := by
    have hn : 0 ∉ support i := (Finset.mem_filter.mp hi).2
    unfold N
    simp_rw [hsame i hn, average_const]
    exact nat_pow_rpow_inv r hr (hf i _)
  have hsplit (b : Bool) : (∏ i, f i (Fin.cons b x)) =
      (∏ i ∈ S, f i (Fin.cons b x)) * ∏ i ∈ T, f i (Fin.cons false x) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => 0 ∈ support i)]
    apply congrArg (fun t => (∏ i ∈ S, f i (Fin.cons b x)) * t)
    exact Finset.prod_congr rfl (fun i hi => hsame i (Finset.mem_filter.mp hi).2 b)
  have hlocal := average_prod_le_rpow_average_pow r hr hR
    (fun i : ↥S => fun b : Bool => f i.val (Fin.cons b x)) (fun i b => hf i.val _)
  have hcast (g : A → ℝ) : (∏ i : ↥S, g i.val) = ∏ i ∈ S, g i := by
    rw [Finset.univ_eq_attach]
    exact Finset.prod_attach S g
  have hloc :
      average (fun b : Bool => ∏ i ∈ S, f i (Fin.cons b x)) ≤ ∏ i ∈ S, N i := by
    have hfn : (fun b : Bool => ∏ i : ↥S, f i.val (Fin.cons b x)) =
        fun b => ∏ i ∈ S, f i (Fin.cons b x) := funext (fun b => hcast (fun i => f i (Fin.cons b x)))
    rw [hfn] at hlocal
    change _ ≤ ∏ i : ↥S, N i.val at hlocal
    rwa [hcast] at hlocal
  simp only [hsplit]
  rw [average_mul_const]
  change _ ≤ ∏ i, N i
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => 0 ∈ support i)]
  have heq : (∏ i ∈ T, N i) = ∏ i ∈ T, f i (Fin.cons false x) :=
    Finset.prod_congr rfl hN
  change _ ≤ (∏ i ∈ S, N i) * ∏ i ∈ T, N i
  rw [heq]
  exact mul_le_mul_of_nonneg_right hloc (Finset.prod_nonneg (fun i _ => hf i _))

set_option maxHeartbeats 700000 in
/-- Read- Hölder on the uniform Boolean cube. The proof eliminates one
coordinate at a time, retaining the declared supports on the remaining bits. -/
theorem read_holder {n r : ℕ} {A : Type*} [Fintype A]
    (hr : 0 < r) (support : A → Finset (Fin n)) (f : A → Cube (Fin n) → ℝ)
    (hf : ∀ i x, 0 ≤ f i x) (hdep : ∀ i, CubeDependsOn (support i) (f i))
    (hread : ∀ j, (Finset.univ.filter (fun i => j ∈ support i)).card ≤ r) :
    average (fun x => ∏ i, f i x) ≤
      ∏ i, (average (fun x => f i x ^ r)) ^ ((r : ℝ)⁻¹) := by
  classical
  induction n with
  | zero =>
    let x₀ : Cube (Fin 0) := Fin.elim0
    have hconst (i : A) (x : Cube (Fin 0)) : f i x = f i x₀ :=
      congrArg (f i) (Subsingleton.elim x x₀)
    simp_rw [hconst, average_const, nat_pow_rpow_inv r hr (hf _ _)]
    exact le_rfl
  | succ n ih =>
    let su (i : A) : Finset (Fin n) :=
      Finset.univ.filter (fun j => j.succ ∈ support i)
    let g (i : A) (x : Cube (Fin n)) :=
      (average (fun b : Bool => f i (Fin.cons b x) ^ r)) ^ ((r : ℝ)⁻¹)
    have hG (i : A) (x : Cube (Fin n)) : 0 ≤ g i x :=
      Real.rpow_nonneg (average_nonneg (fun b => pow_nonneg (hf i _) _)) _
    have hdepG (i : A) : CubeDependsOn (su i) (g i) := by
      intro x y hxy
      unfold g
      congr 2
      funext b
      have he : f i (Fin.cons b x) = f i (Fin.cons b y) := by
        apply hdep i
        intro j hj
        cases j using Fin.cases with
        | zero => simp
        | succ j =>
          simpa using hxy j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
      rw [he]
    have hreadG (j : Fin n) : (Finset.univ.filter (fun i => j ∈ su i)).card ≤ r := by
      simpa [su] using hread j.succ
    calc
      _ = average (fun x : Cube (Fin n) => average (fun b : Bool => ∏ i, f i (Fin.cons b x))) :=
        average_cube_cons (fun x => ∏ i, f i x)
      _ ≤ average (fun x : Cube (Fin n) => ∏ i, g i x) :=
        average_mono (local_cube_step hr support f hf hdep (hread 0))
      _ ≤ ∏ i, (average (fun x => g i x ^ r)) ^ ((r : ℝ)⁻¹) := ih su g hG hdepG hreadG
      _ = _ := by
        apply Finset.prod_congr rfl
        intro i _
        have hpow (x : Cube (Fin n)) :
            g i x ^ r = average (fun b : Bool => f i (Fin.cons b x) ^ r) :=
          rpow_inv_nat_pow r hr (average_nonneg (fun b => pow_nonneg (hf i _) _))
        simp_rw [hpow]
        rw [← average_cube_cons (fun x => f i x ^ r)]


/-- First bound of (11): probability that none of the read-bounded indicators fires. -/
theorem read_no_activation {n r : ℕ} {A : Type*} [Fintype A]
    (hr : 0 < r) (support : A → Finset (Fin n)) (T : A → Cube (Fin n) → ℝ)
    (hbit : ∀ i x, T i x = 0 ∨ T i x = 1)
    (hdep : ∀ i, CubeDependsOn (support i) (T i))
    (hread : ∀ j, (Finset.univ.filter (fun i => j ∈ support i)).card ≤ r) :
    average (fun x => ∏ i, (1 - T i x)) ≤
      Real.exp (-(∑ i, average (T i)) / (r : ℝ)) := by
  let p (i : A) := average (T i)
  have hnn (i : A) (x : Cube (Fin n)) : 0 ≤ 1 - T i x :=
    (hbit i x).elim (fun e => by simp [e]) (fun e => by simp [e])
  have hmoment (i : A) : average (fun x => (1 - T i x) ^ r) = 1 - p i := by
    have hpow (x : Cube (Fin n)) : (1 - T i x) ^ r = 1 - T i x :=
      (hbit i x).elim (fun e => by simp [e]) (fun e => by simp [e, hr.ne'])
    simp_rw [hpow, average_sub, average_const, p]
  have hle := read_holder hr support (fun i x => 1 - T i x) hnn
    (fun i x y h => congrArg (fun t : ℝ => 1 - t) (hdep i x y h)) hread
  calc
    _ ≤ ∏ i, (1 - p i) ^ ((r : ℝ)⁻¹) := by simpa only [hmoment] using hle
    _ ≤ ∏ i, Real.exp (-p i * (r : ℝ)⁻¹) := by
      apply Finset.prod_le_prod
      · intro i _
        exact Real.rpow_nonneg (by rw [← hmoment]; exact average_nonneg fun x => pow_nonneg (hnn i x) _) _
      · intro i _
        rw [Real.exp_mul]
        apply Real.rpow_le_rpow
        · rw [← hmoment]
          exact average_nonneg fun x => pow_nonneg (hnn i x) _
        · linarith [Real.add_one_le_exp (-p i)]
        · positivity
    _ = _ := by
      rw [← Real.exp_sum, ← Finset.sum_mul, Finset.sum_neg_distrib, div_eq_mul_inv]

/-- Second bound of (11): exponential moment of the number of fired indicators. -/
theorem read_exp_moment {n r : ℕ} {A : Type*} [Fintype A]
    (hr : 0 < r) (support : A → Finset (Fin n)) (T : A → Cube (Fin n) → ℝ)
    (hbit : ∀ i x, T i x = 0 ∨ T i x = 1)
    (hdep : ∀ i, CubeDependsOn (support i) (T i))
    (hread : ∀ j, (Finset.univ.filter (fun i => j ∈ support i)).card ≤ r)
    (t : ℝ) :
    average (fun x => Real.exp (t * ∑ i, T i x)) ≤
      Real.exp ((∑ i, average (T i)) * (Real.exp ((r : ℝ) * t) - 1) / (r : ℝ)) := by
  let p (i : A) := average (T i)
  let a := Real.exp ((r : ℝ) * t) - 1
  have hmoment (i : A) :
      average (fun x => Real.exp (t * T i x) ^ r) = 1 + p i * a := by
    have hpoint (x : Cube (Fin n)) :
        Real.exp (t * T i x) ^ r = 1 + T i x * a := by
      rcases hbit i x with e | e
      · simp [e]
      · simp [e, a, ← Real.exp_nat_mul]
    simp_rw [hpoint, average_add, average_const, average_mul_const, p]
  have hle := read_holder hr support (fun i x => Real.exp (t * T i x))
    (fun _ _ => (Real.exp_pos _).le)
    (fun i x y h => congrArg (fun z : ℝ => Real.exp (t * z)) (hdep i x y h)) hread
  have hleft (x : Cube (Fin n)) : Real.exp (t * ∑ i, T i x) = ∏ i, Real.exp (t * T i x) := by
    rw [Finset.mul_sum, Real.exp_sum]
  simp_rw [hleft]
  calc
    _ ≤ ∏ i, (1 + p i * a) ^ ((r : ℝ)⁻¹) := by simpa only [hmoment] using hle
    _ ≤ ∏ i, Real.exp (p i * a * (r : ℝ)⁻¹) := by
      have hnonneg (i : A) : 0 ≤ 1 + p i * a := by
        rw [← hmoment]
        exact average_nonneg (fun x => pow_nonneg (Real.exp_pos _).le _)
      apply Finset.prod_le_prod
      · intro i _
        exact Real.rpow_nonneg (hnonneg i) _
      · intro i _
        rw [Real.exp_mul]
        exact Real.rpow_le_rpow (hnonneg i)
          (by linarith [Real.add_one_le_exp (p i * a)]) (by positivity)
    _ = _ := by
      rw [← Real.exp_sum, ← Finset.sum_mul, ← Finset.sum_mul, div_eq_mul_inv]


/-- Dense-fiber bound for the signed OR in Lemma B.3(2). -/
theorem read_signedOr_distance_to_one {n r : ℕ} {A : Type*} [Fintype A]
    (hr : 0 < r) (support : A → Finset (Fin n)) (T : A → Cube (Fin n) → ℝ)
    (hbit : ∀ i x, T i x = 0 ∨ T i x = 1)
    (hdep : ∀ i, CubeDependsOn (support i) (T i))
    (hread : ∀ j, (Finset.univ.filter (fun i => j ∈ support i)).card ≤ r) :
    l2Norm (fun x => (1 - 2 * (∏ i, (1 - T i x))) - 1) ≤
      2 * Real.exp (-(∑ i, average (T i)) / (2 * (r : ℝ))) := by
  let P (x : Cube (Fin n)) := ∏ i, (1 - T i x)
  let w (x : Cube (Fin n)) := (1 - 2 * P x) - 1
  let termMass := ∑ i, average (T i)
  have hP (x : Cube (Fin n)) : P x = 0 ∨ P x = 1 := by
    by_cases h : ∃ i, T i x = 1
    · obtain ⟨i, hi⟩ := h
      exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]))
    · right
      apply Finset.prod_eq_one
      intro i _
      rcases hbit i x with e | e
      · simp [e]
      · exact (h ⟨i, e⟩).elim
  have hsq : l2Norm w ^ 2 = 4 * average P := by
    rw [l2Norm_sq, l2Sq, ← average_const_mul]
    apply congrArg average
    funext x
    change ((1 - 2 * P x) - 1)^2 = 4 * P x
    rcases hP x with h | h <;> norm_num [h]
  have hnorm : 0 ≤ l2Norm w := Real.sqrt_nonneg _
  have hpos : 0 ≤ 2 * Real.exp (-termMass / (2 * (r : ℝ))) := by positivity
  have hab : (2 * Real.exp (-termMass / (2 * (r : ℝ))))^2 =
      4 * Real.exp (-termMass / (r : ℝ)) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    norm_num
    ring
  apply (sq_le_sq₀ hnorm hpos).mp
  rw [hsq, hab]
  exact mul_le_mul_of_nonneg_left (read_no_activation hr support T hbit hdep hread) (by norm_num)

/-- Exponential tilting of a read-bounded count, used for the short-term
inclusion-exclusion error and for degree truncation. -/
theorem read_count_tail {n r : ℕ} {A : Type*} [Fintype A]
    (hr : 0 < r) (support : A → Finset (Fin n)) (T : A → Cube (Fin n) → ℝ)
    (hbit : ∀ i x, T i x = 0 ∨ T i x = 1)
    (hdep : ∀ i, CubeDependsOn (support i) (T i))
    (hread : ∀ j, (Finset.univ.filter (fun i => j ∈ support i)).card ≤ r)
    (a t L : ℝ) (hat : a ≤ t) :
    average (fun x => if L < ∑ i, T i x then Real.exp (a * ∑ i, T i x) else 0) ≤
      Real.exp (-(t-a)*L + (∑ i, average (T i)) * (Real.exp ((r : ℝ) * t) - 1) / (r : ℝ)) := by
  let M (x : Cube (Fin n)) := ∑ i, T i x
  have hpoint (x : Cube (Fin n)) :
      (if L < M x then Real.exp (a * M x) else 0) ≤
        Real.exp (-(t-a)*L) * Real.exp (t * M x) := by
    by_cases h : L < M x
    · rw [if_pos h, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hat) (sub_nonneg.mpr h.le)]
    · rw [if_neg h]
      positivity
  refine (average_mono hpoint).trans ?_
  rw [average_const_mul, Real.exp_add]
  exact mul_le_mul_of_nonneg_left (read_exp_moment hr support T hbit hdep hread t)
    (Real.exp_pos _).le


/-- The exponential dense-fiber bound applied to the actual conjunction
semantics, with the exact activation masses for uniform Boolean inputs. -/
theorem read_dnf_distance_to_one {n r : ℕ} {A : Type*} [Fintype A]
    (hr : 0 < r) (term : A → Conjunction (Fin n))
    (hread : readOutside Finset.univ term ∅ r) :
    l2Norm (fun x => dnfSign Finset.univ (fun i => (term i).holds) x - 1) ≤
      2 * Real.exp (-(∑ i, ((2 : ℝ)^((term i).support.card))⁻¹) / (2 * (r : ℝ))) := by
  classical
  let I (i : A) := indicator (term i).holds
  have hbit (i : A) (x : Cube (Fin n)) : I i x = 0 ∨ I i x = 1 := by
    by_cases h : (term i).holds x <;> simp [I, indicator, h]
  have hdep (i : A) : CubeDependsOn (term i).support (I i) := by
    intro x y hxy
    have he : (term i).holds x ↔ (term i).holds y := by
      constructor
      · exact fun h j hj => (hxy j hj).symm.trans (h j hj)
      · exact fun h j hj => (hxy j hj).trans (h j hj)
    simp [I, indicator, he]
  have hread' (j : Fin n) : (Finset.univ.filter (fun i => j ∈ (term i).support)).card ≤ r := by
    refine (Finset.card_le_card ?_).trans (hread j (Finset.notMem_empty j))
    intro i hi
    simpa only [Finset.mem_filter] using hi
  have hes (x : Cube (Fin n)) : dnfSign Finset.univ (fun i => (term i).holds) x =
      1 - 2 * (∏ i, (1 - I i x)) := by
    by_cases h : ∃ i, (term i).holds x
    · obtain ⟨i, hi⟩ := h
      have hp : (∏ i, (1 - I i x)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [I, indicator, hi])
      have hex : ∃ t ∈ Finset.univ, (term t).holds x := ⟨i, Finset.mem_univ i, hi⟩
      unfold dnfSign
      rw [if_pos hex, hp, mul_zero, sub_zero]
    · have hp : (∏ i, (1 - I i x)) = 1 := by
        apply Finset.prod_eq_one
        intro i _
        have hno : ¬ (term i).holds x := fun hi => h ⟨i, hi⟩
        simp [I, indicator, hno]
      norm_num [dnfSign, hp, h]
  simp_rw [hes]
  have hm (i : A) : average (I i) = ((2 : ℝ)^((term i).support.card))⁻¹ :=
    conjunction_mass (term i)
  simpa only [hm] using read_signedOr_distance_to_one hr (fun i => (term i).support)
    I hbit hdep hread'

end
end LeanPapers.LowRankCuts

