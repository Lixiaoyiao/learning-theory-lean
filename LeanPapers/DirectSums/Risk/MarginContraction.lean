import LeanPapers.DirectSums.Risk.CompressionGeneralization

/-! Finite Rademacher contraction for rounding a fractional partial cover. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

def fairBit : Law Bool where
  mass _ := 1/2
  mass_nonneg _ := by norm_num
  sum_mass := by simp

theorem fairBit_expect (f : Bool → ℝ) : fairBit.expect f = (f false + f true) / 2 := by
  simp only [Law.expect, fairBit, Fintype.sum_bool]
  ring

def rademacherSign (b : Bool) : ℝ := if b then 1 else -1

theorem abs_rademacherSign (b : Bool) : |rademacherSign b| = 1 := by cases b <;> norm_num [rademacherSign]

private theorem iid_sign_sum_square (n : ℕ) (c : Fin n → ℝ) :
    (Law.pi (fun _ : Fin n => fairBit)).expect (fun s => (∑ i, rademacherSign (s i) * c i)^2) = ∑ i, c i^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Law.expect_iid_insert fairBit 0, Fin.sum_univ_succ (f := fun i : Fin (n+1) => c i^2)]
    have he (s : Fin n → Bool) : fairBit.expect (fun b =>
        (∑ i, rademacherSign (@Fin.insertNth n (fun _ => Bool) (0 : Fin (n+1)) b s i) * c i)^2) =
        c 0 ^ 2 + (∑ i : Fin n, rademacherSign (s i) * c i.succ)^2 := by
      rw [fairBit_expect]
      simp only [Fin.sum_univ_succ, Fin.insertNth_apply_same, ← Fin.succAbove_zero, Fin.insertNth_apply_succAbove]
      simp only [Fin.succAbove_zero, rademacherSign, Bool.false_eq_true, if_false, if_true, neg_one_mul, one_mul]
      ring
    simp_rw [he, Law.expect_add, Law.expect_const, ih]

private theorem iid_sign_sum_abs_le (n : ℕ) (c : Fin n → ℝ) (hc : ∀ i, |c i| ≤ 1) :
    (Law.pi (fun _ : Fin n => fairBit)).expect (fun s => |∑ i, rademacherSign (s i) * c i|) ≤ Real.sqrt n := by
  let Q := Law.pi (fun _ : Fin n => fairBit)
  let F (s : Fin n → Bool) := ∑ i, rademacherSign (s i) * c i
  let μ := Q.expect (fun s => |F s|)
  have hμ : 0 ≤ μ := Q.expect_nonneg _ (fun _ => abs_nonneg _)
  have he (s : Fin n → Bool) : (|F s| - μ)^2 = F s^2 - 2*μ*|F s| + μ^2 := by
    rw [sub_pow_two, sq_abs]
    ring
  have hvar := Q.expect_nonneg (fun s => (|F s| - μ)^2) (fun _ => sq_nonneg _)
  simp only [he, Law.expect_add, Law.expect_sub, Law.expect_mul_left, Law.expect_const] at hvar
  change 0 ≤ Q.expect (fun s => F s ^ 2) - 2 * μ * μ + μ ^ 2 at hvar
  have hs : Q.expect (fun s => F s^2) = ∑ i, c i^2 := iid_sign_sum_square n c
  rw [hs] at hvar
  have hb : (∑ i, c i^2) ≤ (n : ℝ) := by
    calc
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum (fun i _ => by
        have he := pow_le_pow_left₀ (abs_nonneg (c i)) (hc i) 2
        rwa [sq_abs, one_pow] at he)
      _ = _ := by simp [nsmul_eq_mul]
  change μ ≤ Real.sqrt n
  exact (Real.le_sqrt hμ (by positivity)).mpr (by nlinarith)

section Maximum

variable {Θ : Type*} [Fintype Θ] [Nonempty Θ]

private def maxScore (f : Θ → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty f

private theorem le_maxScore (f : Θ → ℝ) (i : Θ) : f i ≤ maxScore f :=
  Finset.le_sup' f (Finset.mem_univ i)

private theorem maxScore_le (f : Θ → ℝ) (a : ℝ) (h : ∀ i, f i ≤ a) : maxScore f ≤ a :=
  Finset.sup'_le Finset.univ_nonempty f (fun i _ => h i)

private theorem maxScore_attained (f : Θ → ℝ) : ∃ i, maxScore f = f i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  exact ⟨i, hi⟩

private theorem maxScore_mono {f g : Θ → ℝ} (h : ∀ i, f i ≤ g i) : maxScore f ≤ maxScore g :=
  maxScore_le _ _ (fun i => (h i).trans (le_maxScore g i))

private theorem maxScore_add_le (f g : Θ → ℝ) : maxScore (fun i => f i + g i) ≤ maxScore f + maxScore g :=
  maxScore_le _ _ (fun i => add_le_add (le_maxScore f i) (le_maxScore g i))

private theorem maxScore_mul_of_nonneg (a : ℝ) (ha : 0 ≤ a) (f : Θ → ℝ) :
    maxScore (fun i => a * f i) = a * maxScore f := by
  obtain ⟨i, hi⟩ := maxScore_attained f
  exact le_antisymm (maxScore_le _ _ (fun j => mul_le_mul_of_nonneg_left (le_maxScore f j) ha))
    (by rw [hi]; exact le_maxScore (fun j => a * f j) i)

private theorem maxScore_rademacher_step (A z : Θ → ℝ) (φ : ℝ → ℝ) (L : ℝ)
    (hlip : ∀ a b, |φ a - φ b| ≤ L * |a - b|) :
    maxScore (fun i => A i - φ (z i)) + maxScore (fun i => A i + φ (z i)) ≤
      maxScore (fun i => A i - L * z i) + maxScore (fun i => A i + L * z i) := by
  obtain ⟨i, hi⟩ := maxScore_attained (fun i => A i - φ (z i))
  obtain ⟨j, hj⟩ := maxScore_attained (fun i => A i + φ (z i))
  rw [hi, hj]
  have h := (le_abs_self (φ (z j) - φ (z i))).trans (hlip (z j) (z i))
  rcases le_total (z i) (z j) with he | he
  · rw [abs_of_nonneg (sub_nonneg.mpr he)] at h
    have hn := add_le_add (le_maxScore (fun i => A i - L * z i) i) (le_maxScore (fun i => A i + L * z i) j)
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr he)] at h
    have hn := add_le_add (le_maxScore (fun i => A i - L * z i) j) (le_maxScore (fun i => A i + L * z i) i)
    linarith

/-- Replacing each summand by an `L`-Lipschitz transform increases its expected
signed maximum by at most `L`. This version uses an exact finite iid sign law. -/
theorem finite_rademacher_contraction {n : ℕ} (z : Fin n → Θ → ℝ) (φ : ℝ → ℝ) (L : ℝ)
    (hlip : ∀ a b, |φ a - φ b| ≤ L * |a - b|) :
    (Law.pi (fun _ : Fin n => fairBit)).expect (fun s => maxScore (fun θ => ∑ i, rademacherSign (s i) * φ (z i θ))) ≤
    (Law.pi (fun _ : Fin n => fairBit)).expect (fun s => maxScore (fun θ => ∑ i, rademacherSign (s i) * (L * z i θ))) := by
  cases n with
  | zero => simp
  | succ n =>
    let score (S : Finset (Fin (n+1))) (s : Fin (n+1) → Bool) :=
      maxScore (fun θ => ∑ i, rademacherSign (s i) * (if i ∈ S then φ (z i θ) else L * z i θ))
    let Q := Law.pi (fun _ : Fin (n+1) => fairBit)
    have hstep (S : Finset (Fin (n+1))) (i : Fin (n+1)) (hi : i ∉ S) : Q.expect (score (insert i S)) ≤ Q.expect (score S) := by
      unfold Q
      rw [Law.expect_iid_insert _ i, Law.expect_iid_insert _ i]
      apply Law.expect_mono
      intro s
      let A (θ : Θ) : ℝ := ∑ j : Fin n, rademacherSign (s j) *
        (if i.succAbove j ∈ S then φ (z (i.succAbove j) θ) else L * z (i.succAbove j) θ)
      have hOff (j : Fin n) : i.succAbove j ∈ insert i S ↔ i.succAbove j ∈ S := by
        simp only [Finset.mem_insert, Fin.succAbove_ne, false_or]
      have hNew (b : Bool) : score (insert i S) (i.insertNth b s) =
          maxScore (fun θ => A θ + rademacherSign b * φ (z i θ)) := by
        apply congrArg maxScore
        funext θ
        rw [Fin.sum_univ_succAbove _ i]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Finset.mem_insert_self, if_true, hOff, A, add_comm]
      have hOld (b : Bool) : score S (i.insertNth b s) = maxScore (fun θ => A θ + rademacherSign b * (L * z i θ)) := by
        apply congrArg maxScore
        funext θ
        rw [Fin.sum_univ_succAbove _ i]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, if_neg hi, A, add_comm]
      rw [fairBit_expect, fairBit_expect, hNew, hNew, hOld, hOld]
      simp only [rademacherSign, Bool.false_eq_true, if_false, if_true, neg_one_mul, one_mul, ← sub_eq_add_neg]
      exact div_le_div_of_nonneg_right (maxScore_rademacher_step A (z i) φ L hlip) (by norm_num)
    have hClear (S : Finset (Fin (n+1))) : Q.expect (score S) ≤ Q.expect (score ∅) := by
      induction S using Finset.induction_on with
      | empty => exact le_rfl
      | insert i S hi ih => exact (hstep S i hi).trans ih
    simpa [score, Q] using hClear (Finset.univ : Finset (Fin (n+1)))

private def signedPartial (b : Option Bool) : ℝ := b.elim 0 rademacherSign

private theorem partialPointError_signed {X : Type*} (f : X → Option Bool) (g : X → Bool) (x : X) :
    partialPointError f g x = (|signedPartial (f x)| - signedPartial (f x) * rademacherSign (g x)) / 2 := by
  cases hf : f x with
  | none => simp [partialPointError, signedPartial, hf]
  | some b => cases b <;> cases hg : g x <;> norm_num [hf, hg, partialPointError, signedPartial, rademacherSign, error]

private theorem partialLoss_signedMax_le {X : Type*} [Fintype X] {n : ℕ}
    (p : Law X) (f : Θ → X → Option Bool) (g : Fin n → X → Bool) (s : Fin n → Bool) :
    maxScore (fun θ => ∑ i, rademacherSign (s i) * partialPopulationLoss p (f θ) (g i)) ≤
      (|∑ i, rademacherSign (s i)| + p.expect (fun x => |∑ i, rademacherSign (s i) * rademacherSign (g i x)|)) / 2 := by
  let S := ∑ i, rademacherSign (s i)
  let T (x : X) := ∑ i, rademacherSign (s i) * rademacherSign (g i x)
  apply maxScore_le
  intro θ
  unfold partialPopulationLoss
  simp_rw [← Law.expect_mul_left, ← Law.expect_sum]
  have hpt (x : X) : (∑ i, rademacherSign (s i) * partialPointError (f θ) (g i) x) ≤ (|S| + |T x|) / 2 := by
    have he : (∑ i, rademacherSign (s i) * partialPointError (f θ) (g i) x) =
        (|signedPartial (f θ x)| * S - signedPartial (f θ x) * T x) / 2 := by
      let a := signedPartial (f θ x)
      calc
        _ = ∑ i, (rademacherSign (s i) * |a| - a * (rademacherSign (s i) * rademacherSign (g i x))) / 2 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [partialPointError_signed]
          change rademacherSign (s i) * ((|a| - a * rademacherSign (g i x)) / 2) = _
          ring
        _ = _ := by
          simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, S, T, a]
          ring
    rw [he]
    cases hx : f θ x with
    | none => simp [signedPartial]; positivity
    | some b =>
      cases b <;> simp [signedPartial, rademacherSign] <;> linarith [le_abs_self S, le_abs_self (T x), neg_le_abs (T x)]
  refine (p.expect_mono hpt).trans_eq ?_
  simp only [div_eq_inv_mul, Law.expect_mul_left, Law.expect_add, Law.expect_const, S, T]

/-- The (unnormalized) complexity of partial-label losses under fair signs is at most
`√n`, regardless of the domain size, even for an arbitrary finite subclass. -/
theorem partialLoss_rademacher_le {X : Type*} [Fintype X] {n : ℕ}
    (p : Law X) (f : Θ → X → Option Bool) (g : Fin n → X → Bool) :
    (Law.pi (fun _ : Fin n => fairBit)).expect (fun s =>
      maxScore (fun θ => ∑ i, rademacherSign (s i) * partialPopulationLoss p (f θ) (g i))) ≤ Real.sqrt n := by
  let Q := Law.pi (fun _ : Fin n => fairBit)
  have he := Q.expect_mono (partialLoss_signedMax_le p f g)
  apply he.trans
  simp only [div_eq_inv_mul, Law.expect_mul_left, Law.expect_add]
  rw [Law.expect_comm Q p]
  have hS : Q.expect (fun s => |∑ i, rademacherSign (s i)|) ≤ Real.sqrt n := by
    simpa only [mul_one] using iid_sign_sum_abs_le n (fun _ => 1) (fun _ => by norm_num)
  have hT (x : X) : Q.expect (fun s => |∑ i, rademacherSign (s i) * rademacherSign (g i x)|) ≤ Real.sqrt n :=
    iid_sign_sum_abs_le n (fun i => rademacherSign (g i x)) (fun _ => by rw [abs_rademacherSign])
  have hT' := p.expect_mono hT
  rw [Law.expect_const] at hT'
  linarith

private theorem fairBit_map_not : fairBit.map Bool.not = fairBit := by
  ext b
  cases b <;> norm_num [Law.map, fairBit, Fintype.sum_bool]

private theorem rademacherSign_not (b : Bool) : rademacherSign (!b) = -rademacherSign b := by cases b <;> norm_num [rademacherSign]

private theorem Law.prod_map_swap {A : Type*} [Fintype A] (p : Law A) :
    (p.prod p).map Prod.swap = p.prod p := by
  ext z
  obtain ⟨a,b⟩ := z
  change (∑ x : A×A, @ite ℝ (x.swap = (a,b)) (Classical.propDecidable _)
    (p.mass x.1 * p.mass x.2) 0) = p.mass a * p.mass b
  rw [Finset.sum_eq_single (b,a)]
  · simpa only [Prod.swap_prod_mk, if_pos rfl] using mul_comm (p.mass b) (p.mass a)
  · intro x _ hx
    apply if_neg
    intro h
    exact hx (by simpa using congrArg Prod.swap h)
  · simp

private theorem Law.expect_pi_pairs {A : Type*} [Fintype A] (p : Law A) (n : ℕ) (F : (Fin n → A×A) → ℝ) :
    (Law.pi (fun _ : Fin n => p.prod p)).expect F =
      (Law.pi (fun _ : Fin n => p)).expect (fun s => (Law.pi (fun _ : Fin n => p)).expect (fun t => F (fun i => (s i,t i)))) := by
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => A) (fun _ => A)
  unfold Law.expect
  calc
    _ = ∑ z : (Fin n → A)×(Fin n → A), ((∏ i, p.mass (z.1 i)) * ∏ i, p.mass (z.2 i)) * F (e.symm z) := by
      apply Fintype.sum_equiv e
      intro s
      rw [e.symm_apply_apply]
      change (∏ i, p.mass (s i).1 * p.mass (s i).2) * F s =
        ((∏ i, p.mass (s i).1) * ∏ i, p.mass (s i).2) * F s
      rw [Finset.prod_mul_distrib]
    _ = _ := by rw [Fintype.sum_prod_type]; simp only [Law.pi, mul_assoc, Finset.mul_sum]; rfl

set_option maxHeartbeats 1000000 in
/-- The expected maximum missed mass is at most twice an upper bound on the signed sums. -/
theorem finite_rademacher_symmetrization {A : Type*} [Fintype A] {n : ℕ} (p : Law A) (z : Θ → A → ℝ)
    (B : ℝ) (hrad : ∀ a : Fin (n+1) → A,
      (Law.pi (fun _ : Fin (n+1) => fairBit)).expect (fun s =>
        maxScore (fun θ => ∑ i, rademacherSign (s i) * z θ (a i))) ≤ B) :
    (Law.pi (fun _ : Fin (n+1) => p)).expect (fun s => maxScore
      (fun θ => ((n : ℝ)+1) * p.expect (z θ) - ∑ i, z θ (s i))) ≤ 2 * B := by
  let Q := Law.pi (fun _ : Fin (n+1) => p)
  let P := Law.pi (fun _ : Fin (n+1) => p.prod p)
  let R := Law.pi (fun _ : Fin (n+1) => fairBit)
  let D (a : Fin (n+1) → A × A) := maxScore (fun θ => ∑ i, (z θ (a i).2 - z θ (a i).1))
  let E (s : Fin (n+1) → Bool) (a : Fin (n+1) → A × A) :=
    maxScore (fun θ => ∑ i, rademacherSign (s i) * (z θ (a i).2 - z θ (a i).1))
  have hs (s : Fin (n+1) → A) : maxScore (fun θ => ((n : ℝ)+1) * p.expect (z θ) - ∑ i, z θ (s i)) ≤
      Q.expect (fun t => D (fun i => (s i,t i))) := by
    apply maxScore_le
    intro θ
    have he := Q.expect_mono (fun t => le_maxScore (fun θ => ∑ i, (z θ (t i) - z θ (s i))) θ)
    rw [Law.expect_sum] at he
    have hr (i : Fin (n+1)) : Q.expect (fun t => z θ (t i) - z θ (s i)) = p.expect (z θ) - z θ (s i) := by
      rw [Law.expect_sub, Law.expect_const]
      rw [show Q.expect (fun t => z θ (t i)) = p.expect (z θ) from Law.expect_iid_coord p i (z θ)]
    simp only [hr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one] at he
    simpa only [D, Finset.sum_sub_distrib] using he
  refine (Q.expect_mono hs).trans ?_
  rw [← Law.expect_pi_pairs p (n+1) D]
  have hswap (s : Fin (n+1) → Bool) : P.expect D = P.expect (E s) := by
    let tag (i : Fin (n+1)) (a : A×A) := if s i then a else a.swap
    have he (i : Fin (n+1)) : (p.prod p).map (tag i) = p.prod p := by
      cases hi : s i with
      | false => simpa only [tag, hi, Bool.false_eq_true, if_false] using Law.prod_map_swap p
      | true =>
        unfold tag
        ext a
        simp [hi, Law.map]
    have hm : P.map (fun x i => tag i (x i)) = P := by
      unfold P
      rw [Law.map_pi]
      simp only [he]
    calc
      _ = (P.map (fun x i => tag i (x i))).expect D := by rw [hm]
      _ = _ := by
        rw [Law.expect_map]
        apply congrArg P.expect
        funext a
        apply congrArg maxScore
        funext θ
        apply Finset.sum_congr rfl
        intro i _
        cases h : s i <;> simp [tag, h, rademacherSign]
  have hmean : P.expect D = P.expect (fun a => R.expect (fun s => E s a)) := by
    rw [← Law.expect_comm R P]
    simp only [← hswap, Law.expect_const]
  rw [hmean]
  have hpoint (a : Fin (n+1) → A×A) : R.expect (fun s => E s a) ≤ 2*B := by
    let F (s : Fin (n+1) → Bool) := maxScore (fun θ => ∑ i, rademacherSign (s i) * z θ (a i).2)
    let G (s : Fin (n+1) → Bool) := maxScore (fun θ => ∑ i, rademacherSign (s i) * z θ (a i).1)
    have hab (s : Fin (n+1) → Bool) : E s a ≤ F s + G (fun i => !(s i)) := by
      unfold E F G
      simp only [mul_sub, Finset.sum_sub_distrib]
      simp only [rademacherSign_not, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
      exact maxScore_add_le _ _
    have hsign : R.map (fun s i => !(s i)) = R := by unfold R; rw [Law.map_pi]; simp only [fairBit_map_not]
    have hG : R.expect (fun s => G (fun i => !(s i))) = R.expect G := by
      calc
        _ = (R.map (fun s i => !(s i))).expect G := (Law.expect_map _ _ _).symm
        _ = _ := by rw [hsign]
    have h := R.expect_mono hab
    rw [Law.expect_add, hG] at h
    linarith [hrad (fun i => (a i).2), hrad (fun i => (a i).1)]
  simpa only [Law.expect_const] using P.expect_mono hpoint

end Maximum

private def marginRamp (α η x : ℝ) : ℝ := min 1 (max 0 ((α + η - x) / η))

private theorem marginRamp_lip (α : ℝ) {η : ℝ} (hη : 0 < η) (a b : ℝ) :
    |marginRamp α η a - marginRamp α η b| ≤ η⁻¹ * |a-b| := by
  let u := (α+η-a)/η
  let v := (α+η-b)/η
  have h1 := abs_min_sub_min_le_max (1 : ℝ) (max 0 u) 1 (max 0 v)
  simp only [sub_self, abs_zero, max_eq_right (abs_nonneg (max 0 u - max 0 v))] at h1
  have h2 := abs_max_sub_max_le_max (0 : ℝ) u 0 v
  simp only [sub_self, abs_zero, max_eq_right (abs_nonneg (u-v))] at h2
  have hu : |u-v| = η⁻¹ * |a-b| := by
    have h : u-v = -((a-b)/η) := by unfold u v; ring
    rw [h, abs_neg, abs_div, abs_of_pos hη, div_eq_inv_mul]
  exact h1.trans (h2.trans_eq hu)

private theorem marginRamp_nonneg (α η x : ℝ) : 0 ≤ marginRamp α η x := le_min zero_le_one (le_max_left _ _)

private theorem marginRamp_eq_one (α : ℝ) {η : ℝ} (hη : 0 < η) {x : ℝ} (hx : x ≤ α) : marginRamp α η x = 1 := by
  have h : 1 ≤ (α+η-x)/η := (le_div_iff₀ hη).mpr (by linarith)
  exact min_eq_left (h.trans (le_max_right _ _))

private theorem marginRamp_eq_zero (α : ℝ) {η : ℝ} (hη : 0 < η) {x : ℝ} (hx : α+η ≤ x) : marginRamp α η x = 0 := by
  unfold marginRamp
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hη.le), min_eq_right zero_le_one]

set_option maxHeartbeats 1500000 in
/-- A fractional cover can be rounded at a positive margin with a domain-independent
sample budget. A quadratic budget in the inverse margin and reciprocal cover mass
preserves the logarithmic order required for the partial-disambiguation bound. -/
theorem finite_cover_of_margin_fractional {X : Type*} [Fintype X] {F : Set (X → Option Bool)}
    (hF : F.Nonempty) (p : Law X) (μ : Law (X → Bool)) (α : ℝ) {η δ : ℝ}
    (hη : 0 < η) (hμ : ∀ f ∈ F, δ ≤ μ.eventMass (fun g => partialPopulationLoss p f g ≤ α))
    (n : ℕ) (hsize : 2 * (η⁻¹ * Real.sqrt ((n : ℝ)+1)) < ((n : ℝ)+1)*δ) :
    ∃ C : Finset (X → Bool), C.card ≤ n+1 ∧ ∀ f ∈ F, ∃ g ∈ C, partialPopulationLoss p f g ≤ α+η := by
  let Θ := {f : X → Option Bool // f ∈ F}
  letI : Nonempty Θ := ⟨⟨hF.some,hF.some_mem⟩⟩
  let Q := Law.pi (fun _ : Fin (n+1) => μ)
  let R := Law.pi (fun _ : Fin (n+1) => fairBit)
  let N := (n:ℝ)+1
  let z (f : Θ) (g : X → Bool) := marginRamp α η (partialPopulationLoss p f.val g)
  have hZ (f : Θ) : δ ≤ μ.expect (z f) := by
    apply (hμ f.val f.property).trans
    unfold Law.eventMass
    apply μ.expect_mono
    intro g
    by_cases hg : partialPopulationLoss p f.val g ≤ α
    · rw [if_pos hg]
      exact (marginRamp_eq_one α hη hg).ge
    · rw [if_neg hg]
      exact marginRamp_nonneg _ _ _
  have hrad (g : Fin (n+1) → X → Bool) : R.expect (fun s =>
      maxScore (fun f => ∑ i, rademacherSign (s i)*z f (g i))) ≤ η⁻¹ * Real.sqrt N := by
    let a (i : Fin (n+1)) (f : Θ) := partialPopulationLoss p f.val (g i)
    have hb := finite_rademacher_contraction a (marginRamp α η) η⁻¹ (marginRamp_lip α hη)
    apply hb.trans
    have he (s : Fin (n+1) → Bool) :
        maxScore (fun f => ∑ i, rademacherSign (s i) * (η⁻¹ * a i f)) =
          η⁻¹ * maxScore (fun f => ∑ i, rademacherSign (s i) * a i f) := by
      rw [← maxScore_mul_of_nonneg _ (inv_nonneg.mpr hη.le)]
      apply congrArg maxScore
      funext f
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    simp_rw [he]
    rw [Law.expect_mul_left]
    have h := partialLoss_rademacher_le p (fun f : Θ => f.val) g
    have h' : R.expect (fun s => maxScore (fun f => ∑ i, rademacherSign (s i)*a i f)) ≤ Real.sqrt N := by
      simpa only [Nat.cast_add, Nat.cast_one, N, a] using h
    exact mul_le_mul_of_nonneg_left h' (inv_nonneg.mpr hη.le)
  have hsym := finite_rademacher_symmetrization μ z (η⁻¹ * Real.sqrt N) hrad
  by_contra hfail
  have hbad (s : Fin (n+1) → X → Bool) : ∃ f : Θ, ∀ i, α+η < partialPopulationLoss p f.val (s i) := by
    by_contra! h
    apply hfail
    refine ⟨Finset.univ.image s, Finset.card_image_le.trans (by simp), fun f hf => ?_⟩
    obtain ⟨i,hi⟩ := h ⟨f,hf⟩
    exact ⟨s i, Finset.mem_image_of_mem s (Finset.mem_univ _), hi⟩
  have hpoint (s : Fin (n+1) → X → Bool) : N*δ ≤
      maxScore (fun f => N * μ.expect (z f) - ∑ i, z f (s i)) := by
    obtain ⟨f,h⟩ := hbad s
    have hf (i : Fin (n+1)) : z f (s i) = 0 := marginRamp_eq_zero α hη (h i).le
    have he := le_maxScore (fun i => N * μ.expect (z i) - ∑ j, z i (s j)) f
    simp only [hf, Finset.sum_const_zero, sub_zero] at he
    exact (mul_le_mul_of_nonneg_left (hZ f) (by positivity)).trans he
  have hw := Q.expect_mono hpoint
  rw [Law.expect_const] at hw
  exact (not_le_of_gt hsize) (hw.trans hsym)

set_option maxHeartbeats 1000000 in
/-- The finite binary partial disambiguation bound at dyadic resolution. The logarithm
of the number of total predictions is `O(d (j+2)²)`, independent of the domain. -/
theorem exists_partialVC_dyadic_disambiguation {X : Type*} [Fintype X] {F : Set (X → Option Bool)}
    {d : ℕ} (hd : 0 < d) (hF : partialVCAtMost F d) (p : Law X) (j : ℕ) :
    ∃ C : Finset (X → Bool), (C.card : ℝ) ≤ Real.exp (8192*(d : ℝ)*((j : ℝ)+2)^2) ∧
      ∀ f ∈ F, ∃ g ∈ C, partialPopulationLoss p f g ≤ (1/2 : ℝ)^j := by
  by_cases hne : F.Nonempty
  · let D := (d : ℝ)*((j : ℝ)+2)^2
    let η := (1/2 : ℝ)^(j+1)
    let δ := Real.exp (-2048*D)
    let r := η*δ
    let N := ⌈16/r^2⌉₊
    let n := N-1
    have hD : 1 ≤ D := by
      have hD' : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hq : (2 : ℝ) ≤ (j : ℝ)+2 := by linarith [show 0 ≤ (j : ℝ) by positivity]
      unfold D
      nlinarith [mul_nonneg (sub_nonneg.mpr hD') (sq_nonneg ((j : ℝ)+2))]
    have hη : 0 < η := by unfold η; positivity
    have hη1 : η ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hδ : 0 < δ := Real.exp_pos _
    have hδ1 : δ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hr : 0 < r := mul_pos hη hδ
    have hr1 : r ≤ 1 := (mul_le_mul hη1 hδ1 hδ.le zero_le_one).trans_eq (one_mul 1)
    have hN : 0 < N := Nat.ceil_pos.mpr (by positivity)
    have hn : n+1 = N := Nat.sub_add_cancel (by omega)
    have hnr : (n : ℝ)+1 = (N : ℝ) := by exact_mod_cast hn
    have hNr : 16 ≤ (N : ℝ)*r^2 := (div_le_iff₀ (pow_pos hr _)).mp (Nat.le_ceil _)
    have hNr' : 0 < (N : ℝ) := by exact_mod_cast hN
    have hroot : 4 ≤ Real.sqrt (N : ℝ)*r := by
      apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
      rw [mul_pow, Real.sq_sqrt hNr'.le]
      norm_num
      exact hNr
    have hsize : 2*(η⁻¹*Real.sqrt ((n : ℝ)+1)) < ((n : ℝ)+1)*δ := by
      rw [hnr]
      have hlt := mul_lt_mul_of_pos_left ((by norm_num : (2 : ℝ) < 4).trans_le hroot) (Real.sqrt_pos.mpr hNr')
      rw [← mul_assoc, Real.mul_self_sqrt hNr'.le] at hlt
      have hh : (2 * (η⁻¹ * Real.sqrt (N : ℝ))) * η = Real.sqrt (N : ℝ)*2 := by field_simp
      have hh' : ((N : ℝ)*δ)*η = (N : ℝ)*r := by unfold r; ring
      exact (mul_lt_mul_iff_of_pos_right hη).mp (by rw [hh, hh']; exact hlt)
    obtain ⟨μ,hμ⟩ := exists_partialVC_dyadic_fractionalCover hd hF p j
    have hμ' (f : X → Option Bool) (hf : f ∈ F) : δ ≤ μ.eventMass (fun g => partialPopulationLoss p f g ≤ η) := by
      have he : δ = Real.exp (-2048*(d : ℝ)*((j : ℝ)+2)^2) := by
        unfold δ D
        congr 1
        ring
      exact he.trans_le (hμ f hf)
    obtain ⟨C,hC,hfit⟩ := finite_cover_of_margin_fractional hne p μ η hη hμ' n hsize
    refine ⟨C, ?_, fun f hf => ?_⟩
    · have h1 : (N : ℝ) ≤ 17/r^2 := by
        have hk := Nat.ceil_lt_add_one (show 0 ≤ 16/r^2 by positivity)
        have hR : 1 ≤ 1/r^2 := (one_le_div₀ (by positivity)).mpr (by nlinarith)
        change (N : ℝ) < 16/r^2 + 1 at hk
        linarith only [hk, hR, show (17 : ℝ)/r^2 = 16/r^2 + 1/r^2 by ring]
      have hlog : Real.log ((17 : ℝ)/r^2) ≤ 8192*D := by
        have hlogs : Real.log η = -((j : ℝ)+1)*Real.log 2 := by
          unfold η
          rw [Real.log_pow, Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0), Real.log_one]
          push_cast
          ring
        rw [Real.log_div (by norm_num) (pow_pos hr 2).ne', Real.log_pow]
        unfold r δ
        rw [Real.log_mul hη.ne' (Real.exp_pos _).ne', Real.log_exp, hlogs]
        have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        have hl17 : Real.log 17 ≤ 16 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<17)]
        have hj : (j : ℝ)+1 ≤ D := by
          have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
          unfold D
          nlinarith [mul_nonneg (sub_nonneg.mpr hd') (sq_nonneg ((j : ℝ)+2)), show 0 ≤ (j : ℝ) by positivity]
        have he := mul_le_mul_of_nonneg_left hl2 (show 0 ≤ (j : ℝ)+1 by positivity)
        change Real.log 17 - 2 * (-((j : ℝ)+1) * Real.log 2 + -2048*D) ≤ 8192*D
        nlinarith only [hD, hj, he, hl17]
      have hE := Real.exp_le_exp.mpr hlog
      rw [Real.exp_log (by positivity)] at hE
      have hc : (C.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hC.trans_eq hn
      apply hc.trans (h1.trans _)
      exact hE.trans_eq (by unfold D; congr 1; ring)
    · obtain ⟨g,hg,hh⟩ := hfit f hf
      refine ⟨g,hg,hh.trans_eq ?_⟩
      unfold η
      rw [pow_succ]
      ring
  · refine ⟨∅, by simpa only [Finset.card_empty, Nat.cast_zero] using (Real.exp_pos _).le, ?_⟩
    intro f hf
    exact (hne ⟨f,hf⟩).elim

end LeanPapers.DirectSums.Risk
