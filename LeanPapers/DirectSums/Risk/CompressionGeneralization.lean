import LeanPapers.DirectSums.Risk.PartialFractionalCover

/-! Population generalization of the reconstructed partial-class hypotheses. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

namespace Law

/-- A prescribed subset and its complement of an iid sample are independent blocks. -/
theorem expect_pi_support {A J : Type*} [Fintype A] [Fintype J] [DecidableEq J] (p : Law A) (S : Finset J)
    (g : (↥S → A) → ({j : J // j ∉ S} → A) → ℝ) :
    (Law.pi (fun _ : J => p)).expect (fun s => g (s ∘ Subtype.val) (s ∘ Subtype.val)) =
      (Law.pi (fun _ : ↥S => p)).expect (fun a => (Law.pi (fun _ : {j : J // j ∉ S} => p)).expect (g a)) := by
  let U := {j : J // j ∉ S}
  let e : ↥S ⊕ U ≃ J := Equiv.Set.sumCompl (S : Set J)
  let T : (J → A) ≃ (↥S → A) × (U → A) :=
    (Equiv.arrowCongr e.symm (Equiv.refl A)).trans (Equiv.sumArrowEquivProdArrow ↥S U A)
  have hl (i : ↥S) : e (.inl i) = i.val := rfl
  have hr (i : U) : e (.inr i) = i.val := rfl
  unfold Law.expect
  calc
    _ = ∑ v : (↥S → A) × (U → A), ((∏ i, p.mass (v.1 i)) * ∏ j, p.mass (v.2 j)) * g v.1 v.2 := by
      apply Fintype.sum_equiv T
      intro s
      change (∏ j, p.mass (s j)) * g (s ∘ Subtype.val) (s ∘ Subtype.val) =
        ((∏ i : ↥S, p.mass (s i.val)) * ∏ j : U, p.mass (s j.val)) * g (s ∘ Subtype.val) (s ∘ Subtype.val)
      have h := Equiv.prod_comp e (fun j => p.mass (s j))
      rw [Fintype.prod_sum_type] at h
      simp only [hl, hr] at h
      rw [h]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Law.pi, mul_assoc, Finset.mul_sum]
      rfl

/-- The union bound for a finite family of events. -/
theorem eventMass_exists_le {Ω I : Type*} [Fintype Ω] [Fintype I] (p : Law Ω) (E : I → Ω → Prop) :
    p.eventMass (fun x => ∃ i, E i x) ≤ ∑ i, p.eventMass (E i) := by
  unfold eventMass
  rw [← expect_sum]
  apply expect_mono
  intro x
  by_cases h : ∃ i, E i x
  · obtain ⟨i, hi⟩ := h
    have h' : ∃ i, E i x := ⟨i,hi⟩
    rw [if_pos h']
    have h := Finset.single_le_sum (f := fun j => @ite ℝ (E j x) (Classical.propDecidable _) 1 0)
      (fun j _ => by change 0 ≤ @ite ℝ (E j x) (Classical.propDecidable _) 1 0; split <;> norm_num) (Finset.mem_univ i)
    simpa only [if_pos hi] using h
  · rw [if_neg h]
    exact Finset.sum_nonneg (fun i _ => by split <;> norm_num)

theorem eventMass_not {Ω : Type*} [Fintype Ω] (p : Law Ω) (E : Ω → Prop) :
    p.eventMass (fun x => ¬ E x) = 1 - p.eventMass E := by
  unfold eventMass
  rw [← expect_const p 1, ← expect_sub]
  apply congrArg p.expect
  funext x
  by_cases h : E x <;> simp [h]

theorem eventMass_mono {Ω : Type*} [Fintype Ω] (p : Law Ω) {E F : Ω → Prop}
    (h : ∀ x, E x → F x) : p.eventMass E ≤ p.eventMass F := by
  unfold eventMass
  apply expect_mono
  intro x
  by_cases hx : E x
  · rw [if_pos hx, if_pos (h x hx)]
  · rw [if_neg hx]
    split <;> norm_num

end Law

variable {X : Type*} [Fintype X]

def partialPopulationLoss (p : Law X) (f : X → Option Bool) (g : X → Bool) : ℝ :=
  p.expect (partialPointError f g)

omit [Fintype X] in
private theorem partialPointError_zero_one (f : X → Option Bool) (g : X → Bool) (x : X) :
    partialPointError f g x = 0 ∨ partialPointError f g x = 1 := by
  unfold partialPointError
  cases h : f x with
  | none => exact Or.inl rfl
  | some b => change error (g x) b = 0 ∨ error (g x) b = 1; by_cases hb : g x = b <;> simp [error, hb]

omit [Fintype X] in
theorem partialPointError_nonneg (f : X → Option Bool) (g : X → Bool) (x : X) : 0 ≤ partialPointError f g x := by
  rcases partialPointError_zero_one f g x with h | h <;> simp [h]

private theorem exp_neg_partialPointError_le (p : Law X) (f : X → Option Bool) (g : X → Bool) :
    p.expect (fun x => Real.exp (-(partialPointError f g x))) ≤ Real.exp (-(partialPopulationLoss p f g) / 2) := by
  have he (x : X) : Real.exp (-(partialPointError f g x)) =
      1 - (1 - Real.exp (-1)) * partialPointError f g x := by
    rcases partialPointError_zero_one f g x with h | h <;> simp [h]
  simp_rw [he]
  rw [Law.expect_sub, Law.expect_const, Law.expect_mul_left]
  change 1 - (1 - Real.exp (-1)) * partialPopulationLoss p f g ≤ _
  have hz : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by linarith [Real.add_one_le_exp 1])
  have hp : 0 ≤ partialPopulationLoss p f g := p.expect_nonneg _ (partialPointError_nonneg f g)
  have h := mul_le_mul_of_nonneg_right hz hp
  linarith [Real.add_one_le_exp (-(partialPopulationLoss p f g) / 2)]

/-- Bernoulli lower-tail estimate used on the held-out positions. -/
theorem iid_partial_error_lower_tail {I : Type*} [Fintype I] [DecidableEq I] (p : Law X) (f : X → Option Bool)
    (g : X → Bool) {ε : ℝ} (hε : ε ≤ partialPopulationLoss p f g) :
    (Law.pi (fun _ : I => p)).eventMass
      (fun s => (∑ i, partialPointError f g (s i)) ≤ (Fintype.card I : ℝ) * ε / 4) ≤
      Real.exp (-(Fintype.card I : ℝ) * ε / 4) := by
  let n := (Fintype.card I : ℝ)
  let Q := Law.pi (fun _ : I => p)
  let F (s : I → X) := ∑ i, partialPointError f g (s i)
  have hmgf : Q.expect (fun s => Real.exp (-F s)) ≤ Real.exp (-n * partialPopulationLoss p f g / 2) := by
    have he (s : I → X) : Real.exp (-F s) = ∏ i, Real.exp (-(partialPointError f g (s i))) := by
      rw [← Real.exp_sum, Finset.sum_neg_distrib]
    simp_rw [he]
    change (Law.pi (fun _ : I => p)).expect (fun s => ∏ i, Real.exp (-(partialPointError f g (s i)))) ≤ _
    rw [Law.expect_pi (fun _ : I => p) (fun _ x => Real.exp (-(partialPointError f g x)))]
    calc
      _ ≤ ∏ _ : I, Real.exp (-(partialPopulationLoss p f g) / 2) :=
        Finset.prod_le_prod (fun _ _ => p.expect_nonneg _ (fun _ => (Real.exp_pos _).le))
          (fun _ _ => exp_neg_partialPointError_le p f g)
      _ = _ := by
        rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
        unfold n
        congr 1
        ring
  have hp (s : I → X) : (if F s ≤ n * ε / 4 then (1 : ℝ) else 0) ≤ Real.exp (n * ε / 4) * Real.exp (-F s) := by
    by_cases h : F s ≤ n * ε / 4
    · rw [if_pos h, ← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    · rw [if_neg h]
      positivity
  have he := Q.expect_mono hp
  rw [Law.expect_mul_left] at he
  apply he.trans ((mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left hε (show 0 ≤ n by dsimp [n]; positivity)
  linarith

set_option maxHeartbeats 800000 in
/-- A decoder using a prescribed portion of the sample cannot simultaneously have
large population error and very small full-pool error except with exponentially small mass. -/
theorem bad_reconstruction_mass_le {m : ℕ} (p : Law X) (f : X → Option Bool) (S : Finset (Fin m))
    (reconstruct : (↥S → X) → X → Bool) (hS : 2 * S.card ≤ m) {ε : ℝ} (hε : 0 ≤ ε) :
    (Law.pi (fun _ : Fin m => p)).eventMass (fun x =>
      ε < partialPopulationLoss p f (reconstruct (x ∘ Subtype.val)) ∧
      partialPoolError x f (reconstruct (x ∘ Subtype.val)) ≤ (m : ℝ) * ε / 8) ≤
      Real.exp (-(m : ℝ) * ε / 8) := by
  let J := {i : Fin m // i ∉ S}
  let a := (Fintype.card J : ℝ)
  have hcard : (m : ℝ) ≤ 2 * a := by
    have h := Fintype.card_congr (Equiv.Set.sumCompl (S : Set (Fin m)))
    change Fintype.card (↥S ⊕ J) = Fintype.card (Fin m) at h
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] at h
    change (m : ℝ) ≤ 2 * (Fintype.card J : ℝ)
    exact_mod_cast (show m ≤ 2 * Fintype.card J by omega)
  have hsubset (x : Fin m → X) (g : X → Bool) :
      (∑ i : J, partialPointError f g (x i)) ≤ partialPoolError x f g := by
    rw [← Finset.sum_subtype ((Finset.univ : Finset (Fin m)).filter (fun i => i ∉ S)) (fun _ => by simp)
       (fun i => partialPointError f g (x i))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => partialPointError_nonneg f g _)
  let E (xs : ↥S → X) (ys : J → X) : Prop := ε < partialPopulationLoss p f (reconstruct xs) ∧
    (∑ i, partialPointError f (reconstruct xs) (ys i)) ≤ a * ε / 4
  have hp := (Law.pi (fun _ : Fin m => p)).expect_mono (fun x =>
    show (if ε < partialPopulationLoss p f (reconstruct (x ∘ Subtype.val)) ∧
        partialPoolError x f (reconstruct (x ∘ Subtype.val)) ≤ (m : ℝ) * ε / 8 then (1 : ℝ) else 0) ≤
      (if E (x ∘ Subtype.val) (x ∘ Subtype.val) then 1 else 0) from by
    split
    · rename_i ht
      have hlast := (hsubset x _).trans ht.2
      change (∑ i : J, partialPointError f (reconstruct (x ∘ Subtype.val)) ((x ∘ Subtype.val) i)) ≤ _ at hlast
      have hmul := mul_le_mul_of_nonneg_right hcard hε
      rw [if_pos (show E _ _ from ⟨ht.1, by linarith⟩)]
    · split <;> norm_num)
  have hsplit := Law.expect_pi_support p S (fun xs ys => if E xs ys then (1 : ℝ) else 0)
  have htail (xs : ↥S → X) : (Law.pi (fun _ : J => p)).expect (fun ys => if E xs ys then (1 : ℝ) else 0) ≤
      Real.exp (-(m : ℝ) * ε / 8) := by
    by_cases hgood : ε < partialPopulationLoss p f (reconstruct xs)
    · simp only [E, hgood, true_and]
      have htail := iid_partial_error_lower_tail (I := J) p f (reconstruct xs) hgood.le
      unfold Law.eventMass at htail
      apply htail.trans
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_right hcard hε
      linarith
    · simp [E, hgood, (Real.exp_pos _).le]
  have hlast := (Law.pi (fun _ : ↥S => p)).expect_mono htail
  rw [Law.expect_const] at hlast
  refine le_trans ?_ (hp.trans (hsplit.le.trans hlast))
  unfold Law.eventMass
  apply Law.expect_mono
  intro x
  by_cases h : ε < partialPopulationLoss p f (reconstruct (x ∘ Subtype.val)) ∧
      partialPoolError x f (reconstruct (x ∘ Subtype.val)) ≤ (m : ℝ) * ε / 8
  · simp only [if_pos h, le_rfl]
  · simp only [if_neg h, le_rfl]

private def compressionReadSet {m k t : ℕ} (c : CompressionIndexCode m k t) : Finset (Fin m) :=
  Finset.univ.biUnion (fun j => (c j).val)

private theorem compressionReadSet_card_le {m k t : ℕ} (c : CompressionIndexCode m k t) :
    (compressionReadSet c).card ≤ 2 * t * k := by
  unfold compressionReadSet
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ : Fin (2*t), k := Finset.sum_le_sum (fun j _ => by
      rw [← compressionBlockRepresentative_support (c j)]
      exact Finset.card_image_le.trans (by simp))
    _ = _ := by simp

private def readIndex {m k t : ℕ} (c : CompressionIndexCode m k t) (j : Fin (2*t)) (i : Fin k) :
    ↥(compressionReadSet c) := ⟨compressionBlockRepresentative (c j) i,
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by
        rw [← compressionBlockRepresentative_support]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩

private def compressionFromReadSet {m k t : ℕ} (A : Learner X Bool k) (target : X → Option Bool)
    (c : CompressionIndexCode m k t) (x : ↥(compressionReadSet c) → X) : X → Bool :=
  majorityPrediction (fun (j : Fin (2*t)) (z : X) =>
    A (fun i => (x (readIndex c j i), (target (x (readIndex c j i))).getD false)) z) (fun j => j)

theorem bad_compression_mass_le {m k t : ℕ} (p : Law X) (f : X → Option Bool) (A : Learner X Bool k)
    (c : CompressionIndexCode m k t) (hm : 4 * t * k ≤ m) {ε : ℝ} (hε : 0 ≤ ε) :
    (Law.pi (fun _ : Fin m => p)).eventMass (fun xs =>
      let g := decodeCompression A xs c (trueCompressionLabels xs f c)
      ε < partialPopulationLoss p f g ∧ partialPoolError xs f g ≤ (m : ℝ) * ε / 8) ≤
      Real.exp (-(m : ℝ) * ε / 8) := by
  have hS := compressionReadSet_card_le c
  have h : 2 * (compressionReadSet c).card ≤ m := by
    calc
      _ ≤ 2 * (2 * t * k) := Nat.mul_le_mul_left 2 hS
      _ = 4 * t * k := by ring
      _ ≤ _ := hm
  exact bad_reconstruction_mass_le p f (compressionReadSet c) (compressionFromReadSet A f c) h hε

/-- Number of joint guesses for effective block indices and binary labels, using the
binomial upper bound for each index block. -/
def compressionGuessBudget (m k t : ℕ) : ℝ :=
  ((((∑ j ∈ Finset.range (k + 1), m.choose j : ℕ) : ℝ) * (2 : ℝ)^k) ^ (2*t))

theorem compressionGuessBudget_card_le (m k t : ℕ) :
    (Fintype.card (CompressionIndexCode m k t) : ℝ) * (Fintype.card (CompressionLabelCode k t) : ℝ) ≤
      compressionGuessBudget m k t := by
  have hC : Fintype.card (CompressionIndexCode m k t) ≤
      (∑ j ∈ Finset.range (k + 1), m.choose j) ^ (2*t) := by
    unfold CompressionIndexCode
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_le_pow_left (compressionBlock_card_le m k) _
  have hL : Fintype.card (CompressionLabelCode k t) = (2^k)^(2*t) := by simp [CompressionLabelCode]
  unfold compressionGuessBudget
  rw [mul_pow]
  exact_mod_cast (Nat.mul_le_mul hC hL.le)

set_option maxHeartbeats 1200000 in
/-- The population fractional cover. Small empirical error is supplied by the proved
partial compression theorem; each trial uses an iid pool and uniform guesses for both
the compact code and its labels. The sample and entropy requirements are explicit. -/
theorem exists_population_fractionalCover {F : Set (X → Option Bool)} {d k m t : ℕ}
    (hF : partialVCAtMost F d) (hk : (d : ℝ) / ((k : ℝ) + 1) ≤ 1 / 3)
    (p : Law X) {ε : ℝ} (hε : 0 ≤ ε) (hemp : (8 / 9 : ℝ)^t ≤ ε / 8)
    (hsize : 4*t*k ≤ m+1)
    (hbudget : compressionGuessBudget (m + 1) k t * Real.exp (-((m : ℝ) + 1) * ε / 8) ≤ 1 / 2) :
    ∃ μ : Law (X → Bool), ∀ f ∈ F,
      (1 / 2 : ℝ) / compressionGuessBudget (m + 1) k t ≤
        μ.eventMass (fun g => partialPopulationLoss p f g ≤ ε) := by
  obtain ⟨A, hA⟩ := exists_effectivePartialCompression hF hk t
  let C := CompressionIndexCode (m+1) k t
  let L := CompressionLabelCode k t
  let Q := Law.pi (fun _ : Fin (m+1) => p)
  let decode (x : Fin (m+1) → X) (c : C) (l : L) := decodeCompression A x c l
  let Θ := {f : X → Option Bool // f ∈ F}
  let good (f : Θ) (g : X → Bool) := partialPopulationLoss p f.val g ≤ ε
  have hCpos : 0 < (Fintype.card C : ℝ) := by exact_mod_cast Fintype.card_pos
  have hLpos : 0 < (Fintype.card L : ℝ) := by exact_mod_cast Fintype.card_pos
  have hLone : 1 ≤ (Fintype.card L : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcounts : (Fintype.card C : ℝ) * (Fintype.card L : ℝ) ≤ compressionGuessBudget (m+1) k t :=
    compressionGuessBudget_card_le (m+1) k t
  have hβ (f : Θ) : (1/2 : ℝ) ≤ Q.eventMass (fun x => ∃ c l, good f (decode x c l)) := by
    let Bad (c : C) (x : Fin (m+1) → X) : Prop :=
      let g := decode x c (trueCompressionLabels x f.val c)
      ε < partialPopulationLoss p f.val g ∧ partialPoolError x f.val g ≤ ((m : ℝ)+1) * ε / 8
    have hbad (c : C) : Q.eventMass (Bad c) ≤ Real.exp (-((m : ℝ)+1) * ε / 8) := by
      simpa only [Q, Bad, decode, Nat.cast_add, Nat.cast_one] using bad_compression_mass_le p f.val A c hsize hε
    have hnone (x : Fin (m+1) → X) (h : ¬∃ c l, good f (decode x c l)) : ∃ c, Bad c x := by
      obtain ⟨c, hc⟩ := hA x f.val f.property
      refine ⟨c, ?_, ?_⟩
      · exact lt_of_not_ge (fun hg => h ⟨c, trueCompressionLabels x f.val c, hg⟩)
      · apply hc.trans
        have he := mul_le_mul_of_nonneg_left hemp (show 0 ≤ (m : ℝ) + 1 by positivity)
        linarith
    have he := (Law.eventMass_mono Q hnone).trans (Law.eventMass_exists_le Q Bad)
    have hs : (∑ c, Q.eventMass (Bad c)) ≤ (Fintype.card C : ℝ) * Real.exp (-((m : ℝ)+1) * ε / 8) := by
      calc
        _ ≤ ∑ _ : C, Real.exp (-((m : ℝ)+1) * ε / 8) := Finset.sum_le_sum (fun c _ => hbad c)
        _ = _ := by simp [nsmul_eq_mul]
    have hm : (Fintype.card C : ℝ) ≤ compressionGuessBudget (m+1) k t := by
      have h := mul_le_mul_of_nonneg_left hLone hCpos.le
      simpa only [mul_one] using h.trans hcounts
    have hbad := (he.trans hs).trans ((mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le).trans hbudget)
    rw [Law.eventMass_not] at hbad
    linarith
  obtain ⟨μ, hμ⟩ := fractionalCover_of_reconstruction Q decode good hβ
  refine ⟨μ, fun f hf => ?_⟩
  exact (div_le_div_of_nonneg_left (by norm_num) (mul_pos hCpos hLpos) hcounts).trans (hμ ⟨f,hf⟩)

set_option maxHeartbeats 1000000 in
/-- The calibrated partial-binary fractional cover. At accuracy `2^(-j-1)` its
inverse mass budget has logarithm at most `2048*d*(j+2)^2`, independent of the domain size. -/
theorem exists_partialVC_dyadic_fractionalCover {F : Set (X → Option Bool)} {d : ℕ}
    (hd : 0 < d) (hF : partialVCAtMost F d) (p : Law X) (j : ℕ) :
    ∃ μ : Law (X → Bool), ∀ f ∈ F,
      Real.exp (-2048 * (d : ℝ) * ((j : ℝ) + 2)^2) ≤
        μ.eventMass (fun g => partialPopulationLoss p f g ≤ (1/2 : ℝ)^(j+1)) := by
  let k := 3*d
  let q := j+2
  let t := 32*q
  let N := 16384*k*q^2*2^(j+1)
  let m := N-1
  let ε := (1/2 : ℝ)^(j+1)
  have hkpos : 0 < k := by dsimp [k]; omega
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hkpos
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q by dsimp [q]; omega)
  have hn : 0 < N := by dsimp [N, q]; positivity
  have hm : m+1 = N := Nat.sub_add_cancel (by omega)
  have hmr : (m : ℝ)+1 = (N : ℝ) := by exact_mod_cast hm
  have hpow : (1 : ℕ) ≤ 2^(j+1) := by
    have h : 0 < (2 : ℕ)^(j+1) := by positivity
    exact h
  have hq2 : q ≤ q^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (by dsimp [q]; omega)
  have hread : 4*t*k ≤ m+1 := by
    rw [hm]
    calc
      _ = 128*k*q := by unfold t; ring
      _ ≤ 16384*k*q^2 := Nat.mul_le_mul (Nat.mul_le_mul_right k (by decide : 128 ≤ 16384)) hq2
      _ ≤ _ := Nat.le_mul_of_pos_right _ hpow
  have hkn : k ≤ N := by
    calc
      _ ≤ 16384*k := Nat.le_mul_of_pos_left _ (by decide)
      _ ≤ 16384*k*q^2 := Nat.le_mul_of_pos_right _ (by dsimp [q]; positivity)
      _ ≤ N := Nat.le_mul_of_pos_right _ hpow
  have hweak : (d : ℝ)/((k : ℝ)+1) ≤ 1/3 := by
    apply (div_le_iff₀ (by positivity)).mpr
    dsimp [k]
    push_cast
    linarith
  have hemp : (8/9 : ℝ)^t ≤ ε/8 := by
    calc
      _ = ((8/9 : ℝ)^32)^q := by unfold t; rw [pow_mul]
      _ ≤ ((1/2 : ℝ)^2)^q := pow_le_pow_left₀ (by positivity) (by norm_num) _
      _ = (1/2 : ℝ)^(2*q) := by rw [pow_mul]
      _ ≤ (1/2 : ℝ)^(j+4) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp [q]; omega)
      _ = _ := by unfold ε; rw [show j+4=j+1+3 by omega, pow_add]; norm_num; ring
  let B := compressionGuessBudget N k t
  have hB : 0 < B := by
    have h : 1 ≤ ∑ i ∈ Finset.range (k+1), N.choose i := by
      simpa using (Finset.single_le_sum (f := fun i : ℕ => N.choose i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.zero_lt_succ k)))
    have hr : 0 < (((∑ i ∈ Finset.range (k+1), N.choose i : ℕ)):ℝ) := by exact_mod_cast h
    unfold B compressionGuessBudget
    positivity
  have hlog := compressionGuess_log_count_le hkpos hkn t
  change Real.log B ≤ _ at hlog
  have hratio : 2 * ((N : ℝ)/(k : ℝ)) = (2 : ℝ)^(j+16) * (q : ℝ)^2 := by
    unfold N
    push_cast
    rw [pow_add (2 : ℝ) j 16, pow_succ (2 : ℝ) j]
    norm_num
    field_simp
    ring
  rw [hratio, Real.log_mul (by positivity) (by positivity : 0 < (q : ℝ)^2).ne', Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlq : Real.log (q : ℝ) ≤ (q : ℝ)-1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlogfac : 1 + (((j : ℝ)+16)*Real.log 2 + 2*Real.log (q : ℝ)) ≤ 10 * (q : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hl2 (show 0 ≤ (j : ℝ)+16 by positivity)
    dsimp [q] at hlq ⊢
    push_cast at hlq ⊢
    linarith [show 0 ≤ (j : ℝ) by positivity]
  have hlogB : Real.log B ≤ 640 * (k : ℝ) * (q : ℝ)^2 := by
    calc
      _ ≤ (2*(t : ℝ)*(k : ℝ)) * (10*(q : ℝ)) := hlog.trans
        (mul_le_mul_of_nonneg_left hlogfac (by positivity))
      _ = _ := by unfold t; push_cast; ring
  have hNe : (N : ℝ)*ε/8 = 2048*(k : ℝ)*(q : ℝ)^2 := by
    have he : (2 : ℝ)^(j+1) * (1/2 : ℝ)^(j+1) = 1 := by rw [← mul_pow]; norm_num
    unfold N ε
    push_cast
    calc
      _ = 2048*(k : ℝ)*(q : ℝ)^2*((2 : ℝ)^(j+1)*(1/2 : ℝ)^(j+1)) := by ring
      _ = _ := by rw [he, mul_one]
  have hloghalf : Real.exp (-Real.log 2) = (1/2 : ℝ) := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hKone : (1 : ℝ) ≤ k := by exact_mod_cast hkpos
  have hKq : 1 ≤ (k : ℝ)*(q : ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hKone) (sq_nonneg (q : ℝ))]
  have hbudget : compressionGuessBudget (m+1) k t * Real.exp (-((m : ℝ)+1)*ε/8) ≤ 1/2 := by
    rw [hm, hmr]
    change B * _ ≤ _
    rw [← Real.exp_log hB, ← Real.exp_add, ← hloghalf, Real.exp_le_exp]
    nlinarith
  obtain ⟨μ,hμ⟩ := exists_population_fractionalCover hF hweak p (by positivity) hemp hread hbudget
  refine ⟨μ, fun f hf => ?_⟩
  refine le_trans ?_ (hμ f hf)
  rw [hm]
  change _ ≤ (1/2 : ℝ) / B
  rw [div_eq_mul_inv, ← hloghalf, ← Real.exp_log hB, ← Real.exp_neg, ← Real.exp_add, Real.exp_le_exp]
  have hDone : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hDq : 1 ≤ (d : ℝ)*(q : ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hDone) (sq_nonneg (q : ℝ))]
  have hDlog : Real.log B ≤ 1920*(d : ℝ)*(q : ℝ)^2 := by
    dsimp [k] at hlogB
    push_cast at hlogB
    nlinarith
  simp only [q, Nat.cast_add, Nat.cast_ofNat] at hDlog hDq
  linarith

end LeanPapers.DirectSums.Risk
