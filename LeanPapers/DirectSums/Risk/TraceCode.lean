import LeanPapers.DirectSums.Risk.MulticlassCoverReduction

/-! A logarithmic-length binary code for the partial multiclass trace cover. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

private theorem error_fairBoolPair_expect :
    (Law.pi (fun _ : Bool => fairBit)).expect (fun s => error (s true) (s false)) = 1/2 := by
  have he (s : Bool → Bool) : error (s true) (s false) =
      (1/2 : ℝ) * (1 - ∏ i, rademacherSign (s i)) := by
    rw [Fintype.prod_bool]
    cases ht : s true <;> cases hf : s false <;> norm_num [error, ht, hf, rademacherSign]
  simp_rw [he, Law.expect_mul_left, Law.expect_sub, Law.expect_const, Law.expect_pi]
  norm_num [Fintype.prod_bool, fairBit_expect, rademacherSign]

private theorem error_iidBit_expect {A : Type*} [Fintype A] {a a' : A} (hne : a ≠ a') :
    (Law.pi (fun _ : A => fairBit)).expect (fun s => error (s a) (s a')) = 1/2 := by
  let tag (b : Bool) : A := if b then a else a'
  have htag : Function.Injective tag := by
    intro u v h
    cases u <;> cases v <;> simp_all [tag, Ne.symm hne]
  let e : Bool ↪ A := ⟨tag, htag⟩
  have h := Law.expect_pi_embedding (fun _ : A => fairBit) e (fun r => error (r true) (r false))
  change (Law.pi (fun _ : A => fairBit)).expect (fun s => error (s (tag true)) (s (tag false))) =
    (Law.pi (fun _ : Bool => fairBit)).expect (fun s => error (s true) (s false)) at h
  simpa only [tag, if_true, Bool.false_eq_true, if_false, error_fairBoolPair_expect] using h

/-- Independent fair bits give a logarithmic-length code with relative distance at least one eighth. -/
theorem exists_traceCode {A : Type*} [Fintype A] [Nonempty A] :
    ∃ code : A → Fin ⌈16 * Real.log (2 * (Fintype.card A : ℝ))⌉₊ → Bool,
      ∀ a a', a ≠ a' → (⌈16 * Real.log (2 * (Fintype.card A : ℝ))⌉₊ : ℕ) / (8 : ℝ) ≤
        traceWordDistance (code a) (code a') := by
  let K : ℝ := Fintype.card A
  have hK : 0 < K := by dsimp [K]; exact_mod_cast Fintype.card_pos
  let n := ⌈16 * Real.log (2*K)⌉₊
  let row : Law (A → Bool) := Law.pi (fun _ : A => fairBit)
  let P := Law.pi (fun _ : Fin n => row)
  let Bad (z : A×A) (s : Fin n → A → Bool) :=
    z.1 ≠ z.2 ∧ traceWordDistance (fun i => s i z.1) (fun i => s i z.2) ≤ (n : ℝ)/8
  have hpair (z : A×A) : P.eventMass (Bad z) ≤ Real.exp (-(n : ℝ)/8) := by
    by_cases h : z.1 = z.2
    · simp [Bad, h, Law.eventMass, Law.expect_const, (Real.exp_pos _).le]
    · let f (r : A → Bool) := some (r z.2)
      let g (r : A → Bool) := r z.1
      have hm : (1/2 : ℝ) ≤ partialPopulationLoss row f g := by
        unfold partialPopulationLoss
        change (1/2 : ℝ) ≤ (Law.pi (fun _ : A => fairBit)).expect (fun s => error (s z.1) (s z.2))
        exact (error_iidBit_expect h).ge
      have ht := iid_partial_error_lower_tail (I := Fin n) row f g hm
      simp only [Fintype.card_fin] at ht
      rw [show (n : ℝ)*(1/2)/4 = (n : ℝ)/8 by ring, show -(n : ℝ)*(1/2)/4 = -(n : ℝ)/8 by ring] at ht
      exact (Law.eventMass_mono P (fun _ hs => hs.2)).trans ht
  have hprob := (Law.eventMass_exists_le P Bad).trans (Finset.sum_le_sum (fun z _ => hpair z))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul] at hprob
  have hlog : -(n : ℝ)/8 ≤ -((2 : ℕ) : ℝ)*Real.log (2*K) := by
    have hn := Nat.le_ceil (16 * Real.log (2*K))
    change 16*Real.log (2*K) ≤ (n : ℝ) at hn
    norm_num
    linarith
  have hexp : Real.exp (-(n : ℝ)/8) ≤ ((2*K)^2)⁻¹ := by
    apply (Real.exp_le_exp.mpr hlog).trans_eq
    rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by positivity)]
  have hsmall : P.eventMass (fun s => ∃ z, Bad z s) < 1 := by
    change P.eventMass (fun s => ∃ z, Bad z s) ≤ K*K*Real.exp (-(n : ℝ)/8) at hprob
    have he : K * K * ((2*K)^2)⁻¹ = (1/4 : ℝ) := by field_simp; ring
    have hb := (hprob.trans (mul_le_mul_of_nonneg_left hexp (by positivity))).trans_eq he
    linarith
  have hs : ∃ s, ¬ ∃ z, Bad z s := by
    by_contra! hn
    have he : P.eventMass (fun s => ∃ z, Bad z s) = 1 := by
      unfold Law.eventMass
      simp only [hn, if_true, Law.expect_const]
    linarith
  obtain ⟨s, hs⟩ := hs
  refine ⟨fun a i => s i a, fun a a' ha => ?_⟩
  exact (lt_of_not_ge (fun h => hs ⟨(a,a'), ha, h⟩)).le

/-- A dyadic cover of finite partial multiclass traces, with entropy quadratic in
the scale and in the logarithm of the maximum local alphabet size. -/
theorem exists_multiclass_dyadic_cover {I X Y A : Type*}
    [Fintype I] [Fintype A] [Nonempty A]
    {H : Set (X → Y)} {v : ℕ} (hv : 0 < v) (hH : natarajanAtMost H v)
    (x : I → X) (decode : I → A → Y) (hdecode : ∀ i, Function.Injective (decode i))
    (F : Set (I → Option A))
    (hF : ∀ f ∈ F, ∃ h ∈ H, ∀ i a, f i = some a → h (x i) = decode i a)
    (p : Law I) (j : ℕ) :
    ∃ C : Finset (I → A),
      (C.card : ℝ) ≤ Real.exp (1474560*(v : ℝ)*(Real.log (2*(Fintype.card A : ℝ)))^2*((j : ℝ)+6)^2) ∧
      ∀ f ∈ F, ∃ g ∈ C, partialMulticlassLoss p f g ≤ (1/2 : ℝ)^j := by
  let L := Real.log (2*(Fintype.card A : ℝ))
  let n := ⌈16*L⌉₊
  let d := ⌈8*(v : ℝ)*L⌉₊
  have hA : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hL : (1/2 : ℝ) ≤ L := by
    unfold L
    have he := Real.log_le_log (show (0 : ℝ) < 2 by norm_num) (show 2 ≤ 2*(Fintype.card A : ℝ) by linarith)
    linarith [Real.log_two_gt_d9]
  have hv' : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hL' : 0 < L := by linarith
  have hn : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have hd : 0 < d := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨code, hsep⟩ := exists_traceCode (A := A)
  have hdist : 0 < (n : ℝ)/8 := by positivity
  obtain ⟨C, hcard, hfit⟩ := exists_multiclass_cover_of_code hv hH hd (Nat.le_ceil (8*(v : ℝ)*L))
    x decode hdecode F hF code hdist hsep p (j+4)
  simp only [Fintype.card_fin] at hcard hfit
  refine ⟨C, hcard.trans (Real.exp_le_exp.mpr ?_), fun f hf => ?_⟩
  · have hn' : (n : ℝ) ≤ 18*L := by
      have h := Nat.ceil_lt_add_one (show 0 ≤ 16*L by positivity)
      change (n : ℝ) < 16*L+1 at h
      linarith
    have hd' : (d : ℝ) ≤ 10*(v : ℝ)*L := by
      have h := Nat.ceil_lt_add_one (show 0 ≤ 8*(v : ℝ)*L by positivity)
      change (d : ℝ) < 8*(v : ℝ)*L+1 at h
      nlinarith only [h, hL, mul_nonneg (sub_nonneg.mpr hv') hL'.le]
    have hnd : (n : ℝ)*(d : ℝ) ≤ (18*L)*(10*(v : ℝ)*L) :=
      mul_le_mul hn' hd' (by positivity) (by positivity)
    calc
      _ = ((n : ℝ)*(d : ℝ)) * (8192*((j : ℝ)+6)^2) := by push_cast; ring
      _ ≤ ((18*L)*(10*(v : ℝ)*L)) * (8192*((j : ℝ)+6)^2) :=
        mul_le_mul_of_nonneg_right hnd (by positivity)
      _ = _ := by change _ = 1474560*(v : ℝ)*L^2*((j : ℝ)+6)^2; ring
  · obtain ⟨g, hg, hs⟩ := hfit f hf
    refine ⟨g, hg, hs.trans_eq ?_⟩
    apply (div_eq_iff (half_pos hdist).ne').2
    rw [pow_add]
    ring

end LeanPapers.DirectSums.Risk
