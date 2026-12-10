import LeanPapers.LowRankCuts.TribesSpectrum
import Mathlib.Data.Finset.Powerset

/-! The finite Fourier layers and sparse squared-loss lower bound of D.1. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical
noncomputable section

def tribesFourierLayer (m w ℓ : ℕ) : Finset (Cube (Fin m × Fin w)) :=
  Finset.univ.filter (fun s => tribesBlockLevel s = ℓ)

abbrev NonzeroTribesRow (w : ℕ) := {a : Cube (Fin w) // a ≠ fun _ => false}

private def tribesFiberEquiv {m w : ℕ} (S : Finset (Fin m)) :
    {s : Cube (Fin m × Fin w) // tribesBlockSupport s = S} ≃ (S → NonzeroTribesRow w) := by
  classical
  let put (a : S → NonzeroTribesRow w) (p : Fin m × Fin w) : Bool :=
    if h : p.1 ∈ S then (a ⟨p.1,h⟩).val p.2 else false
  have hput (a : S → NonzeroTribesRow w) : tribesBlockSupport (put a) = S := by
    ext i
    by_cases hi : i ∈ S
    · have hr : tribesRow (put a) i = (a ⟨i,hi⟩).val := by funext j; simp [tribesRow, put, hi]
      simp [tribesBlockSupport, hr, (a ⟨i,hi⟩).property, hi]
    · have hr : tribesRow (put a) i = (fun _ => false) := by funext j; simp [tribesRow, put, hi]
      simp [tribesBlockSupport, hr, hi]
  refine {
    toFun := fun s i => ⟨tribesRow s.val i.val, ?_⟩
    invFun := fun a => ⟨put a, hput a⟩
    left_inv := ?_
    right_inv := ?_ }
  · have h : i.val ∈ tribesBlockSupport s.val := s.property.symm ▸ i.property
    simpa [tribesBlockSupport] using h
  · intro s
    apply Subtype.ext
    funext p
    by_cases h : p.1 ∈ S
    · simp [put, h, tribesRow]
    · have hz : tribesRow s.val p.1 = (fun _ => false) := by
        have h' : p.1 ∉ tribesBlockSupport s.val := s.property.symm ▸ h
        simpa [tribesBlockSupport] using h'
      simp only [put, h]
      exact (congrFun hz p.2).symm
  · intro a
    funext i
    apply Subtype.ext
    funext j
    simp [tribesRow, put, i.property]

private theorem nonzeroTribesRow_card (w : ℕ) : Fintype.card (NonzeroTribesRow w) = 2^w-1 := by
  classical
  change Fintype.card {a : Cube (Fin w) // ¬a = (fun _ => false)} = _
  rw [Fintype.card_subtype_compl]
  simp [Fintype.card_bool]

private theorem tribesFiber_card {m w : ℕ} (S : Finset (Fin m)) :
    Fintype.card {s : Cube (Fin m × Fin w) // tribesBlockSupport s = S} =
      (2^w-1)^S.card := by
  classical
  rw [Fintype.card_congr (tribesFiberEquiv S), Fintype.card_fun, Fintype.card_coe, nonzeroTribesRow_card]

theorem tribesFourierLayer_card (m w ℓ : ℕ) :
    (tribesFourierLayer m w ℓ).card = m.choose ℓ*(2^w-1)^ℓ := by
  classical
  let A := {s : Cube (Fin m × Fin w) // tribesBlockLevel s = ℓ}
  let B := {S : Finset (Fin m) // S.card = ℓ}
  let block (x : A) : B := ⟨tribesBlockSupport x.val, x.property⟩
  have hA : Fintype.card A = (tribesFourierLayer m w ℓ).card :=
    Fintype.card_of_subtype _ (by intro x; simp [tribesFourierLayer])
  have hB : Fintype.card B = m.choose ℓ := by
    calc
      _ = ((Finset.univ : Finset (Fin m)).powersetCard ℓ).card :=
        Fintype.card_of_subtype _ (by intro S; simp [Finset.mem_powersetCard])
      _ = _ := by simp [Finset.card_powersetCard]
  have hf (S : B) : Fintype.card {x : A // block x = S} = (2^w-1)^ℓ := by
    let e : {x : A // block x = S} ≃ {s : Cube (Fin m × Fin w) // tribesBlockSupport s = S.val} :=
      { toFun := fun x => ⟨x.val.val, congrArg Subtype.val x.property⟩
        invFun := fun s => ⟨⟨s.val, by
          change (tribesBlockSupport s.val).card = ℓ
          rw [s.property]
          exact S.property⟩, Subtype.ext s.property⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext rfl }
    rw [Fintype.card_congr e, tribesFiber_card, S.property]
  rw [← hA, ← Fintype.card_congr (Equiv.sigmaFiberEquiv block), Fintype.card_sigma]
  simp only [hf, Finset.sum_const, Finset.card_univ, hB, nsmul_eq_mul, Nat.cast_id]

private theorem tribesBlockLevel_zero (m w : ℕ) :
    tribesBlockLevel (m := m) (w := w) (fun _ => false) = 0 := by
  have h (i : Fin m) : tribesRow (w := w) (fun _ => false) i = (fun _ => false) := rfl
  simp [tribesBlockLevel, tribesBlockSupport, h]

private theorem tribesLayer_coeff (m w ℓ : ℕ) (hℓ : 0 < ℓ)
    (s : Cube (Fin m × Fin w)) (hs : s ∈ tribesFourierLayer m w ℓ) :
    walshCoeff tribesSigned s = -2 * (1-tribesBlockProbability w)^(m-ℓ)*(-tribesBlockProbability w)^ℓ := by
  have h : tribesBlockLevel s = ℓ := (Finset.mem_filter.mp hs).2
  have hn : s ≠ (fun _ => false) := by
    intro he
    subst s
    rw [tribesBlockLevel_zero] at h
    omega
  simpa only [h] using tribes_walsh_coefficient s hn

def tribesFourierLayerMass (m w ℓ : ℕ) : ℝ :=
  ∑ s ∈ tribesFourierLayer m w ℓ, walshCoeff tribesSigned s ^ 2

theorem tribesFourierLayerMass_eq (m w ℓ : ℕ) (hℓ : 0 < ℓ) :
    let p := tribesBlockProbability w
    tribesFourierLayerMass m w ℓ =
      ((tribesFourierLayer m w ℓ).card : ℝ) * (-2*(1-p)^(m-ℓ)*(-p)^ℓ)^2 := by
  dsimp only [tribesFourierLayerMass]
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro s hs
  rw [tribesLayer_coeff m w ℓ hℓ s hs]

private theorem walshCoeff_diff {I : Type*} [Fintype I] [DecidableEq I]
    (f g : Cube I → ℝ) (s : Cube I) :
    walshCoeff (fun x => f x - g x) s = walshCoeff f s - walshCoeff g s := by
  simp only [walshCoeff, correlation, sub_mul, average_sub]

/-- A version without division also covers empty layers and budgets larger than
the number of coefficients in the layer. -/
theorem tribes_sparse_squared_loss (m w ℓ q : ℕ) (hℓ : 0 < ℓ) (g : Cube (Fin m × Fin w) → ℝ)
    (hg : (Finset.univ.filter (fun s => walshCoeff g s ≠ 0)).card ≤ q) :
    let p := tribesBlockProbability w
    (((tribesFourierLayer m w ℓ).card : ℝ)-q)*(-2*(1-p)^(m-ℓ)*(-p)^ℓ)^2 ≤
      l2Sq (fun x => tribesSigned x-g x) := by
  classical
  let layer := tribesFourierLayer m w ℓ
  let missing := layer.filter (fun s => walshCoeff g s = 0)
  let present := layer.filter (fun s => walshCoeff g s ≠ 0)
  let a := -2*(1-tribesBlockProbability w)^(m-ℓ)*(-tribesBlockProbability w)^ℓ
  have hcard : missing.card + present.card = layer.card :=
    Finset.card_filter_add_card_filter_not (s := layer) (fun s => walshCoeff g s = 0)
  have hp : present.card ≤ q := (Finset.card_le_card (fun s hs => Finset.mem_filter.mpr
    ⟨Finset.mem_univ s, (Finset.mem_filter.mp hs).2⟩)).trans hg
  have hN : (layer.card : ℝ) - q ≤ missing.card := by
    have hc : (missing.card : ℝ) + present.card = layer.card := by exact_mod_cast hcard
    have hl : (present.card : ℝ) ≤ q := by exact_mod_cast hp
    linarith
  change ((layer.card : ℝ)-q)*a^2 ≤ _
  calc
    _ ≤ missing.card*a^2 := mul_le_mul_of_nonneg_right hN (sq_nonneg a)
    _ = ∑ s ∈ missing, walshCoeff (fun x => tribesSigned x-g x) s ^ 2 := by
      simp_rw [walshCoeff_diff]
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro s hs
      obtain ⟨hs₁,hs₂⟩ := Finset.mem_filter.mp hs
      rw [hs₂, sub_zero, tribesLayer_coeff m w ℓ hℓ s hs₁]
    _ ≤ ∑ s, walshCoeff (fun x => tribesSigned x-g x) s ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = _ := walsh_parseval _

theorem tribesFourierLayerMass_binomial (m w ℓ : ℕ) (hℓ : 0 < ℓ) (hm : ℓ ≤ m) :
    let p := tribesBlockProbability w
    tribesFourierLayerMass m w ℓ =
      4*(1-p)^m*((m.choose ℓ : ℝ)*p^ℓ*(1-p)^(m-ℓ)) := by
  let p := tribesBlockProbability w
  let B := (((2:ℕ)^w-1:ℕ):ℝ)
  let C := (m.choose ℓ : ℝ)
  have hp : B*p^2 = p*(1-p) := by
    have hn : 1 ≤ (2:ℕ)^w := Nat.succ_le_of_lt (by positivity)
    have he : (2 : ℝ)^w ≠ 0 := by positivity
    simp only [B, Nat.cast_sub hn, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      p, tribesBlockProbability]
    field_simp
  have hsign : ((-p)^ℓ)^2 = (p^2)^ℓ := by
    rw [← pow_mul, Nat.mul_comm ℓ 2, pow_mul, neg_sq]
  have hpower : ((1-p)^(m-ℓ))^2*(1-p)^ℓ = (1-p)^m*(1-p)^(m-ℓ) := by
    rw [← pow_mul, ← pow_add, ← pow_add]
    congr 1
    omega
  rw [tribesFourierLayerMass_eq m w ℓ hℓ, tribesFourierLayer_card]
  push_cast only [Nat.cast_mul, Nat.cast_pow]
  change C*B^ℓ*(-2*(1-p)^(m-ℓ)*(-p)^ℓ)^2 = _
  calc
    _ = 4*C*((1-p)^(m-ℓ))^2*(B^ℓ*(p^2)^ℓ) := by rw [← hsign]; ring
    _ = 4*C*((1-p)^(m-ℓ))^2*(p*(1-p))^ℓ := by rw [← mul_pow, hp]
    _ = 4*C*p^ℓ*(((1-p)^(m-ℓ))^2*(1-p)^ℓ) := by rw [mul_pow]; ring
    _ = _ := by
      rw [hpower]
      change _ = 4*(1-p)^m*(C*p^ℓ*(1-p)^(m-ℓ))
      ring

theorem tribes_halfLayer_requires_coefficients (m w ℓ q : ℕ) (hw : 0 < w) (hℓ : 0 < ℓ)
    (g : Cube (Fin m × Fin w) → ℝ) (hg : (Finset.univ.filter (fun s => walshCoeff g s ≠ 0)).card ≤ q)
    (herr : l2Sq (fun x => tribesSigned x-g x) ≤ tribesFourierLayerMass m w ℓ / 2) :
    ((m.choose ℓ * (2^w-1)^ℓ : ℕ) : ℝ) / 2 ≤ (q : ℝ) := by
  let p := tribesBlockProbability w
  let a := -2*(1-p)^(m-ℓ)*(-p)^ℓ
  have hp : 0 < p := by unfold p tribesBlockProbability; positivity
  have hp₁ : p < 1 := by
    unfold p tribesBlockProbability
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) hw.ne')
  have ha : 0 < a^2 := by
    apply sq_pos_of_ne_zero
    unfold a
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (sub_pos.mpr hp₁).ne')) (pow_ne_zero _ (neg_ne_zero.mpr hp.ne'))
  have h := (tribes_sparse_squared_loss m w ℓ q hℓ g hg).trans herr
  rw [tribesFourierLayerMass_eq m w ℓ hℓ, tribesFourierLayer_card] at h
  let N := ((m.choose ℓ * (2^w-1)^ℓ : ℕ) : ℝ)
  have H : (N-q)*a^2 ≤ N*a^2/2 := h
  have HH : (N-q)*a^2 ≤ (N/2)*a^2 := by convert H using 1; ring
  have E := (mul_le_mul_iff_of_pos_right ha).mp HH
  change N/2 ≤ (q : ℝ)
  linarith

end
end LeanPapers.LowRankCuts




