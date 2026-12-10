import LeanPapers.LowRankCuts.ActivationLayers

/-! Extract a single rejected input with many accepting one-block switches
from a population error improvement over the best constant on Tribes. -/

namespace LeanPapers.LowRankCuts.ActivationLayers

open scoped BigOperators

noncomputable section

variable {A : Type*} [Fintype A] [DecidableEq A] {m : ℕ}

def switchSet (top : A) (h : (Fin m → A) → Bool) (x : Fin m → A) : Finset (Fin m) :=
  Finset.univ.filter (fun i => x i ≠ top ∧ h x = false ∧ h (Function.update x i top) = true)

omit [Fintype A] in
@[simp] theorem mem_switchSet (top : A) (h : (Fin m → A) → Bool) (x : Fin m → A) (i : Fin m) :
    i ∈ switchSet top h x ↔ x i ≠ top ∧ h x = false ∧ h (Function.update x i top) = true := by
  simp [switchSet]

def layerAcceptance (top : A) (h : (Fin m → A) → Bool) (k : ℕ) : ℝ :=
  average (fun z : Layer top m k => indicator (fun x => h x = true) z.val)

def zeroMass (top : A) (m : ℕ) : ℝ :=
  eventMass (fun x : Fin m → A => (activeSet top x).card = 0)

def activationRisk (top : A) (h : (Fin m → A) → Bool) : ℝ :=
  eventMass (fun x => (activeSet top x).card = 0 ↔ h x = true)

private theorem indicator_unit {X : Type*} (P : X → Prop) (x : X) :
    0 ≤ indicator P x ∧ indicator P x ≤ 1 := by
  unfold indicator
  split <;> norm_num

private theorem sum_indicator {X : Type*} [Fintype X] (P : X → Prop) [DecidablePred P] :
    (∑ x, indicator P x) = ((Finset.univ.filter P).card:ℝ) := calc
  _ = ∑ x, if P x then (1:ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : P x <;> simp [indicator,h]
  _ = _ := Finset.sum_boole P Finset.univ

private theorem layerAcceptance_unit (top : A) (h : (Fin m → A) → Bool) (k : ℕ) :
    0 ≤ layerAcceptance top h k ∧ layerAcceptance top h k ≤ 1 := by
  refine ⟨average_nonneg (fun x => (indicator_unit _ x.val).1),?_⟩
  unfold layerAcceptance
  by_cases hN : Nonempty (Layer top m k)
  · letI := hN
    rw [← average_const (Ω := Layer top m k) (1:ℝ)]
    exact average_mono (fun x => (indicator_unit _ x.val).2)
  · letI : IsEmpty (Layer top m k) := not_nonempty_iff.mp hN
    simp [average]

private theorem layer_increment_le (top : A) (h : (Fin m → A) → Bool)
    (hRow : Nonempty (InactiveRows top)) {k D : ℕ} (hk : k < m)
    (hD : ∀ x, (switchSet top h x).card ≤ D) :
    layerAcceptance top h (k+1) - layerAcceptance top h k ≤ (D:ℝ)/(m-k:ℕ) := by
  let P (p : Transition top m k) := h p.1.val = false ∧ h (forward top p).val = true
  unfold layerAcceptance
  rw [← average_transition_target top hRow,← average_transition_source top hk,← average_sub]
  refine (average_mono (g := indicator P) ?_).trans ?_
  · intro p
    unfold P indicator
    cases h₀ : h p.1.val <;> cases h₁ : h (forward top p).val <;> norm_num [h₀,h₁]
  · let E := Layer top m k
    let d := m-k
    have hd : (0:ℝ) < d := by exact_mod_cast (show 0 < d by dsimp [d]; omega)
    have hCard : Fintype.card (Transition top m k) = Fintype.card E * d := by
      have hProperty (z : E) : (activeSet top z.val).card = k := z.property
      rw [Fintype.card_sigma]
      simp only [card_inactive,hProperty,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,d,E]
    have hFib (z : E) :
        (∑ i : InactiveCoordinates top z.val, indicator P ⟨z,i⟩) ≤ (D:ℝ) := by
      let S := Finset.univ.filter (fun i : InactiveCoordinates top z.val => P ⟨z,i⟩)
      have hSub : S.card ≤ (switchSet top h z.val).card := by
        apply Finset.card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
        intro i hi
        have hP := (Finset.mem_filter.mp hi).2
        exact (mem_switchSet top h z.val i.val).mpr ⟨i.property,hP⟩
      have hId : (∑ i : InactiveCoordinates top z.val, indicator P ⟨z,i⟩) = (S.card:ℝ) := by
        exact sum_indicator (fun i : InactiveCoordinates top z.val => P ⟨z,i⟩)
      rw [hId]
      exact_mod_cast hSub.trans (hD z.val)
    have hSum : (∑ p, indicator P p) ≤ (Fintype.card E:ℝ)*(D:ℝ) := by
      rw [Fintype.sum_sigma]
      exact (Finset.sum_le_sum (fun z _ => hFib z)).trans_eq (by simp)
    unfold average
    rw [hCard,Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_left hSum (by positivity)).trans ?_
    by_cases he : Fintype.card E = 0
    · simp only [he,Nat.cast_zero,zero_mul,mul_zero]
      exact div_nonneg (Nat.cast_nonneg _) hd.le
    · have hE : (Fintype.card E:ℝ) ≠ 0 := by exact_mod_cast he
      change (((Fintype.card E:ℝ)*(d:ℝ))⁻¹)*((Fintype.card E:ℝ)*(D:ℝ)) ≤ _
      apply le_of_eq
      change _ = (D:ℝ)/(d:ℝ)
      field_simp

private theorem sum_activation_partition (top : A) (f : (Fin m → A) → ℝ) :
    (∑ x, f x) = ∑ k : Fin (m+1), ∑ z : Layer top m k.val, f z.val := by
  let e : (Fin m → A) ≃ (Σ k : Fin (m+1), Layer top m k.val) := {
    toFun := fun x => ⟨⟨(activeSet top x).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩,⟨x,rfl⟩⟩
    invFun := fun p => p.2.val
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨⟨k,hk⟩,⟨x,hx⟩⟩
      change (activeSet top x).card = k at hx
      subst k
      rfl }
  calc
    _ = ∑ p : (Σ k : Fin (m+1), Layer top m k.val), f p.2.val :=
      Fintype.sum_equiv e f (fun p => f p.2.val) (fun _ => rfl)
    _ = _ := Fintype.sum_sigma _

private theorem average_acceptance_le_layerEnvelope (top : A)
    (h : (Fin m → A) → Bool) (b : ℕ → ℝ)
    (hb : ∀ k ≤ m, layerAcceptance top h k ≤ b k) :
    eventMass (fun x => h x = true) ≤ average (fun x : Fin m → A => b (activeSet top x).card) := by
  unfold eventMass average
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [sum_activation_partition top,sum_activation_partition top]
  refine Finset.sum_le_sum (fun k _ => ?_)
  have hR : ∀ (z : Layer top m k.val), b (activeSet top z.val).card = b k.val :=
    fun z => congrArg b z.property
  simp only [hR,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  by_cases he : Fintype.card (Layer top m k.val) = 0
  · letI : IsEmpty (Layer top m k.val) := Fintype.card_eq_zero_iff.mp he
    simp
  · have hpos : 0 < (Fintype.card (Layer top m k.val):ℝ) := by exact_mod_cast Nat.pos_of_ne_zero he
    have hk := hb k.val (Nat.le_of_lt_succ k.isLt)
    unfold layerAcceptance average at hk
    exact (div_le_iff₀' hpos).mp (by simpa only [div_eq_inv_mul] using hk)

private theorem zero_weighted_acceptance (top : A) (h : (Fin m → A) → Bool)
    (hRow : Nonempty (InactiveRows top)) :
    average (fun x => indicator (fun x : Fin m → A => (activeSet top x).card = 0) x *
      indicator (fun x => h x = true) x) = zeroMass top m * layerAcceptance top h 0 := by
  let f (x : Fin m → A) := indicator (fun x => h x = true) x
  let L := Layer top m 0
  obtain ⟨r⟩ := hRow
  letI : Nonempty L := ⟨⟨fun _ => r.val,by simp [activeSet,r.property]⟩⟩
  let S := Finset.univ.filter (fun x : Fin m → A => (activeSet top x).card = 0)
  have hSub (x : Fin m → A) : x ∈ S ↔ (activeSet top x).card = 0 := by simp [S]
  have hCard : S.card = Fintype.card L := (Fintype.card_of_subtype S hSub).symm
  have hSum : (∑ x, indicator (fun x : Fin m → A => (activeSet top x).card = 0) x * f x) =
      ∑ y : L, f y.val := by
    simp only [indicator,ite_mul,one_mul,zero_mul,← Finset.sum_filter]
    exact Finset.sum_subtype S hSub f
  have hSum₀ : (∑ x, indicator (fun x : Fin m → A => (activeSet top x).card = 0) x) =
      (Fintype.card L:ℝ) := by
    rw [← hCard]
    exact sum_indicator (fun x : Fin m → A => (activeSet top x).card = 0)
  unfold zeroMass eventMass layerAcceptance average
  rw [hSum,hSum₀]
  have hL : (Fintype.card L:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  change _ = (_*(Fintype.card L:ℝ))*((Fintype.card L:ℝ)⁻¹ * _)
  rw [mul_assoc,← mul_assoc (Fintype.card L:ℝ),mul_inv_cancel₀ hL,one_mul]

/-- The gap below the best constant is at most total acceptance minus
zero-layer acceptance. -/
theorem activation_gap_le_acceptance (top : A) (h : (Fin m → A) → Bool)
    (hRow : Nonempty (InactiveRows top)) :
    min (zeroMass top m) (1-zeroMass top m) - activationRisk top h ≤
      eventMass (fun x => h x = true) - layerAcceptance top h 0 := by
  letI : Nonempty (Fin m → A) := ⟨fun _ => top⟩
  let f (x : Fin m → A) := indicator (fun x => h x = true) x
  let z (x : Fin m → A) := indicator (fun x => (activeSet top x).card = 0) x
  have he : activationRisk top h = 1-zeroMass top m - average f +
      2*zeroMass top m*layerAcceptance top h 0 := by
    have hPoint : indicator (fun x => (activeSet top x).card = 0 ↔ h x = true) =
        fun x => 1-z x - f x + 2*(z x * f x) := by
      funext x
      unfold z f indicator
      by_cases hz : (activeSet top x).card = 0 <;> cases hf : h x <;> norm_num [hz,hf]
    unfold activationRisk eventMass
    rw [hPoint,average_add,average_sub,average_sub,average_const,average_const_mul,
      zero_weighted_acceptance top h hRow]
    unfold zeroMass eventMass z
    ring
  have hA := layerAcceptance_unit top h 0
  unfold eventMass
  rw [he]
  rcases le_total (zeroMass top m) (1-zeroMass top m) with h₀ | h₀
  · rw [min_eq_left h₀]
    nlinarith [mul_nonneg (show 0 ≤ 1-2*zeroMass top m by linarith)
      (show 0 ≤ 1-layerAcceptance top h 0 by linarith [hA.2])]
  · rw [min_eq_right h₀]
    nlinarith [mul_nonneg (show 0 ≤ 2*zeroMass top m-1 by linarith) hA.1]

/-- If every rejecting input has at most D accepting switches, then its
advantage over a constant is at most 2(D+1)/m when the mean activation count
is at most one. -/
theorem activation_gap_le_switchCap (top : A) (h : (Fin m → A) → Bool)
    (hRow : Nonempty (InactiveRows top)) (hm : 0 < m) {D : ℕ}
    (hMean : average (fun x : Fin m → A => ((activeSet top x).card:ℝ)) ≤ 1)
    (hD : ∀ x, (switchSet top h x).card ≤ D) :
    min (zeroMass top m) (1-zeroMass top m) - activationRisk top h ≤ 2*((D:ℝ)+1)/(m:ℝ) := by
  letI : Nonempty (Fin m → A) := ⟨fun _ => top⟩
  let C : ℝ := 2*((D:ℝ)+1)/(m:ℝ)
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hHalf (k : ℕ) (hk : 2*k ≤ m) :
      layerAcceptance top h k ≤ layerAcceptance top h 0 + C*(k:ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hkm : k < m := by omega
      have hd : (0:ℝ) < (m-k:ℕ) := by exact_mod_cast (show 0 < m-k by omega)
      have hDenom : (m:ℝ) ≤ 2*((m-k:ℕ):ℝ) := by exact_mod_cast (show m ≤ 2*(m-k) by omega)
      have hBound : (D:ℝ)/(m-k:ℕ) ≤ C := by
        unfold C
        rw [div_le_div_iff₀ hd hmR]
        nlinarith [mul_le_mul_of_nonneg_left hDenom (Nat.cast_nonneg (α := ℝ) D)]
      have hdif := (layer_increment_le top h hRow hkm hD).trans hBound
      have hPrev := ih (by omega)
      push_cast
      linarith
  have hAll (k : ℕ) (_ : k ≤ m) :
      layerAcceptance top h k ≤ layerAcceptance top h 0 + C*(k:ℝ) := by
    by_cases hk : 2*k ≤ m
    · exact hHalf k hk
    · have hkR : (m:ℝ) < 2*(k:ℝ) := by exact_mod_cast (lt_of_not_ge hk)
      have hBig : 1 ≤ C*(k:ℝ) := by
        unfold C
        rw [div_mul_eq_mul_div,le_div_iff₀ hmR]
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) D) (Nat.cast_nonneg (α := ℝ) k)]
      linarith [(layerAcceptance_unit top h k).2,(layerAcceptance_unit top h 0).1]
  have hAve := average_acceptance_le_layerEnvelope top h (fun k => layerAcceptance top h 0 + C*(k:ℝ)) hAll
  rw [average_add,average_const,average_const_mul] at hAve
  have hGap := activation_gap_le_acceptance top h hRow
  have hProd := mul_le_mul_of_nonneg_left hMean hC
  linarith

/-- A population gap δ yields a rejected point with at least δ m/2 − 1
distinct inactive coordinates whose activation makes the formula accept. -/
theorem exists_many_accepting_switches (top : A) (h : (Fin m → A) → Bool)
    (hRow : Nonempty (InactiveRows top)) (hm : 0 < m)
    (hMean : average (fun x : Fin m → A => ((activeSet top x).card:ℝ)) ≤ 1)
    {δ : ℝ} (hδ : 0 < (δ*(m:ℝ))/2-1)
    (hGap : δ ≤ min (zeroMass top m) (1-zeroMass top m) - activationRisk top h) :
    ∃ x, h x = false ∧ δ*(m:ℝ)/2-1 ≤ ((switchSet top h x).card:ℝ) := by
  letI : Nonempty (Fin m → A) := ⟨fun _ => top⟩
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m → A))
    (fun z => (switchSet top h z).card) Finset.univ_nonempty
  have hCap := activation_gap_le_switchCap top h hRow hm hMean
    (fun z => hx z (Finset.mem_univ z))
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hSize : δ*(m:ℝ)/2-1 ≤ ((switchSet top h x).card:ℝ) := by
    have h := (le_div_iff₀ hmR).mp (hGap.trans hCap)
    linarith
  have hpos : 0 < (switchSet top h x).card := by exact_mod_cast hδ.trans_le hSize
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hpos
  exact ⟨x,((mem_switchSet top h x i).mp hi).2.1,hSize⟩

end
end LeanPapers.LowRankCuts.ActivationLayers
