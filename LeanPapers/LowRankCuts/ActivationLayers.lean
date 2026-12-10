import LeanPapers.LowRankCuts.Sampling

/-! The exact finite transition between adjacent activation layers in Appendix C. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators

noncomputable section

namespace ActivationLayers

variable {A : Type*} [DecidableEq A] {m : ℕ}

def activeSet (top : A) (x : Fin m → A) : Finset (Fin m) :=
  Finset.univ.filter (fun i => x i = top)

@[simp] theorem mem_activeSet (top : A) (x : Fin m → A) (i : Fin m) :
    i ∈ activeSet top x ↔ x i = top := by simp [activeSet]

abbrev Layer (top : A) (m k : ℕ) :=
  {x : Fin m → A // (activeSet top x).card = k}

abbrev InactiveCoordinates (top : A) (x : Fin m → A) := {i : Fin m // x i ≠ top}

abbrev ActiveCoordinates (top : A) (x : Fin m → A) := {i : Fin m // x i = top}

abbrev InactiveRows (top : A) := {r : A // r ≠ top}

abbrev Transition (top : A) (m k : ℕ) :=
  Σ x : Layer top m k, InactiveCoordinates top x.val

abbrev ReversedTransition (top : A) (m k : ℕ) :=
  Σ y : Layer top m (k+1), ActiveCoordinates top y.val × InactiveRows top

theorem activeSet_switch (top : A) (x : Fin m → A) (i : Fin m) :
    activeSet top (Function.update x i top) = insert i (activeSet top x) := by
  ext j
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

theorem activeSet_deactivate (top : A) (x : Fin m → A) (i : Fin m)
    (r : InactiveRows top) :
    activeSet top (Function.update x i r.val) = (activeSet top x).erase i := by
  ext j
  by_cases h : j = i
  · subst j
    simp [r.property]
  · simp [h]

def forward (top : A) {k : ℕ} (p : Transition top m k) : Layer top m (k+1) :=
  ⟨Function.update p.1.val p.2.val top, by
    rw [activeSet_switch,Finset.card_insert_of_notMem (by simpa using p.2.property),p.1.property]⟩

private def backward (top : A) {k : ℕ} (p : ReversedTransition top m k) : Layer top m k :=
  ⟨Function.update p.1.val p.2.1.val p.2.2.val, by
    rw [activeSet_deactivate,Finset.card_erase_of_mem (by simpa using p.2.1.property),p.1.property]
    omega⟩

private theorem transition_ext {top : A} {k : ℕ} {p q : Transition top m k}
    (hx : p.1.val = q.1.val) (hi : p.2.val = q.2.val) : p = q := by
  rcases p with ⟨p,i⟩
  rcases q with ⟨q,j⟩
  have h : p = q := Subtype.ext hx
  subst q
  have h : i = j := Subtype.ext hi
  subst j
  rfl

private theorem reversed_transition_ext {top : A} {k : ℕ} {p q : ReversedTransition top m k}
    (hx : p.1.val = q.1.val) (hi : p.2.1.val = q.2.1.val)
    (hr : p.2.2.val = q.2.2.val) : p = q := by
  rcases p with ⟨p,i,r⟩
  rcases q with ⟨q,j,s⟩
  have h : p = q := Subtype.ext hx
  subst q
  have h : i = j := Subtype.ext hi
  have hr' : r = s := Subtype.ext hr
  subst j s
  rfl

/-- A forward switch remembers exactly the old inactive row. The reverse
parameterization has k+1 active indices and the same inactive-row alphabet
at every point on level k+1. -/
def transitionEquiv (top : A) (m k : ℕ) :
    Transition top m k ≃ ReversedTransition top m k where
  toFun p := ⟨forward top p,⟨p.2.val,Function.update_self ..⟩,⟨p.1.val p.2.val,p.2.property⟩⟩
  invFun p := ⟨backward top p,⟨p.2.1.val,by
    change Function.update p.1.val p.2.1.val p.2.2.val p.2.1.val ≠ top
    simpa only [Function.update_self] using p.2.2.property⟩⟩
  left_inv p := by
    have hx : (backward top ⟨forward top p,⟨p.2.val,Function.update_self ..⟩,
        ⟨p.1.val p.2.val,p.2.property⟩⟩).val = p.1.val := by
      change Function.update (Function.update p.1.val p.2.val top) p.2.val (p.1.val p.2.val) = p.1.val
      funext j
      by_cases h : j = p.2.val
      · subst j
        simp
      · simp [Function.update_of_ne h]
    exact transition_ext hx rfl
  right_inv p := by
    have hx : (forward top ⟨backward top p,⟨p.2.1.val,by
        change Function.update p.1.val p.2.1.val p.2.2.val p.2.1.val ≠ top
        simpa only [Function.update_self] using p.2.2.property⟩⟩).val = p.1.val := by
      change Function.update (Function.update p.1.val p.2.1.val p.2.2.val) p.2.1.val top = p.1.val
      funext j
      by_cases h : j = p.2.1.val
      · subst j
        simpa only [Function.update_self] using p.2.1.property.symm
      · simp [Function.update_of_ne h]
    exact reversed_transition_ext hx rfl (Function.update_self ..)

theorem card_active (top : A) (x : Fin m → A) :
    Fintype.card (ActiveCoordinates top x) = (activeSet top x).card :=
  Fintype.card_of_subtype _ (mem_activeSet top x)

theorem card_inactive (top : A) (x : Fin m → A) :
    Fintype.card (InactiveCoordinates top x) = m-(activeSet top x).card := by
  change Fintype.card {i : Fin m // ¬ x i = top} = _
  rw [Fintype.card_subtype_compl,Fintype.card_fin,card_active]

private theorem average_sigma_of_const_card {U : Type*} {V : U → Type*} [Fintype U]
    [∀ u, Fintype (V u)] (f : U → ℝ) {d : ℕ} (hd : 0 < d) (hV : ∀ u, Fintype.card (V u) = d) :
    average (fun p : Σ u, V u => f p.1) = average f := by
  have hD : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [average,Fintype.sum_sigma,Fintype.card_sigma,hV,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,Nat.cast_mul]
  rw [← Finset.mul_sum,mul_inv,mul_assoc,← mul_assoc ((d:ℝ)⁻¹),inv_mul_cancel₀ hD,one_mul]
  simp only [Nat.cast_id]

variable [Fintype A]

/-- Uniformly choosing a lower-layer point and then a currently inactive
coordinate gives a uniform source marginal. -/
theorem average_transition_source (top : A) {k : ℕ} (hk : k < m)
    (f : Layer top m k → ℝ) :
    average (fun p : Transition top m k => f p.1) = average f :=
  average_sigma_of_const_card (d := m-k) f (by omega) (fun x => by rw [card_inactive,x.property])

/-- Uniformly choosing an inactive coordinate on a uniform layer-k point
and setting it active gives a uniform point of layer k+1. -/
theorem average_transition_target (top : A) {k : ℕ} (hRow : Nonempty (InactiveRows top))
    (f : Layer top m (k+1) → ℝ) :
    average (fun p : Transition top m k => f (forward top p)) = average f := by
  letI := hRow
  calc
    _ = average (fun p : ReversedTransition top m k => f p.1) :=
      average_equiv (transitionEquiv top m k) (fun p => f p.1)
    _ = _ := average_sigma_of_const_card f
      (show 0 < (k+1)*Fintype.card (InactiveRows top) by positivity) (fun p => by
        rw [Fintype.card_prod,card_active,p.property])

end ActivationLayers
end
end LeanPapers.LowRankCuts
