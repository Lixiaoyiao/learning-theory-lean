import LeanPapers.LowRankCuts.BagComponents

/-! Marking the owner of a clique mode and the resulting uniform cut bounds. -/

namespace LeanPapers.LowRankCuts

open scoped BigOperators Classical Matrix

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def modeSupport (s : Cube I) : Finset I := Finset.univ.filter (fun i => s i = true)

def cliqueMode (adj : I → I → Prop) (s : Cube I) : Prop :=
  ∀ u ∈ modeSupport s, ∀ v ∈ modeSupport s, u ≠ v → adj u v

section Owner

variable [LinearOrder I]

/-- As in (23), constant and non-clique modes are removed, and a
nonempty clique is assigned to its minimum-index owner. `marks` are
the normalized marks `ξ/R`. -/
def markedCliqueCoeff (adj : I → I → Prop) (marks : I → ℂ) (a : Cube I → ℂ) (s : Cube I) : ℂ :=
  if h : (modeSupport s).Nonempty then
    if cliqueMode adj s then marks ((modeSupport s).min' h) * a s else 0
  else 0

omit [DecidableEq I] in
theorem norm_markedCliqueCoeff_le (adj : I → I → Prop) (marks : I → ℂ)
    (hmarks : ∀ v, ‖marks v‖ ≤ 1) (a : Cube I → ℂ) (s : Cube I) :
    ‖markedCliqueCoeff adj marks a s‖ ≤ ‖a s‖ := by
  unfold markedCliqueCoeff
  split
  · split
    · rw [norm_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hmarks _) (norm_nonneg (a s))
    · simp
  · simp

/-- A surviving marked mode is wholly contained in the bag of a selected
center that is itself in the mode. -/
theorem markedCliqueCoeff_has_owner (adj : I → I → Prop) (bag : I → Finset I)
    (hself : ∀ v, v ∈ bag v) (hbag : ∀ u v, adj u v → v ∈ bag u)
    (sel : Finset I) (marks : I → ℂ) (hsel : ∀ v, marks v ≠ 0 → v ∈ sel)
    (a : Cube I → ℂ) (s : Cube I) (h : markedCliqueCoeff adj marks a s ≠ 0) :
    a s ≠ 0 ∧ ∃ v : ↥sel, s v.1 = true ∧ modeWithin (bag v.1) s := by
  by_cases hS : (modeSupport s).Nonempty
  · by_cases hcl : cliqueMode adj s
    · rw [markedCliqueCoeff, dif_pos hS, if_pos hcl] at h
      let v := (modeSupport s).min' hS
      have hv : v ∈ modeSupport s := Finset.min'_mem _ _
      change marks v * a s ≠ 0 at h
      have hs : v ∈ sel := hsel v (by intro hh; exact h (by rw [hh, zero_mul]))
      refine ⟨by intro hh; exact h (by rw [hh, mul_zero]), ⟨v, hs⟩, (Finset.mem_filter.mp hv).2, ?_⟩
      intro u hu
      by_cases hvu : v = u
      · subst u
        exact hself v
      · exact hbag v u (hcl v hv u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩) hvu)
    · simp [markedCliqueCoeff, hS, hcl] at h
  · simp [markedCliqueCoeff, hS] at h

end Owner

theorem crossingCharge_anticancel (L : Finset I)
    (a : Cube I → ℂ) (phase : ℂ) : crossingCharge L (fun s => phase*a s) ≤ crossingCharge L a := by
  unfold crossingCharge
  by_cases h : hasCrossingMode L (fun s => phase*a s)
  · obtain ⟨s, hs, hn⟩ := h
    have h' : hasCrossingMode L a := ⟨s, hs, by
      intro hz
      apply hn
      change phase*a s = 0
      rw [hz, mul_zero]⟩
    have h'' : hasCrossingMode L (fun s => phase*a s) := ⟨s,hs,hn⟩
    simp [h', h'']
  · rw [if_neg h]
    split <;> norm_num

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- On a draw with small selected components, the same bag order gives
the regular-product cut approximation simultaneously for every prefix
and every phase on the coefficient-extraction grid. -/
theorem marked_regularProduct_cut_approximations_for_order {n r N b K₀ : ℕ} (hr : 0 < r)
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
    (hN : ∀ i, Fintype.card (TiltEnvelopeIndex (K i)) ≤ N) (hmass : (∑ i, dyadicMass (w i)) ≤ massBudget)
    (order : Equiv.Perm (Fin n)) (hcontig : ∀ b : BagComponent bag sel,
      contiguousBlock (fun x => (order x).val) (componentBagUnion bag sel b)) :
    let regular := fun i => markedCliqueCoeff adj marks (a i)
    ∀ (cut : ℕ) (phase : ℂ), ‖phase‖ ≤ 1 → ∀ T : ℝ,
      let L := prefixIndices (fun x => (order x).val) cut
      ∃ M : Matrix (Cube ↥L) (Cube ↥(Lᶜ)) ℂ,
        (M.rank:ℝ) ≤ Real.exp (((b:ℝ)+1)*Real.log 2*T + massBudget) ∧
        average (fun x => ‖(∏ i, (1+complexWalshExpansion (fun s => phase*regular i s) x)) -
          M (restrictCutSides L x).1 (restrictCutSides L x).2‖^4) ≤
        Real.exp (-4*regularCutTilt r*T + localCutMomentConstant (4*r) N C * (massBudget+K₀*r)/(r:ℝ)) := by
  let regular := fun i => markedCliqueCoeff adj marks (a i)
  have howner (i : J) (s : Cube (Fin n)) (hs : regular i s ≠ 0) :
      ∃ v : ↥sel, v.1 ∈ S i ∧ modeWithin (bag v.1) s := by
    obtain ⟨hs', v, hv, hmode⟩ := markedCliqueCoeff_has_owner adj bag hself hbag sel marks hsel (a i) s hs
    have hm : modeWithin (S i) s := by
      by_contra h
      exact hs' (envelopeCoefficients_supported (a i) (B i) (c i) (S i) (hsub i) (ha i) s h)
    exact ⟨v, hm _ hv, hmode⟩
  have hcross := bagOrder_crossing_cap_of_contiguous bag sel r K₀ hsize regular S hread howner
    (fun x => (order x).val) hcontig
  dsimp only
  intro cut phase hphase T
  let L := prefixIndices (fun x => (order x).val) cut
  let coeff (i : J) (s : Cube (Fin n)) := phase*regular i s
  have hcoeff (i : J) (s : Cube (Fin n)) : ‖coeff i s‖ ≤ ∑ k, c i k * envelopeCoeff (B i k) s := by
    calc
      _ = ‖phase‖*‖regular i s‖ := norm_mul _ _
      _ ≤ ‖regular i s‖ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hphase (norm_nonneg _)
      _ ≤ ‖a i s‖ := norm_markedCliqueCoeff_le adj marks hmarks (a i) s
      _ ≤ _ := ha i s
  have hcross' : (∑ i, crossingCharge L (coeff i)) ≤ (K₀:ℝ)*r := by
    have h := (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => crossingCharge_anticancel L (regular i) phase))
    exact h.trans (by exact_mod_cast hcross cut)
  simpa only [L, coeff, regular] using regularProduct_cut_approximation hr L coeff B c hC hc hcap hcoeff
    S hsub hread w hw hwidth hN hmass hcross' T

theorem marked_regularProduct_cut_approximations {n r N b K₀ : ℕ} (hr : 0 < r)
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
    (hN : ∀ i, Fintype.card (TiltEnvelopeIndex (K i)) ≤ N) (hmass : (∑ i, dyadicMass (w i)) ≤ massBudget) :
    let regular := fun i => markedCliqueCoeff adj marks (a i)
    ∀ (cut : ℕ) (phase : ℂ), ‖phase‖ ≤ 1 → ∀ T : ℝ,
      let L := prefixIndices (fun x => (selectedBagOrder bag sel x).val) cut
      ∃ M : Matrix (Cube ↥L) (Cube ↥(Lᶜ)) ℂ,
        (M.rank:ℝ) ≤ Real.exp (((b:ℝ)+1)*Real.log 2*T + massBudget) ∧
        average (fun x => ‖(∏ i, (1+complexWalshExpansion (fun s => phase*regular i s) x)) -
          M (restrictCutSides L x).1 (restrictCutSides L x).2‖^4) ≤
        Real.exp (-4*regularCutTilt r*T + localCutMomentConstant (4*r) N C * (massBudget+K₀*r)/(r:ℝ)) :=
  marked_regularProduct_cut_approximations_for_order hr adj bag hself hbag sel marks hsel
    hmarks hsize a B c hC hc hcap ha S hsub hread w hw hwidth hN hmass
    (selectedBagOrder bag sel) (selectedBagOrder_contiguous bag sel)

theorem exists_marked_regularProduct_cut_approximations {n r N b K₀ : ℕ} (hr : 0 < r)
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
    (hN : ∀ i, Fintype.card (TiltEnvelopeIndex (K i)) ≤ N) (hmass : (∑ i, dyadicMass (w i)) ≤ massBudget) :
    let regular := fun i => markedCliqueCoeff adj marks (a i)
    ∃ order : Equiv.Perm (Fin n), ∀ (cut : ℕ) (phase : ℂ), ‖phase‖ ≤ 1 → ∀ T : ℝ,
      let L := prefixIndices (fun x => (order x).val) cut
      ∃ M : Matrix (Cube ↥L) (Cube ↥(Lᶜ)) ℂ,
        (M.rank:ℝ) ≤ Real.exp (((b:ℝ)+1)*Real.log 2*T + massBudget) ∧
        average (fun x => ‖(∏ i, (1+complexWalshExpansion (fun s => phase*regular i s) x)) -
          M (restrictCutSides L x).1 (restrictCutSides L x).2‖^4) ≤
        Real.exp (-4*regularCutTilt r*T + localCutMomentConstant (4*r) N C * (massBudget+K₀*r)/(r:ℝ)) := by
  refine ⟨selectedBagOrder bag sel, ?_⟩
  exact marked_regularProduct_cut_approximations hr adj bag hself hbag sel marks hsel
    hmarks hsize a B c hC hc hcap ha S hsub hread w hw hwidth hN hmass

end
end LeanPapers.LowRankCuts
