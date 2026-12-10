import LeanPapers.DirectSums.Risk.LowWeightTraceCover

/-! Prefix entropy and conditional hit conflicts for the multiscale trace covers. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

/-- Prefixes record the selected representatives at scales one through `j`. -/
abbrev TraceCoverPrefix {G : Type*} (C : ℕ → Finset G) (j : ℕ) := (k : Fin j) → ↥(C (k.val+1))

theorem traceCoverPrefix_card_le {G : Type*} (C : ℕ → Finset G) (j : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (hC : ∀ k, ((C k).card : ℝ) ≤ Real.exp (c*((k : ℝ)+1)^4)) :
    (Fintype.card (TraceCoverPrefix C j) : ℝ) ≤ Real.exp (c*((j : ℝ)+1)^5) := by
  rw [Fintype.card_pi, Nat.cast_prod]
  simp only [Fintype.card_coe]
  calc
    _ ≤ ∏ _ : Fin j, Real.exp (c*((j : ℝ)+1)^4) := by
      apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro k _
      refine (hC (k.val + 1)).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hc))
      apply pow_le_pow_left₀ (by positivity)
      have hk : (k.val : ℝ)+1 ≤ j := by exact_mod_cast k.isLt
      push_cast
      linarith
    _ = Real.exp ((j : ℝ)*(c*((j : ℝ)+1)^4)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have he : (j : ℝ) ≤ (j : ℝ)+1 := by linarith
      have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ c*((j : ℝ)+1)^4 by positivity)
      convert hh using 1 <;> ring

/-- The paper's actual selected partial traces supply both the polynomial in the
prefix entropy and the dyadic conditional conflict bound at each positive scale. -/
theorem exists_lowWeightTrace_prefixConflicts {X Y Ω : Type*} [Fintype Y] [Fintype Ω]
    {H : Set (X → Y)} {v m : ℕ} (hv : 0 < v) (hH : natarajanAtMost H v) (hm : 0 < m)
    (x : Fin m → X) (w : Fin m → Law Y) (fallback : Y) (p : Law Ω)
    (trace hit : Ω → Fin m → Option Y)
    (htrace : ∀ a, ∃ h ∈ H, ∀ i y, trace a i = some y → h (x i) = y)
    (hhit : ∀ a i y, hit a i = some y → trace a i = some y ∧ 0 < (w i).mass y) :
    ∃ (C : ℕ → Finset (Fin m → Y)) (rep : ∀ j, Ω → ↥(C j)),
      ∀ j : ℕ,
        let pre (a : Ω) : TraceCoverPrefix C (j+1) := fun k => rep (k.val+1) a
        (Fintype.card (TraceCoverPrefix C (j+1)) : ℝ) ≤ Real.exp (3397386240*(v : ℝ)*((j : ℝ)+2)^5) ∧
        (p.map pre).expect (fun u => ∑ i, conditionalHitConflict (p.condition (fun a => pre a = u)) (fun a => hit a i)) ≤
          2 * ((m : ℝ) + p.expect (fun a => ∑ i, (hit a i).elim 0 (fun y => (w i).mass y ^ (-(1/8 : ℝ))))) *
            (1/2 : ℝ)^(j+1) := by
  let F := Set.range trace
  have hF : ∀ f ∈ F, ∃ h ∈ H, ∀ i y, f i = some y → h (x i) = y := by
    rintro f ⟨a, rfl⟩
    exact htrace a
  have hstep (j : ℕ) := exists_lowWeightTrace_cover hv hH hm x w fallback F hF j
  choose C hC hfit using hstep
  have hrep (j : ℕ) (a : Ω) : ∃ g : ↥(C j),
      (∑ i, (retainPartialTrace (fun i => lowWeightMenu (w i) j) (trace a) i).elim 0 (fun y => error (g.val i) y)) ≤
        (m : ℝ)*(1/2 : ℝ)^j := by
    obtain ⟨g,hg,he⟩ := hfit j (trace a) ⟨a,rfl⟩
    exact ⟨⟨g,hg⟩, he⟩
  choose rep hrep using hrep
  refine ⟨C,rep,fun j => ?_⟩
  let pre (a : Ω) : TraceCoverPrefix C (j+1) := fun k => rep (k.val+1) a
  let prior (u : TraceCoverPrefix C (j+1)) : Fin m → Y := (u (Fin.last j)).val
  let W (i : Fin m) (y : Y) := (w i).mass y ^ (-(1/8 : ℝ))
  let D := (2 : ℝ)^(j+1)
  have hD : 0 < D := by unfold D; positivity
  let r (a : Ω) (i : Fin m) := (retainPartialTrace (fun i => lowWeightMenu (w i) (j+1)) (trace a) i).elim
    (0 : ℝ) (fun y => error (prior (pre a) i) y)
  have hr (a : Ω) (i : Fin m) : 0 ≤ r a i := by
    unfold r
    cases retainPartialTrace (fun i => lowWeightMenu (w i) (j+1)) (trace a) i with
    | none => exact le_rfl
    | some y => exact error_nonneg _ _
  have hcount : (Fintype.card (TraceCoverPrefix C (j+1)) : ℝ) ≤ Real.exp (3397386240*(v : ℝ)*((j : ℝ)+2)^5) := by
    have he := traceCoverPrefix_card_le C (j+1) (show 0 ≤ 3397386240*(v : ℝ) by positivity) hC
    have hj : ((j+1 : ℕ) : ℝ)+1 = (j : ℝ)+2 := by push_cast; ring
    rwa [hj] at he
  refine ⟨hcount, ?_⟩
  have hpoint (a : Ω) (i : Fin m) :
      (hit a i).elim (0 : ℝ) (fun y => if W i y ≤ D ∧ y ≠ prior (pre a) i then 1 else 0) ≤ r a i := by
    cases he : hit a i with
    | none => exact hr _ _
    | some y =>
      obtain ⟨hy, hp⟩ := hhit a i y he
      by_cases hW : W i y ≤ D
      · have hmenu : y ∈ lowWeightMenu (w i) (j+1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hW⟩
        simp only [Option.elim_some, hW, true_and, r, retainPartialTrace, hy, Option.bind_some, if_pos hmenu]
        by_cases h : y = prior (pre a) i <;> simp [error, h, eq_comm]
      · simpa only [he, Option.elim_some, hW, false_and, if_false] using hr a i
  have hcover (a : Ω) : (∑ i, (hit a i).elim (0 : ℝ) (fun y => if W i y ≤ D ∧ y ≠ prior (pre a) i then 1 else 0)) ≤
      (m : ℝ)*(1/2 : ℝ)^(j+1) :=
    (Finset.sum_le_sum (fun i _ => hpoint a i)).trans (hrep (j+1) a)
  have he := expected_conditionalHitConflict_le p pre hit W
    (fun i y => Real.rpow_nonneg ((w i).mass_nonneg y) _) D hD prior _ hcover
  refine he.trans_eq ?_
  have hpow : D⁻¹ = (1/2 : ℝ)^(j+1) := by unfold D; rw [← inv_pow, one_div]
  simp only [div_eq_mul_inv, hpow, W]
  ring

end LeanPapers.DirectSums.Risk
