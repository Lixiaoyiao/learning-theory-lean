import LeanPapers.DirectSums.Risk.AgnosticLower
import LeanPapers.DirectSums.Risk.Amplification
import LeanPapers.DirectSums.Risk.RealizableLower

/-! The combined log-free lower bound and singleton case for finite agnostic risk. -/

open Set

noncomputable section

namespace LeanPapers.DirectSums.Risk

private theorem natarajan_one_of_ne {X Y : Type*} {H : Set (X → Y)} {f g : X → Y}
    (hf : f ∈ H) (hg : g ∈ H) (hne : f ≠ g) : ∃ x : Fin 1 → X, NatarajanShatters H x := by
  have hdiff : ∃ x, f x ≠ g x := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨x, hx⟩ := hdiff
  let labels (_ : Fin 1) : Bool → Y := fun b => if b then g x else f x
  refine ⟨fun _ => x, labels, fun _ => by simpa [labels] using hx, ?_⟩
  intro b
  cases hb : b 0 with
  | false => exact ⟨f, hf, fun i => by have hi : i = 0 := Subsingleton.elim _ _; simp [labels, hi, hb]⟩
  | true => exact ⟨g, hg, fun i => by have hi : i = 0 := Subsingleton.elim _ _; simp [labels, hi, hb]⟩

/-- Every pair of distinct concepts forces a square-root agnostic lower rate. -/
theorem agnosticRisk_lower_of_ne {X Y : Type*} [Fintype X] [Fintype Y]
    {H : Set (X → Y)} {f g : X → Y} (hf : f ∈ H) (hg : g ∈ H) (hne : f ≠ g) (n : ℕ) :
    1 / Real.sqrt ((n : ℝ) + 1) / 16 ≤ agnosticRisk H n := by
  obtain ⟨x, lab, hdiff, hreal⟩ := natarajan_one_of_ne hf hg hne
  have h := agnosticRisk_lower_of_binary_shattering (n := n) (d := 1) (by decide) x lab hdiff hreal
  have hpos : 0 < (n : ℝ) + 1 := by positivity
  have hone : Real.sqrt (1 / ((n : ℝ) + 1)) ≤ 1 := by
    apply Real.sqrt_le_one.mpr
    exact (div_le_one₀ hpos).mpr (by linarith [show 0 ≤ (n : ℝ) by positivity])
  rw [Nat.cast_one, min_eq_right hone, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one] at h
  exact h

private theorem ds_lower_for_pad {X Y : Type*} [Fintype X] [Fintype Y]
    {H : Set (X → Y)} {m n : ℕ} (hm : 0 < m) (h : DS.HasDim H 1 (m + 1)) :
    (m : ℝ) / (8 * (max m n : ℕ)) ≤ distributionFreeRealizableRisk H n := by
  obtain ⟨x₀, y₀, x, C, hC, hr⟩ := h.pin
  let point (q : Option (Fin m)) : X := q.elim x₀ x
  exact distributionFreeRealizableRisk_anchored_cube_lower hC hm point y₀ (by
    intro a ha
    obtain ⟨f, ⟨hf, hanchor⟩, haxis⟩ := hr a ha
    exact ⟨f, hf, hanchor, fun i => (haxis i).symm⟩)

private theorem ds_div_n_or_sqrt {n d v : ℕ} (hn : 0 < n) (hd : d ≤ 1) (hv : 0 < v) :
    (d : ℝ) / (n : ℝ) ≤ Real.sqrt ((v : ℝ) / (n : ℝ)) := by
  have hn₀ : 0 < (n : ℝ) := by positivity
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hv₁ : 1 ≤ (v : ℝ) := by exact_mod_cast hv
  have hd₁ : (d : ℝ) ≤ 1 := by exact_mod_cast hd
  have h1 : 1 / (n : ℝ) ≤ 1 := (div_le_one₀ hn₀).mpr hn₁
  have h0 : 0 ≤ 1 / (n : ℝ) := by positivity
  have hsq : (1 / (n : ℝ)) ^ 2 ≤ 1 / (n : ℝ) := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  have hroot : 1 / (n : ℝ) ≤ Real.sqrt ((v : ℝ) / (n : ℝ)) := by
    apply (Real.le_sqrt h0 (by positivity)).2
    exact hsq.trans (div_le_div_of_nonneg_right hv₁ hn₀.le)
  exact (div_le_div_of_nonneg_right hd₁ hn₀.le).trans hroot

private theorem min_trunc_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min 1 (a + b) ≤ min 1 a + min 1 b := by
  by_cases h₁ : a ≤ 1 <;> by_cases h₂ : b ≤ 1
  · rw [min_eq_right h₁, min_eq_right h₂]
    exact min_le_right _ _
  · rw [min_eq_right h₁, min_eq_left (le_of_not_ge h₂)]
    exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_left (le_of_not_ge h₁), min_eq_right h₂]
    exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_left (le_of_not_ge h₁), min_eq_left (le_of_not_ge h₂)]
    exact (min_le_left _ _).trans (by norm_num)

/-- The log-free minimax lower bound in Appendix B, with its two dimension terms,
for every non-singleton finite discrete class. -/
theorem agnosticRisk_logFree_lower {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    {H : Set (X → Y)} {d v n : ℕ} (hD : DS.Exact H 1 d) (hN : HasNatarajanDim H v)
    {f g : X → Y} (hf : f ∈ H) (hg : g ∈ H) (hne : f ≠ g) (hn : 0 < n) :
    (1 / 64 : ℝ) * agnosticEnvelope (n : ℝ) (d : ℝ) (v : ℝ) ≤ agnosticRisk H n := by
  have hn₀ : 0 < (n : ℝ) := by positivity
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hv : 0 < v := by
    obtain ⟨x, hx⟩ := natarajan_one_of_ne hf hg hne
    exact hN.2 1 x hx
  have hs0 := agnosticRisk_lower_of_natarajan (n := n) hv hN
  have harg : (v : ℝ) / (n : ℝ) ≤ 4 * ((v : ℝ) / ((n : ℝ) + 1)) := by
    have hn' : (n : ℝ) + 1 ≤ 4 * (n : ℝ) := by linarith
    have hle := mul_le_mul_of_nonneg_left hn' (show 0 ≤ (v : ℝ) by positivity)
    rw [← mul_div_assoc, div_le_div_iff₀ hn₀ (by positivity)]
    nlinarith
  have hs : Real.sqrt ((v : ℝ) / (n : ℝ)) ≤ 2 * Real.sqrt ((v : ℝ) / ((n : ℝ) + 1)) := by
    have h := Real.sqrt_le_sqrt harg
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4] at h
    exact h
  have hS : (1 / 32 : ℝ) * min 1 (Real.sqrt ((v : ℝ) / (n : ℝ))) ≤ agnosticRisk H n := by
    have hmin : min 1 (Real.sqrt ((v : ℝ) / (n : ℝ))) ≤
        2 * min 1 (Real.sqrt ((v : ℝ) / ((n : ℝ) + 1))) := by
      by_cases ht : Real.sqrt ((v : ℝ) / ((n : ℝ) + 1)) ≤ 1
      · rw [min_eq_right ht]
        exact (min_le_right _ _).trans hs
      · rw [min_eq_left (le_of_not_ge ht), mul_one]
        exact (min_le_left _ _).trans (by norm_num)
    linarith
  have hL : (1 / 32 : ℝ) * min 1 ((d : ℝ) / (n : ℝ)) ≤ agnosticRisk H n := by
    by_cases hd : 2 ≤ d
    · let m := d - 1
      have hm : 0 < m := by dsimp [m]; omega
      have hd' : m + 1 = d := by dsimp [m]; omega
      have hh : DS.HasDim H 1 (m + 1) := by rw [hd']; exact hD.1
      have hR := (ds_lower_for_pad (n := n) hm hh).trans
        (distributionFreeRealizableRisk_le_agnosticRisk ⟨f, hf⟩ n)
      have hmD : (d : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (show d ≤ 2 * m by omega)
      by_cases hmn : m ≤ n
      · rw [max_eq_right hmn] at hR
        have h := (min_le_right (1 : ℝ) ((d : ℝ) / (n : ℝ))).trans
          (div_le_div_of_nonneg_right hmD hn₀.le)
        have hm0 : 0 ≤ (m : ℝ) / (n : ℝ) := by positivity
        rw [mul_div_assoc] at h
        have he : (m : ℝ) / (8 * (n : ℝ)) = (1 / 8 : ℝ) * ((m : ℝ) / (n : ℝ)) := by ring
        rw [he] at hR
        linarith
      · have hm0 : 0 < (m : ℝ) := by positivity
        rw [max_eq_left (le_of_not_ge hmn)] at hR
        have he : (m : ℝ) / (8 * (m : ℝ)) = 1 / 8 := by field_simp
        rw [he] at hR
        linarith [min_le_left (1 : ℝ) ((d : ℝ) / (n : ℝ))]
    · have hds := min_le_min_left (1 : ℝ) (ds_div_n_or_sqrt hn (show d ≤ 1 by omega) hv)
      linarith
  unfold agnosticEnvelope
  have hcombine := min_trunc_add ((d : ℝ) / (n : ℝ)) (Real.sqrt ((v : ℝ) / (n : ℝ)))
    (by positivity) (Real.sqrt_nonneg _)
  linarith

/-- A learner that always predicts the sole concept attains zero agnostic excess. -/
theorem agnosticRisk_singleton_eq_zero {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    (f : X → Y) (n : ℕ) : agnosticRisk ({f} : Set (X → Y)) n = 0 := by
  unfold agnosticRisk
  let B := {v : ℝ | ∃ A : Learner X Y n, ∀ p : Law (X × Y), agnosticExcess {f} p A ≤ v}
  have hz : 0 ∈ B := by
    refine ⟨fun _ => f, ?_⟩
    intro p
    simp [agnosticExcess, expectedLoss]
  have hnonneg (v : ℝ) (hv : v ∈ B) : 0 ≤ v := by
    obtain ⟨A, hA⟩ := hv
    let p : Law X := Law.point (Classical.choice ‹Nonempty X›)
    have h := hA (graphLaw p f)
    rw [agnosticExcess, populationLoss_inf_graphLaw (Set.mem_singleton f) p, sub_zero] at h
    exact ((Law.pi (fun _ : Fin n => graphLaw p f)).expect_nonneg _ (fun _ =>
      (graphLaw p f).expect_nonneg _ fun _ => error_nonneg _ _)).trans h
  exact le_antisymm (csInf_le ⟨0, hnonneg⟩ hz) (le_csInf ⟨0, hz⟩ hnonneg)

end LeanPapers.DirectSums.Risk
