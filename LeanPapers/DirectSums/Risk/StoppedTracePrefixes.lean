import LeanPapers.DirectSums.Risk.StoppedHitProcess
import LeanPapers.DirectSums.Risk.TraceCoverPrefixes

/-! The coordinatewise stopping process along the selected cover prefixes. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

variable {Ω I Y G : Type*} [Fintype Ω] [Fintype I] [Fintype Y]

def tracePrefixSelect {C : ℕ → Finset G} (rep : ∀ j, Ω → ↥(C j)) (j : ℕ) (a : Ω) : TraceCoverPrefix C j :=
  fun k => rep (k.val+1) a

def tracePrefixDrop {C : ℕ → Finset G} (j : ℕ) (u : TraceCoverPrefix C (j+1)) : TraceCoverPrefix C j :=
  fun k => u k.castSucc

def tracePrefixLaw (p : Law Ω) {C : ℕ → Finset G} (rep : ∀ j, Ω → ↥(C j)) (j : ℕ) (u : TraceCoverPrefix C j) : Law Ω :=
  p.condition (fun a => tracePrefixSelect rep j a = u)

def stoppedTraceState (p : Law Ω) {C : ℕ → Finset G} (rep : ∀ j, Ω → ↥(C j))
    (hit : Ω → I → Option Y) (baseline : Ω → I → ℝ) (hb : ∀ a i, 0 ≤ baseline a i) (uniform : I → Law Y) :
    (j : ℕ) → TraceCoverPrefix C j → I → StoppedHitState Y
  | 0, u, i =>
    let q := tracePrefixLaw p rep 0 u
    stoppedHitInitial (q.map (fun a => hit a i)) (q.expect (fun a => baseline a i))
      (q.expect_nonneg _ (fun a => hb a i)) (uniform i)
  | j+1, u, i =>
    let q := tracePrefixLaw p rep (j+1) u
    stoppedHitStep (q.map (fun a => hit a i)) (q.expect (fun a => baseline a i))
      (q.expect_nonneg _ (fun a => hb a i)) (uniform i)
      (stoppedTraceState p rep hit baseline hb uniform j (tracePrefixDrop j u) i)

omit [Fintype I] in
theorem stoppedTraceState_live (p : Law Ω) {C : ℕ → Finset G} (rep : ∀ j, Ω → ↥(C j))
    (hit : Ω → I → Option Y) (baseline : Ω → I → ℝ) (hb : ∀ a i, 0 ≤ baseline a i) (uniform : I → Law Y)
    (j : ℕ) (u : TraceCoverPrefix C j) (i : I)
    (hl : (stoppedTraceState p rep hit baseline hb uniform j u i).live = true) :
    ∃ hp : 0 < hitTotal ((tracePrefixLaw p rep j u).map (fun a => hit a i)),
      (stoppedTraceState p rep hit baseline hb uniform j u i).predict = normalizedHit _ hp := by
  cases j with
  | zero =>
    let q := tracePrefixLaw p rep 0 u
    exact stoppedHitInitial_live _ _ (q.expect_nonneg _ (fun a => hb a i)) _ hl
  | succ j =>
    let q := tracePrefixLaw p rep (j+1) u
    exact stoppedHitStep_live _ _ (q.expect_nonneg _ (fun a => hb a i)) _ _ hl

namespace Law

/-- Conditional averaging pulls out a factor determined by a visible prefix. -/
theorem expect_prefix_mul {P : Type*} [Fintype P] (p : Law Ω) (pre : Ω → P)
    (w : Ω → I → ℝ) (f : P → I → ℝ) :
    p.expect (fun a => ∑ i, w a i * f (pre a) i) =
      (p.map pre).expect (fun u => ∑ i, (p.condition (fun a => pre a = u)).expect (fun a => w a i) * f u i) := by
  conv_lhs => rw [← mix_condition_map p pre, expect_mix]
  let q (u : P) := p.condition (fun a => pre a = u)
  have h (u : P) (hu : 0 < (p.map pre).mass u) :
      (q u).expect (fun a => ∑ i, w a i * f (pre a) i) = ∑ i, (q u).expect (fun a => w a i) * f u i := by
    have hpre (a : Ω) (ha : 0 < (q u).mass a) : pre a = u :=
      p.condition_event_of_mass_pos _ (by rwa [eventMass_eq_sum]) a ha
    rw [expect_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm, ← expect_mul_left]
    exact le_antisymm
      ((q u).expect_mono_of_mass_pos (fun a ha => by rw [hpre a ha, mul_comm]))
      ((q u).expect_mono_of_mass_pos (fun a ha => by rw [hpre a ha, mul_comm]))
  exact le_antisymm ((p.map pre).expect_mono_of_mass_pos (fun u hu => (h u hu).le))
    ((p.map pre).expect_mono_of_mass_pos (fun u hu => (h u hu).ge))

end Law

/-- The stopped process has the predictable variance control of Step 4, aggregated
over the actual next-prefix choices and unconditioned paths. -/
theorem expected_stoppedTrace_variance_le (p : Law Ω) {C : ℕ → Finset G} (rep : ∀ j, Ω → ↥(C j))
    (hit : Ω → I → Option Y) (baseline : Ω → I → ℝ) (hb : ∀ a i, 0 ≤ baseline a i)
    (uniform : I → Law Y) (j : ℕ) :
    p.expect (fun a => ∑ i, baseline a i * (∑ y,
      ((stoppedTraceState p rep hit baseline hb uniform (j+1) (tracePrefixSelect rep (j+1) a) i).predict.mass y -
       (stoppedTraceState p rep hit baseline hb uniform j (tracePrefixSelect rep j a) i).predict.mass y)^2)) ≤
      8 * ((p.map (tracePrefixSelect rep j)).expect (fun u => ∑ i,
        Real.sqrt (conditionalHitConflict (tracePrefixLaw p rep j u) (fun a => hit a i)))) := by
  let new := tracePrefixSelect rep (j+1)
  let old := tracePrefixSelect rep j
  let c := tracePrefixLaw p rep j
  let c' := tracePrefixLaw p rep (j+1)
  let s := stoppedTraceState p rep hit baseline hb uniform
  let D (u : TraceCoverPrefix C (j+1)) (i : I) := ∑ y,
    ((s (j+1) u i).predict.mass y - (s j (tracePrefixDrop j u) i).predict.mass y)^2
  let v (u : TraceCoverPrefix C (j+1)) (i : I) := crossHitConflict
    ((c (tracePrefixDrop j u)).map (fun a => hit a i)) ((c' u).map (fun a => hit a i)) /
      hitTotal ((c (tracePrefixDrop j u)).map (fun a => hit a i))
  change p.expect (fun a => ∑ i, baseline a i * D (new a) i) ≤ _
  rw [Law.expect_prefix_mul p new baseline D]
  have hStep (u : TraceCoverPrefix C (j+1)) (i : I) :
      (c' u).expect (fun a => baseline a i) * D u i ≤ 8 * v u i := by
    exact stoppedHitStep_variance _ _ _ ((c' u).expect_nonneg _ (fun a => hb a i)) _ _
      (stoppedTraceState_live p rep hit baseline hb uniform j (tracePrefixDrop j u) i)
  have hsum := (p.map new).expect_mono (fun u => Finset.sum_le_sum (s := Finset.univ) (fun i _ => hStep u i))
  apply hsum.trans
  simp only [← Finset.mul_sum, Law.expect_mul_left]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Law.expect_map p new]
  exact expected_refined_crossConflict_le p old new (tracePrefixDrop j) (fun _ => rfl) hit

private theorem conditionalHitConflict_le_one (q : Law Ω) (hit : Ω → Option Y) :
    conditionalHitConflict q hit ≤ 1 := by
  let r := q.map hit
  have h₀ : 0 ≤ hitTotal r := hitTotal_nonneg _
  have h₁ : hitTotal r ≤ 1 := by
    rw [← r.sum_mass, Fintype.sum_option]
    exact le_add_of_nonneg_left (r.mass_nonneg none)
  unfold conditionalHitConflict
  change hitTotal r ^ 2 - (∑ y, r.mass (some y)^2) ≤ 1
  exact (sub_le_self _ (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).trans
    (by simpa only [one_pow] using pow_le_pow_left₀ h₀ h₁ 2)

/-- The actual low-weight prefixes yield dyadic decay of the stopped process's
expected predictable variance, with the comparator's weighted hits kept explicit. -/
theorem exists_lowWeightTrace_stopped_estimates {X : Type*} {H : Set (X → Y)} {v m : ℕ}
    (hv : 0 < v) (hH : natarajanAtMost H v) (hm : 0 < m)
    (x : Fin m → X) (w : Fin m → Law Y) (fallback : Y) (p : Law Ω)
    (trace hit : Ω → Fin m → Option Y)
    (htrace : ∀ a, ∃ h ∈ H, ∀ i y, trace a i = some y → h (x i) = y)
    (hhit : ∀ a i y, hit a i = some y → trace a i = some y ∧ 0 < (w i).mass y)
    (baseline : Ω → Fin m → ℝ) (hb : ∀ a i, 0 ≤ baseline a i) (uniform : Fin m → Law Y) :
    ∃ (C : ℕ → Finset (Fin m → Y)) (rep : ∀ j, Ω → ↥(C j)), ∀ j : ℕ,
      (Fintype.card (TraceCoverPrefix C j) : ℝ) ≤ Real.exp (3397386240*(v : ℝ)*((j : ℝ)+1)^5) ∧
      ((p.map (tracePrefixSelect rep j)).expect (fun u => ∑ i,
        conditionalHitConflict (tracePrefixLaw p rep j u) (fun a => hit a i))) ≤
        2*((m : ℝ) + p.expect (fun a => ∑ i, (hit a i).elim 0 (fun y => (w i).mass y ^ (-(1/8 : ℝ))))) * (1/2 : ℝ)^j ∧
      p.expect (fun a => ∑ i, baseline a i * (∑ y,
        ((stoppedTraceState p rep hit baseline hb uniform (j+1) (tracePrefixSelect rep (j+1) a) i).predict.mass y -
         (stoppedTraceState p rep hit baseline hb uniform j (tracePrefixSelect rep j a) i).predict.mass y)^2)) ≤
      8 * Real.sqrt (m : ℝ) * Real.sqrt
        (2*((m : ℝ) + p.expect (fun a => ∑ i, (hit a i).elim 0 (fun y => (w i).mass y ^ (-(1/8 : ℝ))))) * (1/2 : ℝ)^j) := by
  obtain ⟨C, rep, hC⟩ := exists_lowWeightTrace_prefixConflicts hv hH hm x w fallback p trace hit htrace hhit
  let W := p.expect (fun a => ∑ i, (hit a i).elim 0 (fun y => (w i).mass y ^ (-(1/8 : ℝ))))
  have hW : 0 ≤ W := p.expect_nonneg _ (fun a => Finset.sum_nonneg (fun i _ => by
    cases hit a i with
    | none => exact le_rfl
    | some y => exact Real.rpow_nonneg ((w i).mass_nonneg y) _))
  refine ⟨C, rep, fun j => ?_⟩
  have hcard : (Fintype.card (TraceCoverPrefix C j) : ℝ) ≤ Real.exp (3397386240*(v : ℝ)*((j : ℝ)+1)^5) := by
    cases j with
    | zero =>
      have he : Fintype.card (TraceCoverPrefix C 0) = 1 := Fintype.card_eq_one_iff.mpr ⟨fun k => k.elim0, fun f => funext fun k => k.elim0⟩
      rw [he, Nat.cast_one]
      exact Real.one_le_exp (by positivity)
    | succ j =>
      have he := (hC j).1
      have hj : (((j+1 : ℕ) : ℝ)+1) = (j : ℝ)+2 := by push_cast; ring
      rwa [hj]
  have hconf : ((p.map (tracePrefixSelect rep j)).expect (fun u => ∑ i,
      conditionalHitConflict (tracePrefixLaw p rep j u) (fun a => hit a i))) ≤
      2*((m : ℝ)+W)*(1/2 : ℝ)^j := by
    cases j with
    | zero =>
      have he := (p.map (tracePrefixSelect rep 0)).expect_mono (fun u =>
        Finset.sum_le_sum (s := Finset.univ) (fun i _ => conditionalHitConflict_le_one (tracePrefixLaw p rep 0 u) (fun a => hit a i)))
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Law.expect_const] at he
      exact he.trans (by norm_num; linarith [show 0 ≤ (m : ℝ) by positivity])
    | succ j => exact (hC j).2
  refine ⟨hcard, hconf, (expected_stoppedTrace_variance_le p rep hit baseline hb uniform j).trans ?_⟩
  have hs := (p.map (tracePrefixSelect rep j)).expect_sum_sqrt_le
    (fun u i => conditionalHitConflict (tracePrefixLaw p rep j u) (fun a => hit a i))
    (fun u i => conditionalHitConflict_nonneg _ (fun a => hit a i))
  simp only [Fintype.card_fin] at hs
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hconf) (Real.sqrt_nonneg _))) (by norm_num)

theorem exists_lowWeightTrace_stopped_variance {X : Type*} {H : Set (X → Y)} {v m : ℕ}
    (hv : 0 < v) (hH : natarajanAtMost H v) (hm : 0 < m)
    (x : Fin m → X) (w : Fin m → Law Y) (fallback : Y) (p : Law Ω)
    (trace hit : Ω → Fin m → Option Y)
    (htrace : ∀ a, ∃ h ∈ H, ∀ i y, trace a i = some y → h (x i) = y)
    (hhit : ∀ a i y, hit a i = some y → trace a i = some y ∧ 0 < (w i).mass y)
    (baseline : Ω → Fin m → ℝ) (hb : ∀ a i, 0 ≤ baseline a i) (uniform : Fin m → Law Y) :
    ∃ (C : ℕ → Finset (Fin m → Y)) (rep : ∀ j, Ω → ↥(C j)), ∀ j : ℕ,
      (Fintype.card (TraceCoverPrefix C j) : ℝ) ≤ Real.exp (3397386240*(v : ℝ)*((j : ℝ)+1)^5) ∧
      p.expect (fun a => ∑ i, baseline a i * (∑ y,
        ((stoppedTraceState p rep hit baseline hb uniform (j+1) (tracePrefixSelect rep (j+1) a) i).predict.mass y -
         (stoppedTraceState p rep hit baseline hb uniform j (tracePrefixSelect rep j a) i).predict.mass y)^2)) ≤
      8 * Real.sqrt (m : ℝ) * Real.sqrt
        (2*((m : ℝ) + p.expect (fun a => ∑ i, (hit a i).elim 0 (fun y => (w i).mass y ^ (-(1/8 : ℝ))))) * (1/2 : ℝ)^j) := by
  obtain ⟨C, rep, h⟩ := exists_lowWeightTrace_stopped_estimates hv hH hm x w fallback p trace hit htrace hhit baseline hb uniform
  exact ⟨C, rep, fun j => ⟨(h j).1, (h j).2.2⟩⟩

end LeanPapers.DirectSums.Risk
