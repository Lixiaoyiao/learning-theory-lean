import LeanPapers.DirectSums.Risk.PoolGameRate
import LeanPapers.DirectSums.Risk.AgnosticRate

/-! The finite deterministic learner with the paper's log-free dimension bound. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

def finiteMenuMomentConstant : ℝ :=
  (1/2 : ℝ) ^ (-(1/8 : ℝ)) +
    5*(1/4/64 : ℝ) ^ (-(1/8 : ℝ))/(1-((1/8 : ℝ) ^ (-(1/8 : ℝ))*(1/2)))

variable {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]

/-- The exact scheduled learner combines the concrete menu sampler, the optimal
forward game, independent test insertion, and deterministic reserve rounding. -/
theorem exists_deterministic_logFreeScheduled {H : Set (X → Y)}
    (hH : H.Nonempty) {d v n : ℕ} (hd : 0 < d) (hD : DS.AtMost H 1 d) (hN : natarajanAtMost H v)
    (hv : 0 < v) (hvn : v < n+1) (J reserve : ℕ) (default : Y) :
    ∃ B : Learner X Y ((reserve + 1) + (menuScheduleSize d J + n)), ∀ p : Law (X × Y),
      agnosticExcess H p B ≤ (poolGameRegretConstant + finiteMenuMomentConstant)*Real.sqrt ((v : ℝ)/((n : ℝ)+1)) +
        5*(1/2 : ℝ)^J + 2/((reserve : ℝ)+1) := by
  let m := (n : ℝ)+1
  let γ := Real.sqrt ((v : ℝ)/m)
  let ρ := Real.sqrt ((v : ℝ)*m)*poolGameRegretConstant
  obtain ⟨B,hB⟩ := exists_deterministic_scheduledMenu_of_gameValue_le hH hd hD J reserve default
    (γ := γ) (ρ := ρ) (Real.sqrt_nonneg _) (fun L xs => by
      simpa only [γ, ρ, m, Nat.cast_add, Nat.cast_one] using
        poolComparatorGame_value_le_sqrt hH hN hv hvn (weightedStageMenu default L.val) default
          (fun x => lt_of_lt_of_le (by norm_num) (half_le_weightedStageMenu_default default L.val x)) xs)
  refine ⟨B,fun p => (hB p).trans_eq ?_⟩
  have hm : 0 < m := by unfold m; positivity
  have hs : γ*m = Real.sqrt ((v : ℝ)*m) := by
    calc
      _ = γ*Real.sqrt (m^2) := by rw [Real.sqrt_sq hm.le]
      _ = _ := by unfold γ; rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
  change ρ/m + 5*(1/2 : ℝ)^J + γ*finiteMenuMomentConstant + 2/((reserve : ℝ)+1) = _
  have hρ : ρ/m = γ*poolGameRegretConstant := by
    apply (div_eq_iff hm.ne').mpr
    rw [mul_right_comm, hs]
  rw [hρ]
  change _ = (poolGameRegretConstant + finiteMenuMomentConstant)*γ + 5*(1/2 : ℝ)^J + 2/((reserve : ℝ)+1)
  ring

omit [Nonempty Y] in
private theorem agnosticExcess_le_one {H : Set (X → Y)} (hH : H.Nonempty) {n : ℕ}
    (p : Law (X × Y)) (A : Learner X Y n) : agnosticExcess H p A ≤ 1 := by
  have hzero : 0 ≤ sInf (populationLoss p '' H) := le_csInf (hH.image _) (by
    rintro _ ⟨f, _, rfl⟩
    exact p.expect_nonneg _ (fun z => error_nonneg (f z.1) z.2))
  have hOne : expectedLoss p A ≤ 1 := (Law.pi _).expect_le_one _ (fun s => p.expect_le_one _ (fun z => error_le_one (A s z.1) z.2))
  unfold agnosticExcess
  linarith

omit [Nonempty Y] in
private theorem agnosticExcess_ignore_extra {H : Set (X → Y)} {n N : ℕ} (hn : n ≤ N)
    (p : Law (X × Y)) (A : Learner X Y n) :
    agnosticExcess H p (fun s => A (s ∘ Fin.castLEEmb hn)) = agnosticExcess H p A := by
  unfold agnosticExcess expectedLoss
  exact congrArg (fun x => x - sInf (populationLoss p '' H))
    (Law.expect_pi_embedding (fun _ : Fin N => p) (Fin.castLEEmb hn) (fun s => populationLoss p (A s)))

def finiteAgnosticUpperConstant : ℝ := 491532 + 3*|poolGameRegretConstant+finiteMenuMomentConstant| + 4

/-- A single deterministic learner achieves the dimension envelope on every finite iid law. -/
theorem exists_deterministic_logFree_agnosticUpper {H : Set (X → Y)} (hH : H.Nonempty) {d v N : ℕ}
    (hd : 0 < d) (hD : DS.AtMost H 1 d) (hN : natarajanAtMost H v) (hv : 0 < v) (hN₀ : 0 < N) :
    ∃ A : Learner X Y N, ∀ p : Law (X × Y), agnosticExcess H p A ≤
      finiteAgnosticUpperConstant * agnosticEnvelope (N : ℝ) (d : ℝ) (v : ℝ) := by
  let t := (N-1)/3
  let m := (t : ℝ)+1
  let γ := Real.sqrt ((v : ℝ)/m)
  let D := (d : ℝ)/(N : ℝ)
  let S := Real.sqrt ((v : ℝ)/(N : ℝ))
  let K := finiteAgnosticUpperConstant
  let C := |poolGameRegretConstant+finiteMenuMomentConstant|
  have hK : 4 ≤ K := by unfold K finiteAgnosticUpperConstant; linarith [abs_nonneg (poolGameRegretConstant+finiteMenuMomentConstant)]
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN₀
  have hv' : 1 ≤ (v : ℝ) := by exact_mod_cast hv
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hm : 0 < m := by unfold m; positivity
  have hD₀ : 0 ≤ D := by unfold D; positivity
  have hS₀ : 0 ≤ S := Real.sqrt_nonneg _
  have htrivial (hsmall : (1/4 : ℝ) ≤ S) :
      ∃ A : Learner X Y N, ∀ p : Law (X × Y), agnosticExcess H p A ≤ K * min 1 (D+S) := by
    obtain ⟨f, hf⟩ := hH
    refine ⟨fun _ => f, fun p => (agnosticExcess_le_one ⟨f,hf⟩ p _).trans ?_⟩
    have hmin : (1/4 : ℝ) ≤ min 1 (D+S) := le_min (by norm_num) (by linarith)
    exact (show (1 : ℝ) = 4*(1/4 : ℝ) by norm_num).le.trans
      (mul_le_mul hK hmin (by norm_num) (by linarith))
  change ∃ A : Learner X Y N, ∀ p : Law (X × Y), agnosticExcess H p A ≤ K * min 1 (D+S)
  by_cases ht : 0 < t
  · have hbudget : N ≤ 6*t := by unfold t at ht ⊢; omega
    have hbudget' : (N : ℝ) ≤ 6*(t : ℝ) := by exact_mod_cast hbudget
    have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
    by_cases hvn : v < t + 1
    · obtain ⟨J,hJ,hMax⟩ := exists_menuSchedule_le_budget hd t
      let y₀ := Classical.choice ‹Nonempty Y›
      obtain ⟨B,hB⟩ := exists_deterministic_logFreeScheduled hH hd hD hN hv hvn J t y₀
      have hsplit : (t+1)+(menuScheduleSize d J+t) ≤ N := by unfold t at hJ ⊢; omega
      refine ⟨fun s => B (s ∘ Fin.castLEEmb hsplit), fun p => ?_⟩
      rw [agnosticExcess_ignore_extra hsplit p B]
      have hO := menuSchedule_omission_le_of_budget hd ht hMax
      have hO' : 5*(1/2 : ℝ)^J ≤ 491520*D := by
        apply hO.trans
        unfold menuCandidateSize D
        push_cast
        rw [← mul_div_assoc, div_le_div_iff₀ ht' hN']
        nlinarith only [mul_le_mul_of_nonneg_left hbudget' (show 0 ≤ (d : ℝ) by positivity)]
      have hG : γ ≤ 3*S := by
        have harg : (v : ℝ)/m ≤ 9*((v : ℝ)/(N : ℝ)) := by
          rw [← mul_div_assoc, div_le_div_iff₀ hm hN']
          have hle : (N : ℝ) ≤ 9*m := by unfold m; linarith
          nlinarith only [mul_le_mul_of_nonneg_left hle (show 0 ≤ (v : ℝ) by positivity)]
        have he := Real.sqrt_le_sqrt harg
        rw [Real.sqrt_mul (by norm_num : 0 ≤ (9 : ℝ)), show Real.sqrt 9 = 3 by
          rw [show (9 : ℝ)=3^2 by norm_num, Real.sqrt_sq (by norm_num)]] at he
        exact he
      have hR : 2/m ≤ 12*D := by
        unfold D
        rw [← mul_div_assoc, div_le_div_iff₀ hm hN']
        have hl : (N : ℝ) ≤ 6*m := by unfold m; linarith
        nlinarith only [hl, mul_le_mul_of_nonneg_right hd' hm.le]
      have hB' : agnosticExcess H p B ≤ (poolGameRegretConstant+finiteMenuMomentConstant)*γ+5*(1/2 : ℝ)^J+2/m := hB p
      have hCG : (poolGameRegretConstant+finiteMenuMomentConstant)*γ ≤ C*(3*S) :=
        mul_le_mul (le_abs_self _) hG (Real.sqrt_nonneg _) (abs_nonneg _)
      by_cases hS : D+S ≤ 1
      · rw [min_eq_right hS]
        have hKD : 491532*D ≤ K*D := mul_le_mul_of_nonneg_right
          (by unfold K finiteAgnosticUpperConstant; linarith [abs_nonneg (poolGameRegretConstant+finiteMenuMomentConstant)]) hD₀
        have hKS : C*(3*S) ≤ K*S := by
          rw [← mul_assoc, mul_comm C 3]
          apply mul_le_mul_of_nonneg_right _ hS₀
          unfold K finiteAgnosticUpperConstant C
          linarith
        linarith only [hB', hO', hR, hCG, hKD, hKS]
      · rw [min_eq_left (le_of_not_ge hS), mul_one]
        exact (agnosticExcess_le_one hH p B).trans (by linarith)
    · apply htrivial
      apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
      apply (le_div_iff₀ hN').mpr
      have hle : (t : ℝ)+1 ≤ v := by exact_mod_cast (le_of_not_gt hvn)
      linarith
  · apply htrivial
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    apply (le_div_iff₀ hN').mpr
    have hsmall : N ≤ 3 := by unfold t at ht; omega
    have hsmall' : (N : ℝ) ≤ 3 := by exact_mod_cast hsmall
    linarith

/-- The resulting upper half of Theorem 3.2 for finite discrete domains and labels. -/
theorem agnosticRisk_logFree_upper [Nonempty X] {H : Set (X → Y)} (hH : H.Nonempty) {d v N : ℕ}
    (hd : 0 < d) (hD : DS.AtMost H 1 d) (hN : natarajanAtMost H v) (hv : 0 < v) (hN₀ : 0 < N) :
    agnosticRisk H N ≤ finiteAgnosticUpperConstant * agnosticEnvelope (N : ℝ) (d : ℝ) (v : ℝ) := by
  obtain ⟨A,hA⟩ := exists_deterministic_logFree_agnosticUpper hH hd hD hN hv hN₀
  obtain ⟨f,hf⟩ := hH
  unfold agnosticRisk
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro c ⟨B,hB⟩
    let x := Law.point (Classical.choice ‹Nonempty X›)
    have he := hB (graphLaw x f)
    rw [agnosticExcess, populationLoss_inf_graphLaw hf x, sub_zero] at he
    exact ((Law.pi _).expect_nonneg _ (fun s => (graphLaw x f).expect_nonneg _ (fun z => error_nonneg _ _))).trans he
  · exact ⟨A,hA⟩

omit [Fintype X] [Fintype Y] [Nonempty Y] in
/-- Two distinct hypotheses give both ordinary DS and Natarajan one-point witnesses. -/
theorem singlePoint_witnesses_of_ne {H : Set (X → Y)} {f g : X → Y} (hf : f ∈ H) (hg : g ∈ H)
    (hne : f ≠ g) : DS.HasDim H 1 1 ∧ ∃ x : Fin 1 → X, NatarajanShatters H x := by
  have hx : ∃ x, f x ≠ g x := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨x,hx⟩ := hx
  refine ⟨?_, ⟨fun _ => x, ?_⟩⟩
  · let point : Fin 1 ↪ X := ⟨fun _ => x, fun _ _ _ => Subsingleton.elim _ _⟩
    let row (j : Fin 2) (_ : Fin 1) := if j = 0 then f x else g x
    let rows := Finset.univ.image row
    have hr (j : Fin 2) : row j ∈ rows := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    have hi : Function.Injective row := by
      intro a b he
      have hh := congrFun he 0
      fin_cases a <;> fin_cases b <;> simp_all [row]
    refine ⟨point, rows, ⟨⟨row 0,hr 0⟩, fun _ _ i =>
      ⟨row, hi, fun j => ⟨hr j, fun k hk => (hk (Subsingleton.elim k i)).elim⟩⟩⟩, ?_⟩
    intro a ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    by_cases hj : j = 0
    · exact ⟨f,hf,fun _ => if_pos hj⟩
    · exact ⟨g,hg,fun _ => if_neg hj⟩
  · let lab (_ : Fin 1) (b : Bool) := if b then g x else f x
    refine ⟨lab, fun i => by simpa [lab] using hx, fun b => ?_⟩
    cases hb : b 0 with
    | false => exact ⟨f,hf,fun i => by rw [Subsingleton.elim i 0]; simp [lab,hb]⟩
    | true => exact ⟨g,hg,fun i => by rw [Subsingleton.elim i 0]; simp [lab,hb]⟩

omit [Nonempty Y] in
/-- The finite discrete form of Theorem 3.2, with both dimension terms and uniform constants. -/
theorem agnosticRisk_logFree_two_sided [Nonempty X] {H : Set (X → Y)} {d v N : ℕ}
    (hD : DS.Exact H 1 d) (hN : HasNatarajanDim H v) {f g : X → Y}
    (hf : f ∈ H) (hg : g ∈ H) (hne : f ≠ g) (hN₀ : 0 < N) :
    (1/64 : ℝ)*agnosticEnvelope (N : ℝ) (d : ℝ) (v : ℝ) ≤ agnosticRisk H N ∧
      agnosticRisk H N ≤ finiteAgnosticUpperConstant*agnosticEnvelope (N : ℝ) (d : ℝ) (v : ℝ) := by
  letI : Nonempty Y := ⟨f (Classical.choice ‹Nonempty X›)⟩
  obtain ⟨hds,x,hnat⟩ := singlePoint_witnesses_of_ne hf hg hne
  have hd : 0 < d := hD.2 1 hds
  have hv : 0 < v := hN.2 1 x hnat
  exact ⟨agnosticRisk_logFree_lower hD hN hf hg hne hN₀, agnosticRisk_logFree_upper ⟨f,hf⟩ hd hD.2 hN.2 hv hN₀⟩

omit [Nonempty Y] in
/-- A nonempty class with a zero bound on either dimension is a singleton and has zero risk. -/
theorem agnosticRisk_eq_zero_of_dimension_zero [Nonempty X] {H : Set (X → Y)} (hH : H.Nonempty)
    (hz : DS.AtMost H 1 0 ∨ natarajanAtMost H 0) (N : ℕ) : agnosticRisk H N = 0 := by
  obtain ⟨f,hf⟩ := hH
  have hsingle : H = {f} := by
    ext g
    refine ⟨fun hg => Set.mem_singleton_iff.mpr ?_, fun hg => (Set.mem_singleton_iff.mp hg).symm ▸ hf⟩
    by_contra hfg
    obtain ⟨hds,x,hnat⟩ := singlePoint_witnesses_of_ne hg hf hfg
    rcases hz with hD | hN
    · exact Nat.not_succ_le_zero _ (hD 1 hds)
    · exact Nat.not_succ_le_zero _ (hN 1 x hnat)
  rw [hsingle, agnosticRisk_singleton_eq_zero]

end LeanPapers.DirectSums.Risk
