import LeanPapers.LowRankCuts.AdaptiveTableFiber
import LeanPapers.LowRankCuts.RandomTableDNF

/-! Generalization on a random truth table conditional on an adaptive record. -/

namespace LeanPapers.LowRankCuts.AdaptiveTable

open scoped BigOperators Classical
noncomputable section

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The contribution from revealed entries to the uniform-input correlation. -/
def observedCorrelation (table : Cube Ω) (S : Finset Ω) (h : Ω → ℝ) : ℝ :=
  (Fintype.card Ω:ℝ)⁻¹ * ∑ x ∈ S, tableLabel table x*h x

theorem correlation_complete_sum (table : Cube Ω) (S : Finset Ω)
    (h : Ω → ℝ) (fresh : Cube {x : Ω // x ∉ S}) :
    correlation (tableLabel (complete table S fresh)) h =
      observedCorrelation table S h +
        (Fintype.card Ω:ℝ)⁻¹ * ∑ x : {x : Ω // x ∉ S}, tableLabel fresh x*h x.val := by
  let f (x : Ω) := tableLabel (complete table S fresh) x*h x
  have hs : (∑ x, f x) = (∑ x ∈ S, tableLabel table x*h x) +
      ∑ x : {x : Ω // x ∉ S}, tableLabel fresh x*h x.val := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun x => x ∈ S) f]
    congr 1
    · rw [← Finset.sum_subtype S (fun _ => Iff.rfl) f]
      apply Finset.sum_congr rfl
      intro x hx
      unfold f tableLabel complete
      rw [dif_pos hx]
    · apply Finset.sum_congr rfl
      intro x _
      unfold f tableLabel complete
      rw [dif_neg x.property]
  change (Fintype.card Ω:ℝ)⁻¹*(∑ x,f x) = _
  rw [hs,mul_add]
  rfl

omit [DecidableEq Ω] in
theorem observedCorrelation_abs_le (table : Cube Ω) (S : Finset Ω) {h : Ω → ℝ}
    (hh : IsBounded h) : |observedCorrelation table S h| ≤ (S.card:ℝ)/(Fintype.card Ω:ℝ) := by
  have hN : 0 ≤ (Fintype.card Ω:ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  unfold observedCorrelation
  rw [abs_mul,abs_of_nonneg hN]
  calc
    _ ≤ (Fintype.card Ω:ℝ)⁻¹ * ∑ x ∈ S, |tableLabel table x*h x| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hN
    _ ≤ (Fintype.card Ω:ℝ)⁻¹ * ∑ _x ∈ S, (1:ℝ) := by
      apply mul_le_mul_of_nonneg_left _ hN
      apply Finset.sum_le_sum
      intro x _
      have hb : |tableLabel table x| = 1 := by
        unfold tableLabel bitValue
        split <;> norm_num
      rw [abs_mul,hb,one_mul]
      exact hh x
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,mul_one,div_eq_mul_inv,mul_comm]

theorem correlation_complete_scale (table : Cube Ω) (S : Finset Ω) (h : Ω → ℝ)
    [Nonempty {x : Ω // x ∉ S}] (fresh : Cube {x : Ω // x ∉ S}) :
    correlation (tableLabel (complete table S fresh)) h =
      observedCorrelation table S h + ((Fintype.card {x : Ω // x ∉ S}:ℝ)/(Fintype.card Ω:ℝ)) *
        correlation (tableLabel fresh) (fun x => h x.val) := by
  let k := (Fintype.card {x : Ω // x ∉ S}:ℝ)
  have hk : k ≠ 0 := by dsimp [k]; exact_mod_cast Fintype.card_ne_zero
  rw [correlation_complete_sum]
  congr 1
  change _ = (k/(Fintype.card Ω:ℝ)) * (k⁻¹*∑ x : {x : Ω // x ∉ S}, tableLabel fresh x*h x.val)
  rw [div_eq_mul_inv,mul_comm k,mul_assoc,←mul_assoc k,mul_inv_cancel₀ hk,one_mul]

variable [Nonempty Ω]

/-- On a compatible completion of the table, the revealed contribution is
bounded by its fraction of the domain. The unseen contribution has the
sharper scaled subgaussian tail, and is identically zero when none remain. -/
theorem complete_corr_abs_tail (table : Cube Ω) (S : Finset Ω) {h : Ω → ℝ}
    (hh : IsBounded h) {ν : ℝ} (hν : 0 < ν) :
    eventMass (fun fresh : Cube {x : Ω // x ∉ S} =>
      (S.card:ℝ)/(Fintype.card Ω:ℝ)+ν <
        |correlation (tableLabel (complete table S fresh)) h|) ≤
      if Fintype.card {x : Ω // x ∉ S} = 0 then 0 else
        2*Real.exp (-(Fintype.card Ω:ℝ)^2*ν^2/(2*(Fintype.card {x : Ω // x ∉ S}:ℝ))) := by
  let X := {x : Ω // x ∉ S}
  let N := (Fintype.card Ω:ℝ)
  let k := (Fintype.card X:ℝ)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  rcases isEmpty_or_nonempty X with he | hne
  · have hk : Fintype.card X = 0 := Fintype.card_eq_zero
    have hbad (fresh : Cube X) : ¬ ((S.card:ℝ)/N+ν <
        |correlation (tableLabel (complete table S fresh)) h|) := by
      rw [correlation_complete_sum]
      change ¬ ((S.card:ℝ)/N+ν < |observedCorrelation table S h +
        N⁻¹*(∑ x : X, tableLabel fresh x * h x.val)|)
      simp only [Finset.univ_eq_empty,Finset.sum_empty,mul_zero,add_zero]
      have hb := observedCorrelation_abs_le table S hh
      change |observedCorrelation table S h| ≤ (S.card:ℝ)/N at hb
      linarith only [hb,hν]
    let P (fresh : Cube X) :=
      (S.card:ℝ)/N+ν < |correlation (tableLabel (complete table S fresh)) h|
    have hi : indicator P = fun _ => 0 := funext (fun fresh => if_neg (hbad fresh))
    change eventMass P ≤ if Fintype.card X = 0 then 0 else _
    rw [if_pos hk,eventMass,hi,average_const]
  · have hk : 0 < k := by dsimp [k]; exact_mod_cast Fintype.card_pos
    have hk₀ : Fintype.card X ≠ 0 := Fintype.card_ne_zero
    let h' (x : X) := h x.val
    have hh' : IsBounded h' := fun x => hh x.val
    let θ := N*ν/k
    have hθ : 0 < θ := div_pos (mul_pos hN hν) hk
    have hb (fresh : Cube X) : (S.card:ℝ)/N+ν <
        |correlation (tableLabel (complete table S fresh)) h| →
        θ < |correlation (tableLabel fresh) h'| := by
      intro hf
      have hSeen := observedCorrelation_abs_le table S hh
      rw [correlation_complete_scale table S h fresh] at hf
      have htri := abs_add_le (observedCorrelation table S h) ((k/N)*correlation (tableLabel fresh) h')
      rw [abs_mul,abs_of_nonneg (div_nonneg hk.le hN.le)] at htri
      have hh : ν < (k/N)*|correlation (tableLabel fresh) h'| := by
        change (S.card:ℝ)/N+ν < |observedCorrelation table S h+(k/N)*correlation (tableLabel fresh) h'| at hf
        change |observedCorrelation table S h| ≤ (S.card:ℝ)/N at hSeen
        linarith only [hf,htri,hSeen]
      apply (div_lt_iff₀ hk).mpr
      rw [div_mul_eq_mul_div] at hh
      have hf := (lt_div_iff₀ hN).mp hh
      simpa only [mul_comm] using hf
    change eventMass (fun fresh : Cube X => _) ≤ if Fintype.card X = 0 then 0 else _
    rw [if_neg hk₀]
    refine (eventMass_mono hb).trans ((randomTable_corr_abs_tail hh' hθ).trans_eq ?_)
    congr 1
    apply congrArg Real.exp
    change -k*θ^2/2 = -N^2*ν^2/(2*k)
    unfold θ
    field_simp [hk.ne']

/-- A uniform bound independent of the number of unseen entries. -/
theorem complete_corr_abs_tail_uniform (table : Cube Ω) (S : Finset Ω) {h : Ω → ℝ}
    (hh : IsBounded h) {ν : ℝ} (hν : 0 < ν) :
    eventMass (fun fresh : Cube {x : Ω // x ∉ S} =>
      (S.card:ℝ)/(Fintype.card Ω:ℝ)+ν <
        |correlation (tableLabel (complete table S fresh)) h|) ≤
      2*Real.exp (-(Fintype.card Ω:ℝ)*ν^2/2) := by
  apply (complete_corr_abs_tail table S hh hν).trans
  let k := (Fintype.card {x : Ω // x ∉ S}:ℝ)
  let N := (Fintype.card Ω:ℝ)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  by_cases hk : Fintype.card {x : Ω // x ∉ S} = 0
  · rw [if_pos hk]
    positivity
  · rw [if_neg hk]
    have hk' : 0 < k := by
      dsimp [k]
      exact_mod_cast Nat.pos_of_ne_zero hk
    have hkN : k ≤ N := by
      dsimp only [k,N]
      exact_mod_cast Fintype.card_le_of_injective (fun x : {x : Ω // x ∉ S} => x.val) Subtype.val_injective
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    change -N^2*ν^2/(2*k) ≤ -N*ν^2/2
    apply (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) hk')).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hkN (show 0 ≤ N*ν^2 by positivity)]

/-- In the exact uniform fiber of tables with the same adaptive record, a
bounded score decoded from that record correlates by at most `q/N+ν`
outside the stated failure probability. -/
theorem history_decoded_corr_abs_tail (next : QueryRule Ω) (table : Cube Ω)
    (q : ℕ) (decode : List Bool → Ω → ℝ) (hh : ∀ record, IsBounded (decode record))
    {ν : ℝ} (hν : 0 < ν) :
    eventMass (fun g : {g : Cube Ω // history next g q = history next table q} =>
      (q:ℝ)/(Fintype.card Ω:ℝ)+ν <
        |correlation (tableLabel g.val) (decode (history next g.val q))|) ≤
      2*Real.exp (-(Fintype.card Ω:ℝ)*ν^2/2) := by
  let S := seen next table q
  let N := (Fintype.card Ω:ℝ)
  let E := completionEquiv next table q
  let P (g : {g : Cube Ω // history next g q = history next table q}) :=
    (q:ℝ)/N + ν < |correlation (tableLabel g.val) (decode (history next g.val q))|
  have hP : eventMass P = eventMass (fun fresh => P (E fresh)) := by
    unfold eventMass
    rw [← average_equiv E (indicator P)]
    rfl
  rw [show (eventMass (fun g : {g : Cube Ω // history next g q = history next table q} => _)) =
    eventMass P from rfl, hP]
  apply (eventMass_mono ?_).trans
    (complete_corr_abs_tail_uniform table S (hh (history next table q)) hν)
  intro fresh hf
  have hHistory := (E fresh).property
  have hk : (S.card:ℝ) ≤ q := by exact_mod_cast seen_card_le next table q
  have he : (E fresh).val = complete table S fresh := rfl
  change (q:ℝ)/N+ν < |correlation (tableLabel (E fresh).val) (decode (history next (E fresh).val q))| at hf
  rw [hHistory,he] at hf
  have hsmall : (S.card:ℝ)/N ≤ (q:ℝ)/N := div_le_div_of_nonneg_right hk (Nat.cast_nonneg _)
  exact (show (S.card:ℝ)/N+ν ≤ (q:ℝ)/N+ν by linarith only [hsmall]).trans_lt hf

end
end LeanPapers.LowRankCuts.AdaptiveTable
