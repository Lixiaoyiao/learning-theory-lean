import LeanPapers.LowRankCuts.AdaptiveTableGeneralization
import LeanPapers.DirectSums.Risk.Finite

/-! Averaging the transcript-conditional generalization guarantee. -/

namespace LeanPapers.LowRankCuts.AdaptiveTable

open scoped BigOperators Classical
open LeanPapers.DirectSums.Risk (Law)
noncomputable section

/-- An event bounded on each uniform fiber has the same bound under the
uniform distribution on the full finite type. -/
theorem eventMass_le_of_fiber_bounds {A B : Type*} [Fintype A] [Nonempty A] [Fintype B]
    (tag : A → B) (hsurj : Function.Surjective tag) (P : A → Prop) (r : ℝ)
    (h : ∀ b, eventMass (fun a : {a : A // tag a = b} => P a.val) ≤ r) :
    eventMass P ≤ r := by
  let F (b : B) := {a : A // tag a = b}
  let e : (Σ b, F b) ≃ A := Equiv.sigmaFiberEquiv tag
  let N := (Fintype.card A:ℝ)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  have hsum (b : B) : (∑ a : F b, indicator P a.val) ≤ (Fintype.card (F b):ℝ)*r := by
    obtain ⟨a,ha⟩ := hsurj b
    letI : Nonempty (F b) := ⟨⟨a,ha⟩⟩
    have hn : (0:ℝ) < Fintype.card (F b) := by exact_mod_cast Fintype.card_pos
    have hb := h b
    change (Fintype.card (F b):ℝ)⁻¹*(∑ a : F b, indicator P a.val) ≤ r at hb
    have hf := mul_le_mul_of_nonneg_left hb hn.le
    rwa [←mul_assoc,mul_inv_cancel₀ hn.ne',one_mul] at hf
  have hcard : (∑ b, (Fintype.card (F b):ℝ)) = N := by
    dsimp only [N]
    exact_mod_cast ((Fintype.card_sigma (α := F)).symm.trans (Fintype.card_congr e))
  have hE : eventMass P = N⁻¹*(∑ b,∑ a : F b, indicator P a.val) := by
    unfold eventMass
    rw [← average_equiv e (indicator P)]
    unfold average
    rw [Fintype.card_congr e,Fintype.sum_sigma]
    rfl
  rw [hE]
  calc
    _ ≤ N⁻¹*(∑ b, (Fintype.card (F b):ℝ)*r) := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun b _ => hsum b)) (inv_nonneg.mpr hN.le)
    _ = r := by rw [← Finset.sum_mul,hcard,←mul_assoc,inv_mul_cancel₀ hN.ne',one_mul]

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]

/-- A predictor obtained from at most `q` adaptive table reads
has the stated unconditional tail under a uniform random truth table. -/
theorem adaptiveTable_decoded_corr_abs_tail (next : QueryRule Ω) (q : ℕ)
    (decode : List Bool → Ω → ℝ) (hh : ∀ record, IsBounded (decode record))
    {ν : ℝ} (hν : 0 < ν) :
    eventMass (fun g : Cube Ω => (q:ℝ)/(Fintype.card Ω:ℝ)+ν <
      |correlation (tableLabel g) (decode (history next g q))|) ≤
        2*Real.exp (-(Fintype.card Ω:ℝ)*ν^2/2) := by
  let image := (Finset.univ : Finset (Cube Ω)).image (fun a => history next a q)
  let tag (a : Cube Ω) : image :=
    ⟨history next a q, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hsurj : Function.Surjective tag := by
    intro b
    obtain ⟨ref,_,hb⟩ := Finset.mem_image.mp b.property
    exact ⟨ref,Subtype.ext hb⟩
  let P (g : Cube Ω) := (q:ℝ)/(Fintype.card Ω:ℝ)+ν <
    |correlation (tableLabel g) (decode (history next g q))|
  change eventMass P ≤ _
  apply eventMass_le_of_fiber_bounds tag hsurj
  intro b
  obtain ⟨ref,href⟩ := hsurj b
  have he (a : Cube Ω) : tag a = b ↔ history next a q = history next ref q := by
    constructor
    · intro ha
      exact congrArg Subtype.val (ha.trans href.symm)
    · intro ha
      exact (Subtype.ext ha).trans href
  let e := Equiv.subtypeEquivRight he
  let f := indicator (fun a : {a : Cube Ω // history next a q = history next ref q} => P a.val)
  have hfun : (fun a : {a : Cube Ω // tag a = b} => f (e a)) = indicator (fun a => P a.val) := by
    funext a
    rfl
  have hAvg := average_equiv e f
  rw [hfun] at hAvg
  unfold eventMass
  convert hAvg.trans_le (history_decoded_corr_abs_tail next ref q decode hh hν) using 1
  all_goals congr 1
  all_goals exact Subsingleton.elim _ _

/-- Independent finite initialization of the randomized learner preserves
the same generalization guarantee after averaging its seed. -/
theorem randomizedAdaptiveTable_decoded_corr_abs_tail {Seed : Type*} [Fintype Seed]
    (seeds : Law Seed) (next : Seed → QueryRule Ω) (q : ℕ)
    (decode : Seed → List Bool → Ω → ℝ) (hh : ∀ σ record, IsBounded (decode σ record))
    {ν : ℝ} (hν : 0 < ν) :
    seeds.expect (fun σ => eventMass (fun g : Cube Ω =>
      (q:ℝ)/(Fintype.card Ω:ℝ)+ν <
        |correlation (tableLabel g) (decode σ (history (next σ) g q))|)) ≤
      2*Real.exp (-(Fintype.card Ω:ℝ)*ν^2/2) := by
  exact (seeds.expect_mono (fun σ => adaptiveTable_decoded_corr_abs_tail (next σ) q (decode σ) (hh σ) hν)).trans_eq
    (seeds.expect_const _)

end
end LeanPapers.LowRankCuts.AdaptiveTable
