import LeanPapers.DirectSums.Risk.CandidateCount
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Set

/-! Candidate construction from all fixed-length subsequences of an iid sample. -/

open scoped BigOperators Classical

noncomputable section
namespace LeanPapers.DirectSums.Risk

namespace Law

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Independent mixing at each coordinate can be factored into a product of mixing indices
and a conditionally independent product of component draws. -/
theorem pi_mix {I : Type*} [Fintype I] [DecidableEq I] (q : Law B) (P : B → Law A) :
    (Law.pi (fun _ : I => q.mix P)) = (Law.pi (fun _ : I => q)).mix (fun b => Law.pi fun i => P (b i)) := by
  ext s
  change (∏ i, ∑ b, q.mass b * (P b).mass (s i)) = ∑ b : I → B, (∏ i, q.mass (b i)) * ∏ i, (P (b i)).mass (s i)
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl (fun _ _ => Finset.prod_mul_distrib)

omit [Fintype B] in
/-- A fixed injective selection from independent observations remains independent. -/
theorem expect_pi_embedding {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (p : J → Law A) (e : I ↪ J) (f : (I → A) → ℝ) :
    (Law.pi p).expect (fun s => f (s ∘ e)) = (Law.pi (p ∘ e)).expect f := by
  let C := {j : J // j ∉ Set.range e}
  let d : I ⊕ C ≃ J := ((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl C)).trans (Equiv.Set.sumCompl (Set.range e))
  let T : (J → A) ≃ (I → A) × (C → A) :=
    (Equiv.arrowCongr d.symm (Equiv.refl A)).trans (Equiv.sumArrowEquivProdArrow I C A)
  have hi (i : I) : d (.inl i) = e i := rfl
  have hc (j : C) : d (.inr j) = j.val := rfl
  have hT : ∀ s : J → A, (T s).1 = s ∘ e ∧ (T s).2 = s ∘ Subtype.val := fun _ => ⟨rfl, rfl⟩
  unfold Law.expect
  calc
    _ = ∑ z : (I → A) × (C → A),
        ((∏ i, (p (e i)).mass (z.1 i)) * ∏ j : C, (p j.val).mass (z.2 j)) * f z.1 := by
      apply Fintype.sum_equiv T
      intro s
      change (∏ j, (p j).mass (s j)) * f (s ∘ e) = _
      rw [(hT s).1, (hT s).2]
      have hprod := Equiv.prod_comp d (fun j => (p j).mass (s j))
      rw [Fintype.prod_sum_type] at hprod
      simpa only [hi, hc, Function.comp_apply] using congrArg (fun v => v * f (s ∘ e)) hprod.symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      let q := Law.pi (fun j : C => p j.val)
      change (∑ s : I → A, ∑ t : C → A, ((∏ i, (p (e i)).mass (s i)) * q.mass t) * f s) = _
      apply Finset.sum_congr rfl
      intro s _
      simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, q.sum_mass, one_mul]
      rfl

omit [Fintype B] in
/-- Probability of a finite event. -/
def eventMass (p : Law A) (R : A → Prop) : ℝ := p.expect (fun a => if R a then 1 else 0)

omit [Fintype B] in
theorem mass_le_eventMass (p : Law A) (R : A → Prop) {a : A} (ha : R a) : p.mass a ≤ p.eventMass R := by
  have h := Finset.single_le_sum (f := fun x => p.mass x * (if R x then 1 else 0))
    (fun x _ => mul_nonneg (p.mass_nonneg x) (by split <;> norm_num)) (Finset.mem_univ a)
  simpa [eventMass, Law.expect, ha] using h

omit [Fintype B] in
theorem eventMass_eq_sum (p : Law A) (R : A → Prop) :
    p.eventMass R = ∑ a, if R a then p.mass a else 0 := by
  unfold eventMass Law.expect
  exact Finset.sum_congr rfl (fun a _ => by by_cases h : R a <;> simp [h])

omit [Fintype B] in
/-- The conditioned finite law. A zero-mass event uses `p` as a default mix component. -/
def condition (p : Law A) (R : A → Prop) : Law A :=
  if h : 0 < p.eventMass R then
    { mass := fun a => (if R a then p.mass a else 0) / p.eventMass R
      mass_nonneg := fun a => div_nonneg (by by_cases ha : R a <;> simp [ha, p.mass_nonneg a]) h.le
      sum_mass := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul, ← eventMass_eq_sum, mul_inv_cancel₀ h.ne'] }
  else p

omit [Fintype B] in
theorem condition_mass_mul (p : Law A) (R : A → Prop) (a : A) :
    p.eventMass R * (p.condition R).mass a = if R a then p.mass a else 0 := by
  unfold condition
  split
  · rename_i hp
    rw [mul_comm, div_mul_cancel₀ _ hp.ne']
  · rename_i hp
    have hm : 0 ≤ p.eventMass R := p.expect_nonneg _ (fun _ => by split <;> norm_num)
    have hz := le_antisymm (le_of_not_gt hp) hm
    rw [hz, zero_mul]
    split
    · rename_i ha
      exact (le_antisymm ((mass_le_eventMass p R ha).trans_eq hz) (p.mass_nonneg a)).symm
    · rfl

/-- Splitting a law according to a visible finite statistic and then conditioning recovers it. -/
theorem mix_condition_map (p : Law A) (tag : A → B) :
    (p.map tag).mix (fun b => p.condition (fun a => tag a = b)) = p := by
  ext a
  have hmass (b : B) : (p.map tag).mass b = p.eventMass (fun a => tag a = b) :=
    (eventMass_eq_sum p _).symm
  change (∑ b : B, (p.map tag).mass b * (p.condition (fun a => tag a = b)).mass a) = p.mass a
  simp_rw [hmass, condition_mass_mul]
  simp

end Law

/-- Candidate indices, one for each subsequence of size `k` from `n` observations. -/
abbrev SubsequenceIndex (n k : ℕ) := {S : Finset (Fin n) // S.card = k}

/-- The candidate's input, retaining the order of the selected observations. -/
def subsequenceSample {A : Type*} {n k : ℕ} (s : Fin n → A) (e : SubsequenceIndex n k) : Fin k → A :=
  s ∘ e.val.orderEmbOfFin e.property

variable {A : Type*} [Fintype A]

/-- With high probability the candidate pool contains a subsequence whose score is at most
`1/8`, provided the same score has expected value `1/128` under the conditioned law. -/
theorem iid_subsequence_good_probability (p : Law A) (R : A → Prop) (n k : ℕ)
    (score : (Fin k → A) → ℝ) (hnonneg : ∀ s, 0 ≤ score s)
    (hfit : (Law.pi (fun _ : Fin k => p.condition R)).expect score ≤ 1 / 128)
    (hcount : 64 ≤ (n : ℝ) * p.eventMass R) (hblock : 2 * (k : ℝ) ≤ (n : ℝ) * p.eventMass R) :
    (7 / 8 : ℝ) ≤ (Law.pi (fun _ : Fin n => p)).eventMass
      (fun s => ∃ e : SubsequenceIndex n k, score (subsequenceSample s e) ≤ 1 / 8) := by
  let Q := Law.pi (fun _ : Fin n => p)
  let mask (a : A) : Bool := decide (R a)
  let P (b : Bool) := p.condition (fun a => mask a = b)
  let M := Law.pi (fun _ : Fin n => p.map mask)
  let good (s : Fin n → A) := ∃ e : SubsequenceIndex n k, score (subsequenceSample s e) ≤ 1 / 8
  let G (s : Fin n → A) : ℝ := if good s then 1 else 0
  let bad (s : Fin n → A) : ℝ := if good s then 0 else 1
  let scant (b : Fin n → Bool) : ℝ := if iidEventCount (· = true) b < (k : ℝ) then 1 else 0
  have hQ : Q = M.mix (fun b => Law.pi fun i => P (b i)) := by
    have he := Law.pi_mix (I := Fin n) (p.map mask) P
    rw [show (p.map mask).mix P = p from Law.mix_condition_map p mask] at he
    exact he
  have hcountBound : M.expect scant ≤ 1 / 16 := by
    unfold M
    rw [← Law.map_pi (fun _ : Fin n => p) (fun _ => mask), Law.expect_map]
    have heq (s : Fin n → A) : iidEventCount (· = true) (fun i => mask (s i)) = iidEventCount R s := by
      simp [iidEventCount, mask]
    have hscant : (scant ∘ fun (a : Fin n → A) i => mask (a i)) =
        (fun s => if iidEventCount R s < (k : ℝ) then (1 : ℝ) else 0) := by
      funext s
      simp only [Function.comp_apply, scant, heq]
    rw [hscant]
    exact iidEventCount_lower_tail_le_one_sixteenth p R n (k : ℝ) hcount hblock
  have hPtrue : P true = p.condition R := by
    unfold P
    congr 1
    funext a
    simp [mask]
  have hcase (b : Fin n → Bool) :
      (Law.pi (fun i => P (b i))).expect bad ≤ scant b + 1 / 16 := by
    by_cases hshort : iidEventCount (· = true) b < (k : ℝ)
    · have hbad : (Law.pi (fun i => P (b i))).expect bad ≤ 1 :=
        Law.expect_le_one _ _ (fun s => by unfold bad; split <;> norm_num)
      simp only [scant, if_pos hshort]
      linarith
    · let S := (Finset.univ : Finset (Fin n)).filter (fun i => b i = true)
      have hcard : (S.card : ℝ) = iidEventCount (· = true) b := by
        simp only [S, Finset.card_filter, iidEventCount, Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : b i = true <;> simp [hi]
      have hk : k ≤ S.card := by exact_mod_cast (hcard.symm ▸ le_of_not_gt hshort)
      obtain ⟨U, hUS, hU⟩ := Finset.exists_subset_card_eq hk
      let e : SubsequenceIndex n k := ⟨U, hU⟩
      let σ := (U.orderEmbOfFin hU).toEmbedding
      have hconst : (fun i => P (b i)) ∘ σ = fun _ => p.condition R := by
        funext i
        have hi : σ i ∈ U := U.orderEmbOfFin_mem hU i
        have ht : b (σ i) = true := (Finset.mem_filter.mp (hUS hi)).2
        simp only [Function.comp_apply, ht, hPtrue]
      have hpoint (s : Fin n → A) : bad s ≤ 8 * score (s ∘ σ) := by
        by_cases hg : good s
        · simpa [bad, hg] using mul_nonneg (by norm_num : 0 ≤ (8 : ℝ)) (hnonneg (s ∘ σ))
        · have hv : 1 / 8 < score (s ∘ σ) := lt_of_not_ge (fun h => hg ⟨e, h⟩)
          simp only [bad, if_neg hg]
          linarith
      have he := (Law.pi (fun i => P (b i))).expect_mono hpoint
      rw [Law.expect_mul_left, Law.expect_pi_embedding (fun i => P (b i)) σ score, hconst] at he
      simp only [scant, if_neg hshort, zero_add]
      linarith
  have hbad : Q.expect bad ≤ 1 / 8 := by
    rw [hQ, Law.expect_mix]
    have he := M.expect_mono hcase
    rw [Law.expect_add, Law.expect_const] at he
    linarith
  have hsum : Q.expect G + Q.expect bad = 1 := by
    rw [← Law.expect_add]
    have hGb : (fun s => G s + bad s) = fun _ => (1 : ℝ) := by
      funext s
      by_cases hs : good s <;> simp [G, bad, hs]
    rw [hGb, Law.expect_const]
  have he : (7 / 8 : ℝ) ≤ Q.expect G := by linarith
  unfold Law.eventMass
  apply he.trans (Q.expect_mono ?_)
  intro s
  by_cases hs : ∃ e : SubsequenceIndex n k, score (subsequenceSample s e) ≤ 1 / 8
  · have hg : good s := hs
    simp only [G, if_pos hs, if_pos hg, le_rfl]
  · have hg : ¬good s := hs
    simp only [G, if_neg hs, if_neg hg, le_rfl]

end LeanPapers.DirectSums.Risk
